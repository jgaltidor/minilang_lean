/-
Print the goals before and after each tactic of the proofs in a Lean file:
what the Lean Infoview shows as you move the cursor through a proof. Run it
through `tools/proof-states.sh`, which builds the file's imports first:

  lake env lean --run tools/ProofStates.lean FILE [NAME]

It elaborates FILE the way the language server does, with info trees on, and
reads the goals Lean recorded for each tactic. Wrappers (tactic sequences and
the `·` focusing dot) are skipped; their tactics are printed instead. For a
tactic with tactics inside it, such as `cases h with | ... => ...` or
`induction ... with`, only the goals before it are printed: the goals after
it are those left once all its cases are done. Errors in FILE are printed at
the end, and the exit status is then 1.

It uses only Lean's own library, like the rest of this repository.
-/
import Lean
open Lean Elab Meta

/-- A tactic Lean ran, with the goals before and after it, printed. -/
structure Step where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  text : String
  before : List Format
  after : List Format
  leaf : Bool

/-- Kinds of tactic syntax that only group other tactics. -/
def wrapperKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
   ``Lean.Parser.Tactic.tacticSeqBracketed, ``Lean.cdot, ``Lean.cdotTk,
   ``Lean.Parser.Term.byTactic, nullKind]

/-- Does the declaration `decl?` match the NAME given on the command line? -/
def wanted (want : Option String) (decl? : Option Name) : Bool :=
  match want, decl? with
  | none, _ => true
  | some _, none => false
  | some w, some d => d.toString == w || d.toString.endsWith ("." ++ w)

def showGoals (gs : List Format) : String :=
  if gs.isEmpty then "no goals" else "\n\n".intercalate (gs.map toString)

unsafe def main (args : List String) : IO UInt32 := do
  let (file, want) ← match args with
    | [f] => pure (f, none)
    | [f, n] => pure (f, some n)
    | _ => throw <| IO.userError "usage: ProofStates FILE [NAME]"
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Options.empty.setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let fileMap := inputCtx.fileMap
  let steps ← IO.mkRef (#[] : Array Step)
  for tree in s.commandState.infoState.trees do
    -- Each node returns whether it is, or contains, a tactic that isn't a
    -- wrapper, so a tactic knows whether it is a leaf.
    let _ ← tree.visitM (m := IO) (postNode := fun ctx info _ inner => do
      let innerTactic := inner.any (· == some true)
      let .ofTacticInfo ti := info | return innerTactic
      if wrapperKinds.contains ti.stx.getKind then return innerTactic
      let (some start, some stop) := (ti.stx.getPos?, ti.stx.getTailPos?)
        | return innerTactic
      if wanted want ctx.parentDecl? then
        let pp (mctx : MetavarContext) (gs : List MVarId) : IO (List Format) :=
          { ctx with mctx }.runMetaM {} (gs.mapM fun g => ppGoal g)
        let text := (String.Pos.Raw.extract input start stop).splitOn "\n" |>.head!
        steps.modify (·.push {
          start, stop, text, leaf := !innerTactic
          before := ← pp ti.mctxBefore ti.goalsBefore
          after := ← pp ti.mctxAfter ti.goalsAfter })
      return true)
  let steps := (← steps.get).qsort fun a b =>
    a.start < b.start || (a.start == b.start && b.stop < a.stop)
  if steps.isEmpty then
    IO.eprintln s!"proof-states: no tactic proofs found in {file}{(want.map (" for " ++ ·)).getD ""}"
    return 1
  for st in steps do
    let pos := fileMap.toPosition st.start
    let stop := fileMap.toPosition st.stop
    IO.println s!"=== {file}:{pos.line}  {st.text}"
    -- Where to put the cursor (1-based columns, as `code -g` takes them) for
    -- the Infoview to show these goals: at the tactic's start, and just
    -- after its end.
    IO.println s!"--- before (cursor at {pos.line}:{pos.column + 1}):\n{showGoals st.before}"
    if st.leaf then
      IO.println s!"--- after (cursor at {stop.line}:{stop.column + 1}):\n{showGoals st.after}"
    IO.println ""
  let errors := s.commandState.messages.toList.filter (·.severity == .error)
  if errors.isEmpty then return 0
  IO.println "=== Lean reported errors:"
  for m in errors do IO.print (← m.toString)
  return 1
