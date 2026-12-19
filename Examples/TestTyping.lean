import MiniLang

/-!
# Example typing derivations

The counterpart of `test_typing.elf`. Twelf's `%solve` searches for a
derivation and prints it. In Lean we state the judgment as a theorem and give
the derivation, either as a term (each typing rule is a constructor of
`HasType`) or with tactics, and `#print` it to see the proof term.
-/

namespace MiniLang.Examples
open MiniLang

/-- `%solve D1 : of (estr (a , b , c , a , eps)) string.` -/
theorem D1 : HasType [] (.estr [.a, .b, .c, .a]) .str := .str

/-- `%solve D2 : of (add (enat (s z)) (enat z)) num.`

How to read a tactic proof: it works backward, from the goal (what is left to
prove, after `⊢` in the Infoview) toward what may be assumed. Each tactic
proves the goal or replaces it with simpler goals, and the proof is done when
no goals are left. The comments below give the goal at each point. To watch
the goals change, move the cursor through the proof (see
`docs/stepping-through-proofs.md`). -/
theorem D2 : HasType [] (.add (.enat 1) (.enat 0)) .num := by
  -- Goal: HasType [] (.add (.enat 1) (.enat 0)) .num
  apply HasType.add
  -- `apply HasType.add` matched the conclusion of rule `HasType.add` (T.4)
  -- against the goal and left one goal per premise of the rule:
  --   HasType [] (.enat 1) .num
  --   HasType [] (.enat 0) .num
  · exact HasType.nat  -- T.1, which has no premises: this goal is done
  · exact HasType.nat  -- likewise; no goals are left

#print D2
-- theorem MiniLang.Examples.D2 : HasType [] (Exp.add (Exp.enat 1) (Exp.enat 0)) Typ.num :=
-- HasType.add HasType.nat HasType.nat

/-- Twelf's `%solve` can also find the type: `of E T` with `T` unknown. In
Lean, ask for a type with `∃`, and let `repeat constructor` find the
derivation, choosing each rule by unification. -/
theorem D3 : ∃ T, HasType [] (.len (.estr [.a, .b])) T := by
  repeat constructor

/-- `constructor` cannot prove an expression ill-typed, but `cases` can: no
typing rule gives a string the type `num`. -/
theorem not_D4 : ¬ HasType [] (.add (.enat 1) (.estr [.a])) .num := by
  intro h
  cases h with
  | add _ h2 => cases h2

end MiniLang.Examples
