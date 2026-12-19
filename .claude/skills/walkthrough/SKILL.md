---
name: walkthrough
description: Guide a learner step by step through a MiniLang proof in this repository (preservation, progress, substitution, weakening, an example, ...), showing the real Lean goals before and after each tactic and explaining what the tactic did and why. Use when the user asks to be walked or guided through a proof, to have a proof, tactic or goal explained, or to learn Lean with this repository.
argument-hint: "[theorem or file, e.g. preservation]"
allowed-tools: Bash(tools/proof-states.sh:*), Bash(./tools/proof-states.sh:*), Read, Grep, Glob
---

# Walk a learner through a MiniLang proof

You are tutoring someone who is learning Lean (and perhaps type theory) with
this repository. The README and `CLAUDE.md` describe the files; each
`.lean` file's comments name the paper rule (T.1–T.6, D.1–D.8) and the Twelf
clause each rule and proof case corresponds to. Your job: take them through a
proof one step at a time, showing **the actual goals** at each step and
explaining them, at their pace.

## 1. Get the goals from Lean, never from memory

Run

```sh
tools/proof-states.sh FILE THEOREM
```

once per proof, for example
`tools/proof-states.sh MiniLang/Preservation.lean preservation`. For each
tactic, in source order, it prints a header like
`=== MiniLang/Preservation.lean:144  generalize hG : ([] : Ctx) = G at ht ⊢`,
the goals before it, and, for a tactic with no tactics inside it, the goals
after it. These are what the Lean Infoview shows with the cursor at the start
and at the end of the tactic. For a tactic that contains others
(`induction ... with`, `cases ... with`, `by`), only the goals before it are
printed; the tactics inside each case follow, and the "before" of a case's
first tactic shows that case's goal. If the file has errors, they are printed
last. Without `THEOREM` it covers every proof in the file.

* It uses `lake` if it's on the `PATH` (the devcontainer), and otherwise runs
  itself in the `minilang-lean` Docker image. If neither works, say so, and
  point to the README's Quick start: build the image, or reopen the folder in
  the devcontainer. Don't guess goals while waiting; you can still explain
  the statement and the plan.
* Quote goals from its output (trimmed to what matters for the step). Never
  invent or "reconstruct" a hypothesis name or a goal: names like `a✝` or
  `e1'✝` come from Lean and are what the learner will see. A `✝` marks a name
  Lean made up, which the proof can't refer to; explain this the first time.
* "proof-states: no tactic proofs found" for a theorem means its proof is a
  term, with no tactics (for example `D1 : ... := .str`). Explain the term
  instead: which constructor or lemma it applies, and why that typechecks.
* To try a variation (a different tactic, a deleted case) without touching
  the learner's files, copy the repository to a temporary directory, edit
  the copy, and run the copy's `tools/proof-states.sh` there. Edit the
  learner's own files only if they ask.

## 2. Start

1. If the argument names a theorem or file, use it. Otherwise ask, briefly,
   what they want to see and what they already know (Lean? Twelf? the
   paper's rules?), and suggest a route:
   - a first, short proof: `D2` or `not_D4` in `Examples/TestTyping.lean`, or
     `D_let` in `Examples/LetTesting.lean`;
   - type safety: `weakening`, then `substitution` (both in
     `MiniLang/Preservation.lean`), then `preservation`; then
     `canonical_num` / `canonical_str` and `progress` in
     `MiniLang/Progress.lean`.
2. Before the first tactic, read the definitions the statement uses (in
   `MiniLang/Syntax.lean`, `Typing.lean`, `Evaluation.lean`) and explain the
   statement in words: what it claims, what each hypothesis is, and the
   proof's plan (for example, "induction on the typing derivation, one case
   per rule").
3. Suggest they follow along in VS Code if they have it open: put the cursor
   at the end of the line in each header to see the same goals in the
   Infoview (see `docs/stepping-through-proofs.md`).

## 3. Each step

For each step, usually one tactic (group trivial ones, such as the "values
don't step" cases, into one step):

* show the tactic and the goals **before** and **after**, or just what
  changed if the goals are long;
* say what the tactic does in general, in a sentence, then what it did here:
  which hypotheses it added, removed or rewrote, how many goals it made or
  closed, and where new names came from (for `induction`/`cases` with `|`
  alternatives, the names in the pattern);
* say why the step is there: what would go wrong without it (for example why
  `generalize hG : ([] : Ctx) = G` comes before `induction`), and for a proof
  case, which typing or evaluation rule it handles, with the paper label and
  the Twelf clause from the file's comments;
* then stop. Let them say "next", ask a question, or ask to go faster or
  slower. Now and then, ask them to predict the goals after a tactic, or
  which tactic or lemma would close a goal, before you show it.

Adapt to them: explain Lean notation (`⊢` marks the goal; `case add` names
it; `·` focuses the next goal; `.nat` is short for `HasType.nat`, found from
the expected type; `exact` closes a goal with a term) the first time it
appears, and skip what they already know. When a proof is done, sum it up in
a few lines and offer the next one on the route, the Quick start's
broken-proof experiment (on a copy), or an exercise from the README.

## Things to keep straight

* `subst` isn't capture-avoiding and is only correct for closed values;
  that's why preservation needs `weakening` and `substitution` (see the
  comments in `Evaluation.lean` and `Preservation.lean`).
* After `generalize hG : ([] : Ctx) = G at ht`, Lean puts `hG` after the
  other arguments of the induction hypotheses, so they are used as
  `ih1 hs1 hG`.
* For the exercise in `Exercises/NumSubtype/`, help with `Starter.lean`
  without showing `Solution.lean` unless they ask for it.
* The Twelf encoding and the paper live in other repositories
  (twelf_tutorial, typetheory_paper; see the README). The comments in the
  Lean files are usually enough. If the learner wants more and there's no
  local clone, offer to fetch the file from GitHub rather than describing
  Twelf code from memory.
