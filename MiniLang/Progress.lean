import MiniLang.Typing
import MiniLang.Evaluation

/-!
# Progress: a closed, well-typed expression is a value or can step

Compare with `progress.elf`.
-/

namespace MiniLang

/-- As in `progress.elf`, an expression is "not stuck" if it is a value or it
can take a step. -/
inductive NotStuck : Exp → Prop where
  | val {e} : Value e → NotStuck e
  | step {e e'} : Step e e' → NotStuck e

/-! ## Canonical forms

A value of type `num` is a number, and a value of type `str` is a string. In
Twelf these lemmas are implicit: the coverage checker sees that the only
typing rule that gives a value type `num` is `of/nat`.
-/

theorem canonical_num {v : Exp} (hv : Value v) (ht : HasType [] v .num) :
    ∃ n, v = .enat n := by
  cases hv with
  | nat => exact ⟨_, rfl⟩
  | str => cases ht

theorem canonical_str {v : Exp} (hv : Value v) (ht : HasType [] v .str) :
    ∃ s, v = .estr s := by
  cases hv with
  | nat => cases ht
  | str => exact ⟨_, rfl⟩

/-! ## The progress theorem -/

/-- By induction on the typing derivation, as in `progress.elf`. Twelf cannot
case-split on the result of an inductive call inside a single clause, so
`progress.elf` moves each such case analysis into a separate "output
factoring" lemma (`progress-add`, `progress-cat`, …). In Lean, we simply case
on the induction hypotheses inside the proof. -/
theorem progress {e : Exp} {T : Typ} (ht : HasType [] e T) : NotStuck e := by
  generalize hG : ([] : Ctx) = G at ht
  induction ht with
  | nat => exact .val .nat
  | str => exact .val .str
  | var hlook =>
    -- impossible: the empty context has no variables
    cases hG
    nomatch hlook
  | add h1 h2 ih1 ih2 =>
    -- this case is `progress-add` in progress.elf
    cases hG
    cases ih1 rfl with
    | step hs1 => exact .step (.add1 hs1)
    | val hv1 =>
      -- e1 is a value, so a number
      obtain ⟨n1, rfl⟩ := canonical_num hv1 h1
      cases ih2 rfl with
      | step hs2 => exact .step (.add2 hs2)
      | val hv2 =>
        -- both are numbers: add them
        obtain ⟨n2, rfl⟩ := canonical_num hv2 h2
        obtain ⟨n3, hadd⟩ := cadd_total n1 n2
        exact .step (.cadd hadd)
  | cat h1 h2 ih1 ih2 =>
    -- `progress-cat`
    cases hG
    cases ih1 rfl with
    | step hs1 => exact .step (.cat1 hs1)
    | val hv1 =>
      obtain ⟨s1, rfl⟩ := canonical_str hv1 h1
      cases ih2 rfl with
      | step hs2 => exact .step (.cat2 hs2)
      | val hv2 =>
        obtain ⟨s2, rfl⟩ := canonical_str hv2 h2
        obtain ⟨s3, hcat⟩ := ccat_total s1 s2
        exact .step (.ccat hcat)
  | len h ih =>
    -- `progress-len`
    cases hG
    cases ih rfl with
    | step hs => exact .step (.lenE hs)
    | val hv =>
      obtain ⟨s, rfl⟩ := canonical_str hv h
      obtain ⟨n, hlen⟩ := clen_total s
      exact .step (.lenV hlen)
  | elet _ _ ih1 _ =>
    -- `progress-let`
    cases hG
    cases ih1 rfl with
    | step hs1 => exact .step (.letE hs1)
    | val hv1 => exact .step (.letV hv1)

end MiniLang
