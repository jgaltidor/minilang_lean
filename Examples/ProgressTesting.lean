import MiniLang

/-!
# Example evaluation steps and uses of progress

The counterpart of `progress_testing.elf`.
-/

namespace MiniLang.Examples
open MiniLang

/-- `%solve _ : step (add (enat (s z)) (enat (s z))) E.`
Twelf answers `E = enat (s (s z))`. In Lean we can state the step with the
answer, or with `∃` and let unification find it. -/
theorem step_1_plus_1 : Step (.add (.enat 1) (.enat 1)) (.enat 2) :=
  .cadd (.s .z)

theorem step_1_plus_1' : ∃ e', Step (.add (.enat 1) (.enat 1)) e' :=
  ⟨_, .cadd (.s .z)⟩

/-- `%solve _ : progress (of/add (of/len of/str) of/nat) NS.`
In Twelf, running the progress proof on a typing derivation computes a
`not_stuck` derivation. In Lean, `progress` is a theorem: applying it to a
typing derivation proves that the expression is not stuck. -/
theorem progress_example : NotStuck (.add (.len (.estr [.a, .b])) (.enat 3)) :=
  progress (.add (.len .str) .nat)

/-! Unlike in Twelf, we cannot run `progress` to see which step it found:
`progress` proves a `Prop`, and proofs are irrelevant to computation (Lean
forbids case analysis on a proof of a `Prop` to produce data). To compute, we
would write a function, for example an evaluator returning `Option Exp`. -/

end MiniLang.Examples
