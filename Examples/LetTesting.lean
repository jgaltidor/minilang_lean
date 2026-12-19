import MiniLang

/-!
# Example queries on a `let` expression

The counterpart of `let_testing.elf`, on `let x = 1 in x + 0`.
-/

namespace MiniLang.Examples
open MiniLang

def letEx : Exp := .elet "x" (.enat 1) (.add (.var "x") (.enat 0))

/-- Typing: `HasType.elet` types the body in the context extended with
`x : num`. (In Twelf, the body is typed under the hypothesis `of x num`
instead.) -/
theorem D_let : HasType [] letEx .num := by
  apply HasType.elet (T1 := .num)
  · exact .nat
  · apply HasType.add
    · apply HasType.var
      decide  -- lookup [("x", .num)] "x" = some .num
    · exact .nat

-- Substitution is a function, so Lean can compute it.
#eval subst "x" (.enat 1) (.add (.var "x") (.enat 0))
-- MiniLang.Exp.add (MiniLang.Exp.enat 1) (MiniLang.Exp.enat 0)

/-- Evaluation: `Step.letV` substitutes the value `1` for `x`. -/
theorem let_step : Step letEx (.add (.enat 1) (.enat 0)) := by
  -- Step.letV concludes `Step letEx (subst "x" (.enat 1) (.add (.var "x") (.enat 0)))`;
  -- `decide` checks that this substitution computes to `.add (.enat 1) (.enat 0)`.
  have h : subst "x" (.enat 1) (.add (.var "x") (.enat 0)) = .add (.enat 1) (.enat 0) := by
    decide
  rw [← h]
  exact .letV .nat

/-- Progress applied to the typing derivation above. -/
theorem let_not_stuck : NotStuck letEx := progress D_let

end MiniLang.Examples
