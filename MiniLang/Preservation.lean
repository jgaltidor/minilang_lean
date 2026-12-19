import MiniLang.Typing
import MiniLang.Evaluation

/-!
# Preservation: a well-typed expression steps to an expression of the same type

Compare with `preservation.elf`. The Twelf proof needs no lemmas: its
`step/letV` case is a single line, because with HOAS the typing derivation of
the `let` body is a function, and applying it to the typing derivation of the
value (`E2-T2 E1 E1-T1`) gives the typing derivation of the substituted body.
With explicit names, we prove that fact ourselves: the substitution lemma
below, which in turn needs a weakening lemma.
-/

namespace MiniLang

/-! ## Weakening -/

/-- `IncludedIn G G'` says that every binding visible in `G` is also visible
in `G'`. -/
def IncludedIn (G G' : Ctx) : Prop :=
  ∀ x T, lookup G x = some T → lookup G' x = some T

theorem includedIn_extend {G G' : Ctx} {x : Ident} {T : Typ}
    (hin : IncludedIn G G') : IncludedIn ((x, T) :: G) ((x, T) :: G') := by
  intro y U hlook
  simp only [lookup] at hlook ⊢
  by_cases hyx : y = x
  · rw [ite_eq_left hyx] at hlook ⊢
    exact hlook
  · rw [ite_eq_right hyx] at hlook ⊢
    exact hin y U hlook

/-- Typing is preserved by moving to a context with more bindings. -/
theorem weakening {G G' : Ctx} {e : Exp} {T : Typ}
    (hin : IncludedIn G G') (ht : HasType G e T) : HasType G' e T := by
  induction ht generalizing G' with
  | nat => exact .nat
  | str => exact .str
  | var hlook => exact .var (hin _ _ hlook)
  | add _ _ ih1 ih2 => exact .add (ih1 hin) (ih2 hin)
  | cat _ _ ih1 ih2 => exact .cat (ih1 hin) (ih2 hin)
  | len _ ih => exact .len (ih hin)
  | elet _ _ ih1 ih2 => exact .elet (ih1 hin) (ih2 (includedIn_extend hin))

/-- A closed expression can be typed in any context. -/
theorem weakening_empty {G : Ctx} {e : Exp} {T : Typ}
    (ht : HasType [] e T) : HasType G e T := by
  apply weakening _ ht
  intro x U hlook
  rw [lookup] at hlook  -- lookup [] x = none
  cases hlook

/-- A binding of `x` hides any earlier binding of `x`. -/
theorem includedIn_shadow {G : Ctx} {x : Ident} {T1 T2 : Typ} :
    IncludedIn ((x, T1) :: (x, T2) :: G) ((x, T1) :: G) := by
  intro y U hlook
  simp only [lookup] at hlook ⊢
  by_cases hyx : y = x
  · rw [ite_eq_left hyx] at hlook ⊢
    exact hlook
  · rw [ite_eq_right hyx, ite_eq_right hyx] at hlook
    rw [ite_eq_right hyx]
    exact hlook

/-- Bindings of different variables can be swapped. -/
theorem includedIn_swap {G : Ctx} {x y : Ident} {T1 T2 : Typ} (hxy : x ≠ y) :
    IncludedIn ((y, T1) :: (x, T2) :: G) ((x, T2) :: (y, T1) :: G) := by
  intro z U hlook
  simp only [lookup] at hlook ⊢
  by_cases hzy : z = y
  · -- z is y, so z is not x
    have hzx : z ≠ x := fun h => hxy (h ▸ hzy)
    rw [ite_eq_left hzy] at hlook
    rw [ite_eq_right hzx, ite_eq_left hzy]
    exact hlook
  · rw [ite_eq_right hzy] at hlook
    by_cases hzx : z = x
    · rw [ite_eq_left hzx] at hlook ⊢
      exact hlook
    · rw [ite_eq_right hzx] at hlook ⊢
      rw [ite_eq_right hzy]
      exact hlook

/-! ## Substitution lemma -/

/-- Substituting a closed expression of type `U` for a variable of type `U`
preserves typing. The proof is by induction on the expression `e`, not on the
typing derivation, because in the `let` case we must rearrange the context
before using the induction hypothesis. -/
theorem substitution {G : Ctx} {x : Ident} {U : Typ} {e : Exp} {T : Typ} {v : Exp}
    (he : HasType ((x, U) :: G) e T) (hv : HasType [] v U) :
    HasType G (subst x v e) T := by
  induction e generalizing G T with
  | enat n => cases he; exact .nat
  | estr s => cases he; exact .str
  | var y =>
    cases he with
    | var hlook =>
      simp only [lookup] at hlook
      simp only [subst]
      by_cases hxy : x = y
      · -- y is x: the variable is replaced by v, which has type U = T
        cases hxy
        rw [ite_eq_left rfl] at hlook
        cases hlook
        rw [ite_eq_left rfl]
        exact weakening_empty hv
      · -- y is another variable: its type comes from G
        rw [ite_eq_right (Ne.symm hxy)] at hlook
        rw [ite_eq_right hxy]
        exact .var hlook
  | add e1 e2 ih1 ih2 =>
    cases he with
    | add h1 h2 => exact .add (ih1 h1) (ih2 h2)
  | cat e1 e2 ih1 ih2 =>
    cases he with
    | cat h1 h2 => exact .cat (ih1 h1) (ih2 h2)
  | len e1 ih =>
    cases he with
    | len h => exact .len (ih h)
  | elet y e1 e2 ih1 ih2 =>
    cases he with
    | elet h1 h2 =>
      simp only [subst]
      refine .elet (ih1 h1) ?_
      by_cases hxy : x = y
      · -- y is x: x is shadowed in e2, which is left unchanged
        cases hxy
        rw [ite_eq_left rfl]
        exact weakening includedIn_shadow h2
      · -- y is another variable: substitute in e2 too
        rw [ite_eq_right hxy]
        exact ih2 (weakening (includedIn_swap hxy) h2)

/-! ## The preservation theorem -/

/-- By induction on the typing derivation, as in `preservation.elf`; each case
is one `- :` clause of the Twelf proof. Lean's `induction` needs the context
of the derivation to be a variable, so we first replace the empty context `[]`
by a variable `G`, remembering `hG : [] = G`. -/
theorem preservation {e e' : Exp} {T : Typ}
    (ht : HasType [] e T) (hs : Step e e') : HasType [] e' T := by
  generalize hG : ([] : Ctx) = G at ht ⊢
  induction ht generalizing e' with
  | nat => cases hs  -- values do not step
  | str => cases hs
  | var _ => cases hs  -- variables do not step
  | add h1 h2 ih1 ih2 =>
    cases hs with
    | add1 hs1 => exact .add (ih1 hs1 hG) h2
    | add2 hs2 => exact .add h1 (ih2 hs2 hG)
    | cadd _ => exact .nat
  | cat h1 h2 ih1 ih2 =>
    cases hs with
    | cat1 hs1 => exact .cat (ih1 hs1 hG) h2
    | cat2 hs2 => exact .cat h1 (ih2 hs2 hG)
    | ccat _ => exact .str
  | len h ih =>
    cases hs with
    | lenE hs1 => exact .len (ih hs1 hG)
    | lenV _ => exact .nat
  | elet h1 h2 ih1 _ =>
    cases hs with
    | letE hs1 => exact .elet (ih1 hs1 hG) h2
    | letV _ =>
      -- the substitution lemma does the work
      cases hG
      exact substitution h2 h1

end MiniLang
