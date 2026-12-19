import MiniLang.Syntax

/-!
# Dynamic semantics (evaluation rules)

Small-step, left-to-right, eager evaluation, as in `evaluation.elf`.
-/

namespace MiniLang

/-! ## Primitive operations

As in `evaluation.elf`, addition, concatenation and length are relations. Each
comes with a `*_total` theorem: for all inputs there exists an output. In
Twelf, a total relation must be checked with `%worlds` and `%total`; in Lean,
the theorem is an ordinary theorem whose statement says `∀ …, ∃ …`.

(Lean also has functions, which are total by construction: we could just as
well write `.enat (n1 + n2)` in rule `Step.cadd`. The relations are kept here
to match the Twelf encoding and the paper.)
-/

inductive Cadd : Nat → Nat → Nat → Prop where
  | z {n} : Cadd 0 n n
  | s {m n p} : Cadd m n p → Cadd (m + 1) n (p + 1)

inductive Ccat : List Chr → List Chr → List Chr → Prop where
  | eps {s} : Ccat [] s s
  | cons {ch s1 s2 s3} : Ccat s1 s2 s3 → Ccat (ch :: s1) s2 (ch :: s3)

inductive Clen : List Chr → Nat → Prop where
  | eps : Clen [] 0
  | cons {ch s n} : Clen s n → Clen (ch :: s) (n + 1)

/-- Compare with `cadd-total` in `evaluation.elf`: the Twelf lemma is a
relation whose clauses are the two cases of this induction.

This is the first tactic proof in these files. Like every proof here, it works
backward from the goal; if tactic proofs are new to you, read `D2` in
`Examples/TestTyping.lean` first. The comments give the goal at each point. -/
theorem cadd_total (n1 n2 : Nat) : ∃ n3, Cadd n1 n2 n3 := by
  -- Goal: ∃ n3, Cadd n1 n2 n3
  induction n1 with
  | zero =>
    -- Goal: ∃ n3, Cadd 0 n2 n3. Pick n3 = n2: rule `Cadd.z` proves
    -- Cadd 0 n2 n2.
    exact ⟨n2, .z⟩
  | succ n1 ih =>
    -- Goal: ∃ n3, Cadd (n1 + 1) n2 n3. The induction hypothesis
    -- ih : ∃ n3, Cadd n1 n2 n3 may be assumed; `obtain` names its witness n3
    -- and its proof h.
    obtain ⟨n3, h⟩ := ih
    -- Pick n3 + 1: rule `Cadd.s` turns h into Cadd (n1 + 1) n2 (n3 + 1).
    exact ⟨n3 + 1, .s h⟩

theorem ccat_total (s1 s2 : List Chr) : ∃ s3, Ccat s1 s2 s3 := by
  induction s1 with
  | nil => exact ⟨s2, .eps⟩
  | cons ch s1 ih =>
    obtain ⟨s3, h⟩ := ih
    exact ⟨ch :: s3, .cons h⟩

theorem clen_total (s : List Chr) : ∃ n, Clen s n := by
  induction s with
  | nil => exact ⟨0, .eps⟩
  | cons ch s ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .cons h⟩

/-! ## Values -/

inductive Value : Exp → Prop where
  | nat {n} : Value (.enat n)
  | str {s} : Value (.estr s)

/-! ## Substitution -/

/-- `subst x v e` is the paper's `[v/x]e`. In `evaluation.elf` there is no
such definition: with HOAS, substitution is LF application (`E2 E1` in
`step/letV`).

This definition does not avoid variable capture: it is correct only when `v`
has no free variables. That is enough here, because rule `Step.letV` only ever
substitutes values, and values (`.enat n`, `.estr s`) are closed. -/
def subst (x : Ident) (v : Exp) : Exp → Exp
  | .enat n => .enat n
  | .estr s => .estr s
  | .var y => if x = y then v else .var y
  | .add e1 e2 => .add (subst x v e1) (subst x v e2)
  | .cat e1 e2 => .cat (subst x v e1) (subst x v e2)
  | .len e1 => .len (subst x v e1)
  | .elet y e1 e2 =>
      -- If `y` is `x`, it shadows `x` in the body `e2`.
      .elet y (subst x v e1) (if x = y then e2 else subst x v e2)

/-! ## Evaluation step -/

inductive Step : Exp → Exp → Prop where
  /-- D.1 -/
  | add1 {e1 e1' e2} :
      Step e1 e1' →
      Step (.add e1 e2) (.add e1' e2)
  /-- D.2 -/
  | add2 {n1 e2 e2'} :
      Step e2 e2' →
      Step (.add (.enat n1) e2) (.add (.enat n1) e2')
  /-- D.3 -/
  | cadd {n1 n2 n3} :
      Cadd n1 n2 n3 →
      Step (.add (.enat n1) (.enat n2)) (.enat n3)
  /-- D.4 -/
  | cat1 {e1 e1' e2} :
      Step e1 e1' →
      Step (.cat e1 e2) (.cat e1' e2)
  /-- D.5 -/
  | cat2 {s1 e2 e2'} :
      Step e2 e2' →
      Step (.cat (.estr s1) e2) (.cat (.estr s1) e2')
  /-- D.6 -/
  | ccat {s1 s2 s3} :
      Ccat s1 s2 s3 →
      Step (.cat (.estr s1) (.estr s2)) (.estr s3)
  /-- `len`, as in `evaluation.elf` -/
  | lenE {e e'} :
      Step e e' →
      Step (.len e) (.len e')
  | lenV {s n} :
      Clen s n →
      Step (.len (.estr s)) (.enat n)
  /-- D.7 -/
  | letE {x e1 e1' e2} :
      Step e1 e1' →
      Step (.elet x e1 e2) (.elet x e1' e2)
  /-- D.8 -/
  | letV {x v e2} :
      Value v →
      Step (.elet x v e2) (subst x v e2)

end MiniLang
