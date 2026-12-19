/-!
# Solution: subtyping and subsumption

See `Starter.lean` for the exercise.
-/

namespace NumSubtype.Solution

/-- Terms -/
inductive Trm where
  | zero
  | pi
  | img

/-- Types -/
inductive Typ where
  | num
  | real
  | complex
  | int

/-- Subtyping rules -/
inductive IsSubtype : Typ → Typ → Prop where
  | complex_num : IsSubtype .complex .num
  | real_num : IsSubtype .real .num
  | int_real : IsSubtype .int .real
  | refl {T} : IsSubtype T T
  | trans {T1 T2 T3} : IsSubtype T1 T2 → IsSubtype T2 T3 → IsSubtype T1 T3

/-- Typing rules -/
inductive HasType : Trm → Typ → Prop where
  | zero : HasType .zero .int
  | pi : HasType .pi .real
  | img : HasType .img .complex
  | subsumption {e T1 T2} : HasType e T1 → IsSubtype T1 T2 → HasType e T2

/-- With tactics: each step applies one rule, and `(T2 := …)` supplies the
intermediate type that the rule's conclusion does not determine. -/
theorem zero_num : HasType .zero .num := by
  apply HasType.subsumption (T1 := .int)
  · exact HasType.zero
  · apply IsSubtype.trans (T2 := .real)
    · exact IsSubtype.int_real
    · exact IsSubtype.real_num

/-- As a proof term, like the Twelf solution
`D : of zero num = of/subsumption of/zero (subtype/trans ...)`. -/
theorem D : HasType .zero .num :=
  .subsumption .zero (.trans .int_real .real_num)

end NumSubtype.Solution
