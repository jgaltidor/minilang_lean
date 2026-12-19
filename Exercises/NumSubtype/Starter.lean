/-!
# Exercise: subtyping and subsumption

From the "More Exercises" slide of twelf_slides.pdf, in Lean.

A small language of numbers has the terms `zero` (0), `pi` and `img` (the
square root of -1), and the types `num`, `real`, `complex` and `int`. Some
subtyping and typing rules are given below.

1. Add reflexivity and transitivity rules to `IsSubtype`.
2. Add a subsumption rule to `HasType`: if `e` has type `T1` and `T1` is a
   subtype of `T2`, then `e` has type `T2`.
3. Prove `zero_num` (`0 : num`) by replacing `sorry` with a proof.

This file is self-contained: it does not use the MiniLang files. A solution
is in `Solution.lean`.
-/

namespace NumSubtype.Starter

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
  -- TODO: add reflexivity and transitivity rules

/-- Typing rules -/
inductive HasType : Trm → Typ → Prop where
  | zero : HasType .zero .int
  | pi : HasType .pi .real
  | img : HasType .img .complex
  -- TODO: add a subsumption rule

theorem zero_num : HasType .zero .num := by
  sorry -- TODO

end NumSubtype.Starter
