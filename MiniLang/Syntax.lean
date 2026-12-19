/-!
# Syntax of MiniLang

MiniLang is the small language of numbers and strings defined in sections 1–6
of the type theory paper, plus the `len` operation of the Twelf encoding
(`twelf_tutorial/syntax.elf`).

Compare with `syntax.elf`:
* Twelf declares its own `nat` (`z`, `s`); here we reuse Lean's `Nat`
  (`zero`, `succ`), whose literals `0`, `1`, `2`, … are easier to read.
* Twelf declares its own `str` (`eps`, infix `,`); here a MiniLang string is a
  `List Chr`, written `[.a, .b, .c]`.
* Twelf encodes `let` with higher-order abstract syntax (HOAS):
  `let : exp -> (exp -> exp) -> exp`, so variables and substitution come from
  LF itself. Lean rejects that encoding (an `Exp → Exp` argument would be a
  non-positive occurrence of `Exp`), so here variables are explicit names
  (`.var "x"`) and substitution is a function we define ourselves, in
  `Evaluation.lean`.
-/

namespace MiniLang

/-- Characters. -/
inductive Chr where
  | a
  | b
  | c
  deriving Repr, DecidableEq

/-- Variable names. -/
abbrev Ident := String

/-- Expressions (paper, Figure 1; `len` is an extra operation). -/
inductive Exp where
  | enat (n : Nat)                    -- num[n]
  | estr (s : List Chr)               -- str[s]
  | var  (x : Ident)                  -- x
  | add  (e1 e2 : Exp)                -- +(e1; e2)
  | cat  (e1 e2 : Exp)                -- ^(e1; e2)
  | len  (e : Exp)                    -- |e|
  | elet (x : Ident) (e1 e2 : Exp)    -- let(x; e1; e2)
  deriving Repr, DecidableEq

/-- Types. The paper calls them `num` and `str`; `syntax.elf` calls the second
one `string`. -/
inductive Typ where
  | num
  | str
  deriving Repr, DecidableEq

end MiniLang
