import MiniLang.Syntax

/-!
# Static semantics (typing rules)

The judgment `HasType G e T` is the paper's `G ⊢ e : T`. Compare with
`typing.elf`, whose judgment `of E T` has no context `G`: Twelf keeps the
typing assumptions for `let`-bound variables in LF's own context, through the
hypothetical premise of `of/let` (`{x:exp} of x T1 -> of (E2 x) T2`). With
explicit variable names we carry the context ourselves, as the paper does.

Each rule is a constructor of `HasType`, so the Twelf rule `of/add` is
`HasType.add` here.
-/

namespace MiniLang

/-- A typing context maps variables to types. The most recent binding comes
first, so it shadows earlier bindings of the same name. -/
abbrev Ctx := List (Ident × Typ)

def lookup : Ctx → Ident → Option Typ
  | [], _ => none
  | (y, T) :: G, x => if x = y then some T else lookup G x

inductive HasType : Ctx → Exp → Typ → Prop where
  /-- T.1 -/
  | nat {G n} :
      HasType G (.enat n) .num
  /-- T.2 -/
  | str {G s} :
      HasType G (.estr s) .str
  /-- T.3 -/
  | var {G x T} :
      lookup G x = some T →
      HasType G (.var x) T
  /-- T.4 -/
  | add {G e1 e2} :
      HasType G e1 .num →
      HasType G e2 .num →
      HasType G (.add e1 e2) .num
  /-- T.5 -/
  | cat {G e1 e2} :
      HasType G e1 .str →
      HasType G e2 .str →
      HasType G (.cat e1 e2) .str
  /-- `len`, as in `typing.elf` -/
  | len {G e} :
      HasType G e .str →
      HasType G (.len e) .num
  /-- T.6 -/
  | elet {G x e1 e2 T1 T2} :
      HasType G e1 T1 →
      HasType ((x, T1) :: G) e2 T2 →
      HasType G (.elet x e1 e2) T2

end MiniLang
