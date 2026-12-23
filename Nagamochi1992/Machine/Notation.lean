module

public import Nagamochi1992.Machine.Basic

/-! # A notation for programs

`"x" ≔ e` and `"a"⟦i⟧ ≔ e` assign a natural number to a register and to an entry of an array;
`"x" ≔ᵣ e` and `"a"⟦i⟧ ≔ᵣ e` do so for real numbers. In expressions, the name `"x"` stands for the
value of the register, and `"a"⟪i⟫` and `"a"⟪i⟫ᵣ` are entries of arrays. The tests are `e <ₙ e'`, `e =ₙ e'` and `e <ᵣ e'`, and `P ;; Q` runs `P` and then `Q`. -/

@[expose] public section

namespace Nagamochi1992

/-- The name of a register, in an expression, is its value. -/
instance : Coe String NatExpr := ⟨.reg⟩

/-- The name of a register, in an expression, is its value. -/
instance : Coe String RealExpr := ⟨.reg⟩

@[inherit_doc] scoped notation:max a:max "⟪" i "⟫" => NatExpr.get a i
@[inherit_doc] scoped notation:max a:max "⟪" i "⟫ᵣ" => RealExpr.get a i
@[inherit_doc] scoped infixl:65 " +ᵣ " => RealExpr.add
@[inherit_doc] scoped infix:50 " <ₙ " => Test.natLt
@[inherit_doc] scoped infix:50 " =ₙ " => Test.natEq
@[inherit_doc] scoped infix:50 " <ᵣ " => Test.realLt
@[inherit_doc] scoped notation:45 x:max " ≔ " e:46 => Program.setNat x e
@[inherit_doc] scoped notation:45 a:max "⟦" i "⟧" " ≔ " e:46 => Program.setNatArray a i e
@[inherit_doc] scoped notation:45 x:max " ≔ᵣ " e:46 => Program.setReal x e
@[inherit_doc] scoped notation:45 a:max "⟦" i "⟧" " ≔ᵣ " e:46 => Program.setRealArray a i e
@[inherit_doc] scoped infixr:30 " ;; " => Program.seq

/-- The natural number zero, as an expression. -/
scoped notation "𝟎" => NatExpr.zero
/-- The number one, as an expression. -/
scoped notation "𝟏" => NatExpr.succ NatExpr.zero

/-- `for "i" < "n"`: the program `P` for each value of the register `i` from `0` up to, and without,
the value of the register `n`. `P` must not assign `i` or `n`. -/
def Program.forLt (i n : String) (P : Program) : Program :=
  i ≔ 𝟎 ;; .loop (i <ₙ n) (P ;; i ≔ .succ i)

end Nagamochi1992
