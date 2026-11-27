import CliffAuto.CasesLarge.C1111O5bSignMul

/-!
# Multiplication of finite oddball action codes

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438), the finite signed-permutation code has a computable
composition law. This supports a finite image-enumeration certificate;
the image size is not proved here.
-/

namespace CliffAuto.CasesLarge.C1111O5bCodeMul

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (SignedCode bitCode)
open CliffAuto.CasesLarge.C1111O5bSignMul (sgn_mul)

private abbrev U := CU O5b orders.2

/-- Composition of a permutation and five positive-sign bits. -/
def codeMul (x y : SignedCode) : SignedCode :=
  (x.1 * y.1, fun k => decide (y.2 k = x.2 (y.1 k)))

/-- The finite code of a product is the computable product of its codes. -/
theorem bitCode_mul (u w : U) :
    bitCode (u * w) = codeMul (bitCode u) (bitCode w) := by
  apply Prod.ext
  · change psi (u * w) = psi u * psi w
    exact map_mul psi u w
  · funext k
    change (decide (sgn (u * w) k = 1) : Bool) =
      decide ((decide (sgn w k = 1) : Bool) =
        (decide (sgn u (sig w k) = 1) : Bool))
    rw [sgn_mul]
    rcases (sgn_spec w k).1 with hw | hw <;>
      rcases (sgn_spec u (sig w k)).1 with hu | hu <;>
      simp [hw, hu]

#print axioms CliffAuto.CasesLarge.C1111O5bCodeMul.bitCode_mul

end CliffAuto.CasesLarge.C1111O5bCodeMul
