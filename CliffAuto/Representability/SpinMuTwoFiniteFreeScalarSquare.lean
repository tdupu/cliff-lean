import CliffAuto.Representability.SpinMuTwoFiniteFreeSpinFunctorIso
import CliffAuto.Representability.SpinMuTwoGeneralFunctor

/-!
# Scalar μ₂ square for an arbitrary finite-free form

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the natural
chosen-basis comparison of Spin group functors carries the original
finite-free form's scalar μ₂ natural transformation to the matrix
model's scalar μ₂ natural transformation. This is the compatibility
needed to transport the affine-fppf quotient from the matrix model.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeScalarSquare

open CategoryTheory CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinFunctorIso
open SpinMuTwoGeneralFunctor

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The chosen-basis Spin functor isomorphism commutes with the scalar
μ₂ inclusions as natural transformations of group functors. -/
theorem scalarNatCF_comp_spinFunctorIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    scalarNatCF (finiteFreeFamily b q M hM) ≫
        (spinFunctorIso b q M hM).hom =
      scalarNatCF (CFq M) := by
  ext R
  exact spinFunctorIso_muTwo b q M hM R _

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeScalarSquare.scalarNatCF_comp_spinFunctorIso

end CliffAuto.Representability.SpinMuTwoFiniteFreeScalarSquare
