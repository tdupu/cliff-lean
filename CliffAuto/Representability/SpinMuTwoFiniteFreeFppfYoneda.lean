import CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda

/-!
# Finite-free Spin as a represented affine-fppf group sheaf

For `thm:short-exact-sequence` (auto-tex L3594–L3614), compose the
chosen-basis Spin group comparison with the matrix-form group-valued
Yoneda comparison on the affine fppf site. This identifies the
finite-free Spin group sheaf with the sheafified Yoneda group of the
represented matrix-form Spin group scheme.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFppfYoneda

open SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoGeneralMatrixFppfYoneda

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- After choosing a basis, the arbitrary finite-free Spin group
sheaf is the affine-fppf Yoneda group of its represented matrix model. -/
noncomputable def finiteFreeSpinFppfYonedaIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinFppfGroup b q M hM ≅
      matrixSpinFppfYonedaGroup M :=
  (finiteFreeSpinFppfGroupIso b q M hM) ≪≫
    (matrixSpinFppfYonedaIso M).symm

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfYoneda.finiteFreeSpinFppfYonedaIso

end CliffAuto.Representability.SpinMuTwoFiniteFreeFppfYoneda
