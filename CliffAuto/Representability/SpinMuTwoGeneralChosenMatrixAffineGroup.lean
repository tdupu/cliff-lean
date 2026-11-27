import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixGroupPresheaf
import CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda

/-!
# Chosen Hopf Spin points on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this compares
the chosen Hopf convolution-point group functor directly with the
matrix-form Spin point group functor on affine test schemes.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixAffineGroup

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralChosenMatrixGroupPresheaf
open SpinMuTwoGeneralMatrixGroupYoneda
open SpinMuTwoFiniteFreeFppfGroup SpinMuTwoGeneralFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Chosen Hopf Spin points and matrix-form Spin points are naturally
isomorphic as groups on every affine `ℤ`-algebra test. -/
noncomputable def chosenHopfMatrixAffineGroupIso :
    HopfAlgebra.pointsGroupPresheaf (spinHopfObjQ M).unop ≅
      ringOfAffineSite ⋙ (CFq M).spinFunctor := by
  exact (chosenHopfMatrixGroupPresheafIso M) ≪≫
    (matrixSpinAffineGroupPresheafIso M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixAffineGroup.chosenHopfMatrixAffineGroupIso

end CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixAffineGroup
