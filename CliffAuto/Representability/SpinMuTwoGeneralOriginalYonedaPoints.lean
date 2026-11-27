import CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# The original Spin Hopf group law on affine Yoneda points

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the existing affine Yoneda
carrier equivalence with the group-valued Yoneda equivalence
induced by the original generic Spin Hopf algebra. This is a
step toward identifying the reflected affine group law with
the original Hopf group law.
-/

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaPoints

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralCandidateYonedaPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop

/-- Categorical points of the original generic Spin affine group
are precisely convolution points, including their group laws. -/
noncomputable def originalSpinPointMulEquiv (A : CommAlgCat ℤ) :
    (op A ⟶ CommHopfAlgCat.grpObj (H M)) ≃*
      HopfAlgebra.points (R := ℤ) (H := H M) A :=
  TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv (H M) (op A)

/-- The carrier map of the original Hopf-group point equivalence
is the inverse of the previously checked affine Yoneda point map. -/
theorem spinPointsYonedaIso_eq_original (A : CommAlgCat ℤ)
    (p : HopfAlgebra.points (R := ℤ) (H := H M) A) :
    ((spinPointsYonedaIso M).hom.app (op (op A))) (ULift.up p) =
      ULift.up ((originalSpinPointMulEquiv (M := M) A).symm p) := by
  rw [originalSpinPointMulEquiv,
    TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply]
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaPoints.originalSpinPointMulEquiv
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaPoints.spinPointsYonedaIso_eq_original

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaPoints
