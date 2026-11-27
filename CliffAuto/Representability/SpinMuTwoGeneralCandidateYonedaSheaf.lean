import CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaPoints
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Affine Yoneda form of the generic Spin fppf sheaf

For every integral matrix form in `thm:short-exact-sequence`
(auto-tex L3594–L3614), lift the checked presheaf point
comparison to an isomorphism of underlying fppf sheaves. This is
the carrier comparison needed to reflect the represented quotient
projection to an affine group-object map.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaSheaf

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralCandidateProjectionPoints
open SpinMuTwoGeneralCandidateYonedaPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ

/-- The sheafification of generic Spin points is the affine Yoneda
sheaf of its coordinate algebra. -/
noncomputable def spinFppfYonedaIso :
    (CommHopfAlgCat.pointsFppfGroupObject (H M)).X ≅
      (J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M))) :=
  eqToIso (CommHopfAlgCat.pointsFppfGroupObject_X_eq (H M)) ≪≫
    (presheafToSheaf (J) (Type 1)).mapIso
      (eqToIso (pointsPresheafGrp_X_eq_pointsPresheaf M) ≪≫
        spinPointsYonedaIso M) ≪≫
      (sheafificationIso
        ((J.uliftYoneda.{1}).obj
          (op (CommAlgCat.of ℤ (H M))))).symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaSheaf.spinFppfYonedaIso

end CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaSheaf
