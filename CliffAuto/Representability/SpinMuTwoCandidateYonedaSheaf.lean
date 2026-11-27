import CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Affine Yoneda form of the chosen Spin fppf sheaf

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), lift the checked presheaf point
comparison to an isomorphism of underlying fppf sheaves. This is
the carrier comparison needed to reflect the represented quotient
projection to an affine group-object map.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoCandidateYonedaSheaf

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoCandidateProjectionPoints
open SpinMuTwoCandidateYonedaPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ

/-- The sheafification of chosen Spin points is the affine Yoneda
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

#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaSheaf.spinFppfYonedaIso

end CliffAuto.Representability.SpinMuTwoCandidateYonedaSheaf
