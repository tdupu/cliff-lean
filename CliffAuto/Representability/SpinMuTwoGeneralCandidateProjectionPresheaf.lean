import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective
import CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionSheafCompare

/-!
# Presheaf map of the represented scalar quotient projection

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the group-valued affine fppf
projection with the scalar-coset sheaf map after forgetting to
underlying affine presheaves. The explicit affine-point formula,
big-site and basis-free claims remain separate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPresheaf

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateGroupProjection SpinMuTwoGeneralCandidateSheaf
open SpinMuTwoGeneralCandidateCosetSurjective
open SpinMuTwoGeneralCandidateProjectionSheafCompare
open SpinMuTwoGeneralCandidateCosetDescent

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev P := (CommHopfAlgCat.pointsPresheafGrp (H M)).X

/-- The group-object carrier presheaf is the universe lift of the
ordinary Spin-point presheaf. -/
theorem pointsPresheafGrp_X_eq_pointsPresheaf :
    P M = HopfAlgebra.pointsPresheaf (H M) ⋙ uliftFunctor.{1, 0} :=
  (CommHopfAlgCat.pointsPresheafGrp_X_eq (H M)).trans
    (CommHopfAlgCat.pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift (H M))

/-- After forgetting the sheaf structure, the represented group
projection is the homogeneous quotient projection followed by the
coinvariant comparison. -/
theorem candidateGroupProjection_presheaf_map :
    (candidateGroupProjection M).hom.hom.hom =
      (CommHopfAlgCat.fppfHomogeneousQuotientSheafProjection
          (spinHopfObjQ M).unop (scalarIdealQ M)).hom ≫
        (quotientToCandidate M).hom := by
  simpa only [candidateGroupSheaf, ObjectProperty.FullSubcategory.comp_hom] using
    congrArg
      (fun f : (CommHopfAlgCat.pointsFppfGroupObject
          (spinHopfObjQ M).unop).X ⟶ candidateSheaf M => f.hom)
      (candidateGroupProjection_eq_cosets M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPresheaf.pointsPresheafGrp_X_eq_pointsPresheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPresheaf.candidateGroupProjection_presheaf_map

end CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPresheaf
