import CliffAuto.Representability.SpinMuTwoCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective
import CliffAuto.Representability.SpinMuTwoCandidateProjectionSheafCompare

/-!
# Presheaf map of the represented scalar quotient projection

For chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the group-valued affine fppf
projection with the scalar-coset sheaf map after forgetting to
underlying affine presheaves. The explicit affine-point formula,
big-site and arbitrary-form claims remain separate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoCandidateProjectionPresheaf

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateGroupProjection SpinMuTwoCandidateSheaf
open SpinMuTwoCandidateCosetSurjective
open SpinMuTwoCandidateProjectionSheafCompare
open SpinMuTwoCandidateCosetDescent

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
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
          (spinHopfObj M).unop (scalarIdeal M)).hom ≫
        (quotientToCandidate M).hom := by
  simpa only [candidateGroupSheaf, ObjectProperty.FullSubcategory.comp_hom] using
    congrArg
      (fun f : (CommHopfAlgCat.pointsFppfGroupObject
          (spinHopfObj M).unop).X ⟶ candidateSheaf M => f.hom)
      (candidateGroupProjection_eq_cosets M)

#print axioms CliffAuto.Representability.SpinMuTwoCandidateProjectionPresheaf.pointsPresheafGrp_X_eq_pointsPresheaf
#print axioms CliffAuto.Representability.SpinMuTwoCandidateProjectionPresheaf.candidateGroupProjection_presheaf_map

end CliffAuto.Representability.SpinMuTwoCandidateProjectionPresheaf
