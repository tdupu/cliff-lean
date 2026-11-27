import CliffAuto.Representability.SpinMuTwoCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective
import CliffAuto.Representability.SpinMuTwoCandidateProjectionSheafCompare
import CliffAuto.Representability.SpinMuTwoCandidateProjectionPresheaf

/-!
# Point map of the represented scalar quotient projection

For chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the group-valued affine fppf
projection with restriction of Spin coordinate functions to the
classified scalar coinvariant subring. The big-site and arbitrary-form
claims remain separate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoCandidateProjectionPoints

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateGroupProjection SpinMuTwoCandidateSheaf
open SpinMuTwoCandidateCosetSurjective
open SpinMuTwoCandidateProjectionSheafCompare
open SpinMuTwoCandidateProjectionPresheaf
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

/-- On affine test algebras, the represented group quotient projection
restricts coordinate functions along the coinvariant inclusion. -/
theorem candidateGroupProjection_on_points :
    CategoryTheory.toSheafify J (P M) ≫
        eqToHom (congrArg
          (fun Z : Sheaf (CommAlgCat.fppfTopology ℤ) (Type 1) => Z.obj)
          (CommHopfAlgCat.pointsFppfGroupObject_X_eq (H M)).symm) ≫
          (candidateGroupProjection M).hom.hom.hom =
      eqToHom (pointsPresheafGrp_X_eq_pointsPresheaf M) ≫
        candidateProjection M := by
  rw [candidateGroupProjection_presheaf_map M]
  have h := congrArg (fun f => f ≫ (quotientToCandidate M).hom)
    (CommHopfAlgCat.toSheafify_comp_fppfHomogeneousQuotientSheafProjection
      (H M) (scalarIdeal M))
  dsimp only [H] at h
  simp only [Category.assoc, quotientToCandidate_comp] at h
  simpa only [P, J, H, candidateGroupSheaf, Category.assoc] using h

#print axioms CliffAuto.Representability.SpinMuTwoCandidateProjectionPoints.pointsPresheafGrp_X_eq_pointsPresheaf
#print axioms CliffAuto.Representability.SpinMuTwoCandidateProjectionPoints.candidateGroupProjection_on_points

end CliffAuto.Representability.SpinMuTwoCandidateProjectionPoints
