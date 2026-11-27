import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective
import CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionSheafCompare
import CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPresheaf

/-!
# Point map of the represented scalar quotient projection

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the group-valued affine fppf
projection with restriction of Spin coordinate functions to the
classified scalar coinvariant subring. The big-site and arbitrary-form
claims remain separate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPoints

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateGroupProjection SpinMuTwoGeneralCandidateSheaf
open SpinMuTwoGeneralCandidateCosetSurjective
open SpinMuTwoGeneralCandidateProjectionSheafCompare
open SpinMuTwoGeneralCandidateProjectionPresheaf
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
      (H M) (scalarIdealQ M))
  dsimp only [H] at h
  simp only [Category.assoc, quotientToCandidate_comp] at h
  simpa only [P, J, H, candidateGroupSheaf, Category.assoc] using h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPoints.pointsPresheafGrp_X_eq_pointsPresheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPoints.candidateGroupProjection_on_points

end CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionPoints
