import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetFibers
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Local injectivity of the scalar quotient comparison

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the affine scalar coset presheaf maps
injectively to the represented coinvariant candidate. Its
sheafification therefore maps locally injectively to that candidate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetInjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralCandidateCosetDescent
open SpinMuTwoGeneralCandidateCosetSurjective SpinMuTwoGeneralCandidateCosetFibers

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev I := scalarIdealQ M
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ

/-- The coinvariant candidate map on scalar cosets before sheafification. -/
noncomputable def cosetPresheafToCandidate :
    CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M) ⟶
      (candidateSheaf M).obj :=
  CommHopfAlgCat.homogeneousQuotientPresheafLift
    (H M) (I M) (candidateProjection M) (candidateProjection_invariant M)

/-- Distinct scalar cosets have distinct coinvariant-candidate images. -/
theorem cosetPresheafToCandidate_injective
    (A : ((CommAlgCat.{0} ℤ)ᵒᵖ)ᵒᵖ) :
    Function.Injective ((cosetPresheafToCandidate M).app A) := by
  intro x y hxy
  induction x using CommHopfAlgCat.homogeneousQuotientPresheaf_induction_on
      (H M) (I M) with
  | h g =>
    induction y using CommHopfAlgCat.homogeneousQuotientPresheaf_induction_on
        (H M) (I M) with
    | h h =>
      have hc : (candidateProjection M).app A (ULift.up g) =
          (candidateProjection M).app A (ULift.up h) := by
        simpa only [cosetPresheafToCandidate,
          CommHopfAlgCat.homogeneousQuotientPresheafLift_app_mk] using hxy
      exact (candidateProjection_eq_iff_cosetProjection_eq M A g h).mp hc

/-- The sheaf map is induced by the objectwise coset map. -/
theorem cosetPresheafToCandidate_factor :
    toSheafify J
        (CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M)) ≫
      (quotientToCandidate M).hom = cosetPresheafToCandidate M := by
  apply CommHopfAlgCat.homogeneousQuotientPresheaf_hom_ext (H M) (I M)
  calc
    CommHopfAlgCat.homogeneousQuotientPresheafProjection (H M) (I M) ≫
        (toSheafify J
          (CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M)) ≫
          (quotientToCandidate M).hom)
      = CommHopfAlgCat.fppfHomogeneousQuotientProjection (H M) (I M) ≫
          (quotientToCandidate M).hom := (Category.assoc _ _ _).symm
    _ = candidateProjection M := quotientToCandidate_comp M
    _ = CommHopfAlgCat.homogeneousQuotientPresheafProjection (H M) (I M) ≫
        cosetPresheafToCandidate M := by
          ext A x
          obtain ⟨x⟩ := x
          rfl

/-- The descended scalar quotient map is locally injective on the affine fppf site. -/
theorem quotientToCandidate_isLocallyInjective :
    Presheaf.IsLocallyInjective J (quotientToCandidate M).hom := by
  haveI : Presheaf.IsLocallyInjective J (cosetPresheafToCandidate M) :=
    Presheaf.isLocallyInjective_of_injective J (cosetPresheafToCandidate M)
      (cosetPresheafToCandidate_injective M)
  exact (Presheaf.comp_isLocallyInjective_iff J
    (toSheafify J
      (CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M)))
    (quotientToCandidate M).hom).mp (by
      rw [cosetPresheafToCandidate_factor M]
      infer_instance)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetInjective.cosetPresheafToCandidate_injective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetInjective.quotientToCandidate_isLocallyInjective

end CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetInjective
