import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetDescent

/-!
# Local surjectivity of the scalar quotient comparison

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the descended map from the affine fppf
scalar quotient to the represented coinvariant candidate is locally
surjective. Injectivity and hence representability still require the
pointwise fiber comparison.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralCandidateCosetDescent

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The descended quotient map restricts to the candidate projection
on integral matrix-form Spin points. -/
theorem quotientToCandidate_comp :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection
        (spinHopfObjQ M).unop (scalarIdealQ M) ≫
      (quotientToCandidate M).hom = candidateProjection M := by
  simpa only [quotientToCandidate] using
    (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply
      (spinHopfObjQ M).unop (scalarIdealQ M) (candidateSheaf M)
      (candidateProjection M) (candidateProjection_invariant M))

/-- The represented coinvariant candidate is reached fppf-locally
from the homogeneous scalar quotient sheaf. -/
theorem quotientToCandidate_isLocallySurjective :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology ℤ)
      (quotientToCandidate M).hom := by
  haveI := candidateProjection_isLocallySurjective M
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac
    (CommAlgCat.fppfTopology ℤ) (quotientToCandidate_comp M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective.quotientToCandidate_comp
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective.quotientToCandidate_isLocallySurjective

end CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective
