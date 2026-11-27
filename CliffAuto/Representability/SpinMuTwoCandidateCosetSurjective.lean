import CliffAuto.Representability.SpinMuTwoCandidateCosetDescent

/-!
# Local surjectivity of the scalar quotient comparison

For the chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the descended map from the affine fppf
scalar quotient to the represented coinvariant candidate is locally
surjective. Injectivity and hence representability still require the
pointwise fiber comparison.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateSheaf SpinMuTwoCandidateCosetDescent

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The descended quotient map restricts to the candidate projection
on matrix-form Spin points. -/
theorem quotientToCandidate_comp :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection
        (spinHopfObj M).unop (scalarIdeal M) ≫
      (quotientToCandidate M).hom = candidateProjection M := by
  simpa only [quotientToCandidate] using
    (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply
      (spinHopfObj M).unop (scalarIdeal M) (candidateSheaf M)
      (candidateProjection M) (candidateProjection_invariant M))

/-- The represented coinvariant candidate is reached fppf-locally
from the homogeneous scalar quotient sheaf. -/
theorem quotientToCandidate_isLocallySurjective :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology ℤ)
      (quotientToCandidate M).hom := by
  haveI := candidateProjection_isLocallySurjective M
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac
    (CommAlgCat.fppfTopology ℤ) (quotientToCandidate_comp M)

#print axioms CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective.quotientToCandidate_comp
#print axioms CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective.quotientToCandidate_isLocallySurjective

end CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective
