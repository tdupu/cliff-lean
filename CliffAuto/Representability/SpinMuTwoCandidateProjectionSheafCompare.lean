import CliffAuto.Representability.SpinMuTwoSheafProjectionCompare
import CliffAuto.Representability.SpinMuTwoCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoCandidateCosetSurjective

/-!
# Comparing the represented scalar quotient projection

For chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), identify the transported group-valued
affine-fppf quotient projection with the homogeneous quotient
followed by its coinvariant representative.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoCandidateProjectionSheafCompare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoFppfQuotient SpinMuTwoNormalCoset
open SpinMuTwoSheafProjectionCompare SpinMuTwoCandidateGroupProjection
open SpinMuTwoCandidateCosetDescent SpinMuTwoCandidateCosetIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The underlying represented group projection is the scalar-coset
sheaf projection followed by the coinvariant comparison. -/
theorem candidateGroupProjection_eq_cosets :
    (candidateGroupProjection M).hom.hom =
      CommHopfAlgCat.fppfHomogeneousQuotientSheafProjection
          (spinHopfObj M).unop (scalarIdeal M) ≫
        quotientToCandidate M := by
  change (scalarFppfProjection M).hom.hom ≫
      (groupQuotientCandidateIso M).hom = _
  calc
    _ = ((scalarFppfProjection M).hom.hom ≫
          eqToHom (fppfQuotientUnderlying_eq_cosets M)) ≫
          quotientToCandidate M := by
      rfl
    _ = _ := by rw [fppfProjection_eq_homogeneous]

#print axioms CliffAuto.Representability.SpinMuTwoCandidateProjectionSheafCompare.candidateGroupProjection_eq_cosets

end CliffAuto.Representability.SpinMuTwoCandidateProjectionSheafCompare
