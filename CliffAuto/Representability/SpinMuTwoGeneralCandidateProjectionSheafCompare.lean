import CliffAuto.Representability.SpinMuTwoGeneralSheafProjectionCompare
import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective

/-!
# Comparing the represented scalar quotient projection

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), identify the transported group-valued
affine-fppf quotient projection with the homogeneous quotient
followed by its coinvariant representative.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionSheafCompare

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralFppfQuotient SpinMuTwoGeneralNormalCoset
open SpinMuTwoGeneralSheafProjectionCompare SpinMuTwoGeneralCandidateGroupProjection
open SpinMuTwoGeneralCandidateCosetDescent SpinMuTwoGeneralCandidateCosetIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The underlying represented group projection is the scalar-coset
sheaf projection followed by the coinvariant comparison. -/
theorem candidateGroupProjection_eq_cosets :
    (candidateGroupProjection M).hom.hom =
      CommHopfAlgCat.fppfHomogeneousQuotientSheafProjection
          (spinHopfObjQ M).unop (scalarIdealQ M) ≫
        quotientToCandidate M := by
  change (scalarFppfProjectionQ M).hom.hom ≫
      (groupQuotientCandidateIso M).hom = _
  calc
    _ = ((scalarFppfProjectionQ M).hom.hom ≫
          eqToHom (fppfQuotientUnderlying_eq_cosets M)) ≫
          quotientToCandidate M := by
      rfl
    _ = _ := by rw [fppfProjection_eq_homogeneous]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionSheafCompare.candidateGroupProjection_eq_cosets

end CliffAuto.Representability.SpinMuTwoGeneralCandidateProjectionSheafCompare
