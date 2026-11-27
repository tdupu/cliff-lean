import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetInjective

/-!
# The matrix-form scalar quotient represents its affine fppf sheaf

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the fppf homogeneous quotient of Spin by
its classified scalar `μ₂` subgroup is isomorphic, on the affine
fppf site, to the sheaf represented by the scalar coinvariant
candidate. This is the affine representability comparison; it does
not address arbitrary quadratic forms or the other source clauses.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetIso

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralCandidateCosetDescent
open SpinMuTwoGeneralCandidateCosetSurjective SpinMuTwoGeneralCandidateCosetInjective

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The quotient comparison is an isomorphism of affine fppf sheaves. -/
theorem quotientToCandidate_isIso : IsIso (quotientToCandidate M) := by
  exact (Sheaf.isLocallyBijective_iff_isIso (quotientToCandidate M)).mp
    ⟨quotientToCandidate_isLocallyInjective M,
      quotientToCandidate_isLocallySurjective M⟩

/-- The fppf scalar quotient is represented by the affine coinvariant
candidate for every integral matrix form. -/
noncomputable def quotientCandidateIso :
    CommHopfAlgCat.fppfHomogeneousQuotient
        (spinHopfObjQ M).unop (scalarIdealQ M) ≅
      candidateSheaf M := by
  letI := quotientToCandidate_isIso M
  exact asIso (quotientToCandidate M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetIso.quotientToCandidate_isIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetIso.quotientCandidateIso

end CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetIso
