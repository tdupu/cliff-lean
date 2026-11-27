import CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel
import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi

/-!
# Effective epimorphism underlying the big-fppf group projection

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form represented projection is an effective epimorphism after
forgetting its group structure. This is the descent input for the
remaining group-sheaf quotient universal property.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfGroupEffectiveEpi

open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralCandidateBigFppfLiftedEpi
open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614): the underlying
map of the represented matrix-form group-sheaf projection is an effective
epimorphism of type-valued sheaves on the big fppf site. -/
theorem candidateBigFppfProjection_underlying_effectiveEpi :
    EffectiveEpi (candidateBigFppfProjection M).hom.hom := by
  rw [candidateBigFppfProjection_underlying]
  exact projection_effectiveEpi M

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfGroupEffectiveEpi.candidateBigFppfProjection_underlying_effectiveEpi

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfGroupEffectiveEpi
