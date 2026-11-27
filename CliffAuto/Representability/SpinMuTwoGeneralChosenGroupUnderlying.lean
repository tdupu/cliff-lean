import CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare
import CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso

/-!
# Underlying affine map of the chosen Hopf Spin group comparison

For `thm:short-exact-sequence` (auto-tex L3594–L3614), compare the
group-scheme isomorphism with the already checked isomorphism of
underlying affine schemes. This pins down the chosen coordinate map
used when transporting the scalar quotient.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenGroupUnderlying

open SpinMuTwoGeneralChosenGroupIso SpinMuTwoGeneralChosenCoordIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The chosen Hopf-to-matrix Spin group isomorphism has the checked
chosen-coordinate affine scheme map as its underlying morphism. -/
theorem chosenHopfToSpinGrpQIso_underlying :
    (chosenHopfToSpinGrpQIso M).hom.hom.hom =
      (chosenSpinSpecIsoQ M).hom := by
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenGroupUnderlying.chosenHopfToSpinGrpQIso_underlying

end CliffAuto.Representability.SpinMuTwoGeneralChosenGroupUnderlying
