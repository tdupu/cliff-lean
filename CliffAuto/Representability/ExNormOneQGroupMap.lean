import CliffAuto.Representability.ExNormOneQGroup
import CliffAuto.Representability.ExNormOneQRescale

/-!
# Comparing the rational norm-one group-scheme map with the displayed map

For `L8290-example` (auto tex lines 7991–7996), the group-scheme
isomorphism and the coordinate isomorphism must be identified before
calling the displayed rescaling a group-scheme isomorphism.
-/

namespace CliffAuto.Representability.ExNormOneQGroupMap

open CategoryTheory Opposite
open CliffAuto.Representability.ExNormOneQCoord
open CliffAuto.Representability.ExNormOneQGroup

/-- The underlying opposite-algebra morphism of the group-object
isomorphism is the one obtained by forgetting group structure. -/
theorem rationalCoordGrpIso_underlying (n a : ℚ) (ha : a ≠ 0) :
    (rationalCoordGrpIso n a ha).hom.hom.hom =
      (ExNormOneYoneda.representedOppIso n a ha
        (coordObj (n * a ^ 2)) (coordObj n)
        (ExNormOneQCoord.pointIso (n * a ^ 2))
        (ExNormOneQCoord.pointIso n)).hom := by
  rfl

/-- The group-scheme isomorphism induces the displayed coordinate-algebra
map `x ↦ ax`, `y ↦ y`. -/
theorem rationalCoordGrpIso_algHom_eq_rescale (n a : ℚ) (ha : a ≠ 0) :
    (rationalCoordGrpIso n a ha).hom.hom.hom.unop.hom =
      ExNormOneQRescale.rescaleAlgHom n a := by
  rw [rationalCoordGrpIso_underlying]
  change (ExNormOneYoneda.rationalCoordAlgEquiv n a ha).toAlgHom =
    ExNormOneQRescale.rescaleAlgHom n a
  exact (ExNormOneQRescale.rescaleAlgHom_eq_rationalCoordAlgEquiv n a ha).symm

#print axioms rationalCoordGrpIso_underlying
#print axioms rationalCoordGrpIso_algHom_eq_rescale

end CliffAuto.Representability.ExNormOneQGroupMap
