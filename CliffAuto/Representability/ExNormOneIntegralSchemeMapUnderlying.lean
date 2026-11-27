import CliffAuto.Representability.ExNormOneBaseRescaleAlgEquiv

/-!
# Underlying scheme map of integral rescaling

For `L8290-example` (auto tex lines 7994–7998), this identifies the
represented integral group-scheme morphism with the contravariant `Spec`
map of its coordinate-ring homomorphism. It is a bridge toward the actual
categorical base-change morphism.
-/

namespace CliffAuto.Representability.ExNormOneIntegralSchemeMapUnderlying

open CategoryTheory Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneIntegralGroupMap
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying

theorem integralGroupSchemeHom_left_eq (n a : ℤ) :
    (integralGroupSchemeHom n a).hom.hom.left =
      Spec.map (CommRingCat.ofHom (integralRescaleRingHom n a)) := by
  rw [← integralCoordGrpHom_ringHom_eq]
  rfl

#print axioms integralGroupSchemeHom_left_eq

end CliffAuto.Representability.ExNormOneIntegralSchemeMapUnderlying
