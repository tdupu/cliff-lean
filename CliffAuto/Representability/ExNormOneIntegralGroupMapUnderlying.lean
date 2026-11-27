import CliffAuto.Representability.ExNormOneIntegralGroupMap

/-!
# Forgetting the integral rescaling group map

For `L8290-example` (auto-tex lines 7994–7998), compare the integral
group-object morphism with the opposite-algebra morphism extracted from
the same natural map after forgetting its group structure.
-/

namespace CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying

open CategoryTheory Opposite
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneIntegralRescale
open CliffAuto.Representability.ExNormOneIntegralGroupMap
open CliffAuto.Representability.ExNormOneBaseChangeNatural

/-- The integral coordinate-algebra map obtained by ordinary co-Yoneda. -/
noncomputable def integralRescaleOppHom (n a : ℤ) :
    op (integralCoordObj (n * a ^ 2)) ⟶ op (integralCoordObj n) :=
  Coyoneda.fullyFaithful.preimage
    ((integralPointIso (n * a ^ 2)).hom ≫
      Functor.whiskerRight (rescaleNatTrans n a) (forget GrpCat) ≫
      (integralPointIso n).inv)

/-- The represented group map has exactly that underlying opposite-algebra map. -/
theorem integralCoordGrpHom_underlying (n a : ℤ) :
    (integralCoordGrpHom n a).hom.hom = integralRescaleOppHom n a := by
  rfl

/-- The universal point in the integral coordinate ring. -/
noncomputable def universalPoint (n : ℤ) :
    ExNormOneScheme.Point (IntegralCoord n) (n : IntegralCoord n) :=
  (ExNormOneCoord.coordinateHomEquiv n (IntegralCoord n)) (RingHom.id _)

/-- The coordinate-ring map extracted from pointwise integral rescaling. -/
noncomputable def integralRescaleRingHom (n a : ℤ) :
    IntegralCoord n →+* IntegralCoord (n * a ^ 2) :=
  (ExNormOneCoord.coordinateHomEquiv n (IntegralCoord (n * a ^ 2))).symm
    ((rescaleHom n a (integralCoordObj (n * a ^ 2)))
      (universalPoint (n * a ^ 2)))

/-- The underlying ring map of the group-object morphism is the one
determined by the universal rescaled point. -/
theorem integralCoordGrpHom_ringHom_eq (n a : ℤ) :
    (integralCoordGrpHom n a).hom.hom.unop.hom.toRingHom =
      integralRescaleRingHom n a := by
  rfl

#print axioms integralRescaleOppHom
#print axioms integralCoordGrpHom_underlying
#print axioms universalPoint
#print axioms integralRescaleRingHom
#print axioms integralCoordGrpHom_ringHom_eq

end CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
