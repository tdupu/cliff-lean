import CliffAuto.Representability.ExNormOneIntegralSchemeMapUnderlying

/-!
# Projections of the actual base-changed rescaling map

For `L8290-example` (auto tex lines 7994–7998), these equations expose
the scheme map underlying the categorical pullback of the integral group
scheme morphism. They are needed to compare it with the tensor-extended
coordinate-ring map.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeMapProjections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneIntegralGroupMap

noncomputable def baseArrow :
    Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

theorem baseChangeGrpHom_fst (n a : ℤ) :
    (baseChangeGrpHom n a).hom.hom.left ≫
      pullback.fst (integralGroupScheme n).X.hom baseArrow =
    pullback.fst (integralGroupScheme (n * a ^ 2)).X.hom baseArrow ≫
      (integralGroupSchemeHom n a).hom.hom.left := by
  change ((Over.pullback baseArrow).map
    (integralGroupSchemeHom n a).hom.hom).left ≫ _ = _
  simp [Over.pullback]

theorem baseChangeGrpHom_snd (n a : ℤ) :
    (baseChangeGrpHom n a).hom.hom.left ≫
      pullback.snd (integralGroupScheme n).X.hom baseArrow =
    pullback.snd (integralGroupScheme (n * a ^ 2)).X.hom baseArrow := by
  change ((Over.pullback baseArrow).map
    (integralGroupSchemeHom n a).hom.hom).left ≫ _ = _
  simp [Over.pullback]

#print axioms baseChangeGrpHom_fst
#print axioms baseChangeGrpHom_snd

end CliffAuto.Representability.ExNormOneBaseChangeMapProjections
