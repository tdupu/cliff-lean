import CliffAuto.Representability.ExNormOneBaseRescaleTensorNaturality

/-!
# Tensor model of the actual affine pullback

For `L8290-example` (auto tex lines 7994–7998), this keeps the
canonical pullback comparison in the tensor-product coordinate model,
before passing to the rational quotient presentation.
-/

namespace CliffAuto.Representability.ExNormOneBaseTensorSchemeIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeMapProjections
open CliffAuto.Representability.ExNormOneIntegralCoordGroup

/-- The actual pullback scheme, with the tensor-product coordinate ring. -/
noncomputable def baseTensorSchemeIso (n : ℤ) :
    (integralGroupSchemeBaseChange n).X.left ≅
      Spec (CommRingCat.of (BaseCoord n)) := by
  change pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (IntegralCoord n))))
      baseArrow ≅ _
  exact pullbackSymmetry _ _ ≪≫ pullbackSpecIso ℤ ℚ (IntegralCoord n)

theorem baseTensorSchemeIso_inv_fst (n : ℤ) :
    (baseTensorSchemeIso n).inv ≫
      pullback.fst (integralGroupScheme n).X.hom baseArrow =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight :
        IntegralCoord n →ₐ[ℤ] BaseCoord n).toRingHom) := by
  change ((pullbackSymmetry _ _ ≪≫
      pullbackSpecIso ℤ ℚ (IntegralCoord n)).inv) ≫ _ = _
  change ((pullbackSpecIso ℤ ℚ (IntegralCoord n)).inv ≫
      (pullbackSymmetry _ _).inv) ≫
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (IntegralCoord n))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) = _
  simp only [Category.assoc, pullbackSymmetry_inv_comp_fst,
    pullbackSpecIso_inv_snd]
  rfl

theorem baseTensorSchemeIso_inv_snd (n : ℤ) :
    (baseTensorSchemeIso n).inv ≫
      pullback.snd (integralGroupScheme n).X.hom baseArrow =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : ℚ →+* BaseCoord n)) := by
  change ((pullbackSymmetry _ _ ≪≫
      pullbackSpecIso ℤ ℚ (IntegralCoord n)).inv) ≫ _ = _
  change ((pullbackSpecIso ℤ ℚ (IntegralCoord n)).inv ≫
      (pullbackSymmetry _ _).inv) ≫
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (IntegralCoord n))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) = _
  simp only [Category.assoc, pullbackSymmetry_inv_comp_snd,
    pullbackSpecIso_inv_fst]

#print axioms baseTensorSchemeIso
#print axioms baseTensorSchemeIso_inv_fst
#print axioms baseTensorSchemeIso_inv_snd

end CliffAuto.Representability.ExNormOneBaseTensorSchemeIso
