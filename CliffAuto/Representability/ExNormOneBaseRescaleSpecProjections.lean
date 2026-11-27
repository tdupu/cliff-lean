import CliffAuto.Representability.ExNormOneBaseTensorSchemeIso

/-!
# Spec-map projections of scalar-extended rescaling

For `L8290-example` (auto tex lines 7994–7998), the `Spec` map of the
tensor-extended coordinate homomorphism has the expected two projections
on the raw affine pullback.
-/

namespace CliffAuto.Representability.ExNormOneBaseRescaleSpecProjections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeMapProjections
open CliffAuto.Representability.ExNormOneBaseTensorSchemeIso
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
open CliffAuto.Representability.ExNormOneScalarRescale
open CliffAuto.Representability.ExNormOneBaseRescaleTensorNaturality

noncomputable def integralArrow (n : ℤ) :
    Spec (CommRingCat.of (IntegralCoord n)) ⟶ Spec (CommRingCat.of ℤ) :=
  (integralGroupScheme n).X.hom

/-- The raw affine pullback comparison, independent of the group-object wrapper. -/
noncomputable def rawTensorSchemeIso (n : ℤ) :
    pullback (integralArrow n) baseArrow ≅
      Spec (CommRingCat.of (BaseCoord n)) := by
  exact pullbackSymmetry _ _ ≪≫ pullbackSpecIso ℤ ℚ (IntegralCoord n)

theorem rawTensorSchemeIso_inv_fst (n : ℤ) :
    (rawTensorSchemeIso n).inv ≫ pullback.fst (integralArrow n) baseArrow =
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

theorem rawTensorSchemeIso_inv_snd (n : ℤ) :
    (rawTensorSchemeIso n).inv ≫ pullback.snd (integralArrow n) baseArrow =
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

theorem spec_rescale_fst (n a : ℤ) :
    (Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom) ≫
      (rawTensorSchemeIso n).inv) ≫ pullback.fst (integralArrow n) baseArrow =
    ((rawTensorSchemeIso (n * a ^ 2)).inv ≫
      pullback.fst (integralArrow (n * a ^ 2)) baseArrow) ≫
      Spec.map (CommRingCat.ofHom (integralRescaleRingHom n a)) := by
  simp only [Category.assoc, rawTensorSchemeIso_inv_fst]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem spec_rescale_snd (n a : ℤ) :
    (Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom) ≫
      (rawTensorSchemeIso n).inv) ≫ pullback.snd (integralArrow n) baseArrow =
    (rawTensorSchemeIso (n * a ^ 2)).inv ≫
      pullback.snd (integralArrow (n * a ^ 2)) baseArrow := by
  simp only [Category.assoc, rawTensorSchemeIso_inv_snd]
  rw [← Spec.map_comp]
  congr 1
  ext q
  exact baseRescaleAlgHom_includeLeft n a q

#print axioms rawTensorSchemeIso
#print axioms rawTensorSchemeIso_inv_fst
#print axioms rawTensorSchemeIso_inv_snd
#print axioms spec_rescale_fst
#print axioms spec_rescale_snd

end CliffAuto.Representability.ExNormOneBaseRescaleSpecProjections
