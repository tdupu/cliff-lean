import CliffAuto.Representability.ExNormOneBaseRescaleSpecProjections

/-!
# Coordinate description of the actual base-changed group-scheme map

For `L8290-example` (auto tex lines 7994–7998), compare the categorical
base-change map to the `Spec` map of the scalar-extended coordinate homomorphism.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeMapTensorEq

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeMapProjections
open CliffAuto.Representability.ExNormOneBaseTensorSchemeIso
open CliffAuto.Representability.ExNormOneBaseRescaleSpecProjections
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneIntegralGroupMap
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
open CliffAuto.Representability.ExNormOneIntegralSchemeMapUnderlying
open CliffAuto.Representability.ExNormOneBaseChangeMapProjections
open CliffAuto.Representability.ExNormOneScalarRescale

theorem baseChangeGrpHom_left_eq_tensor (n a : ℤ) :
    (baseChangeGrpHom n a).hom.hom.left =
      (rawTensorSchemeIso (n * a ^ 2)).hom ≫
        Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom) ≫
        (rawTensorSchemeIso n).inv := by
  change ((Over.pullback baseArrow).map
    (integralGroupSchemeHom n a).hom.hom).left = _
  apply pullback.hom_ext
  · change ((Over.pullback baseArrow).map
        (integralGroupSchemeHom n a).hom.hom).left ≫
        pullback.fst (integralArrow n) baseArrow =
      ((rawTensorSchemeIso (n * a ^ 2)).hom ≫
        Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom) ≫
        (rawTensorSchemeIso n).inv) ≫ pullback.fst (integralArrow n) baseArrow
    calc
      _ = pullback.fst (integralArrow (n * a ^ 2)) baseArrow ≫
          Spec.map (CommRingCat.ofHom (integralRescaleRingHom n a)) := by
            have h := baseChangeGrpHom_fst n a
            rw [integralGroupSchemeHom_left_eq] at h
            exact h
      _ = _ := by
        have h := congrArg (fun f =>
          (rawTensorSchemeIso (n * a ^ 2)).hom ≫ f) (spec_rescale_fst n a)
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp] using h.symm
  · change ((Over.pullback baseArrow).map
        (integralGroupSchemeHom n a).hom.hom).left ≫
        pullback.snd (integralArrow n) baseArrow =
      ((rawTensorSchemeIso (n * a ^ 2)).hom ≫
        Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom) ≫
        (rawTensorSchemeIso n).inv) ≫ pullback.snd (integralArrow n) baseArrow
    calc
      _ = pullback.snd (integralArrow (n * a ^ 2)) baseArrow := by
            exact baseChangeGrpHom_snd n a
      _ = _ := by
        have h := congrArg (fun f =>
          (rawTensorSchemeIso (n * a ^ 2)).hom ≫ f) (spec_rescale_snd n a)
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp] using h.symm

#print axioms baseChangeGrpHom_left_eq_tensor

end CliffAuto.Representability.ExNormOneBaseChangeMapTensorEq
