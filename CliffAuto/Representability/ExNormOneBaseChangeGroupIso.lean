import CliffAuto.Representability.ExNormOneBaseChangeMapTensorEq

/-!
# Isomorphism of the actual rational base changes

For `L8290-example` (auto tex lines 7994–7998), the scalar extension of
the integral rescaling morphism is an isomorphism of group schemes over `Spec ℚ`
when the integer scaling parameter is nonzero.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeGroupIso

open CategoryTheory AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseRescaleAlgEquiv
open CliffAuto.Representability.ExNormOneBaseRescaleInverse
open CliffAuto.Representability.ExNormOneBaseChangeMapTensorEq
open CliffAuto.Representability.ExNormOneIntegralGroupMap
open CliffAuto.Representability.ExNormOneScalarRescale

theorem baseRescaleSpec_isIso (n a : ℤ) (ha : a ≠ 0) :
    IsIso (Spec.map (CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom :
      CommRingCat.of (BaseCoord n) ⟶ CommRingCat.of (BaseCoord (n * a ^ 2)))) := by
  let e : CommRingCat.of (BaseCoord n) ≅ CommRingCat.of (BaseCoord (n * a ^ 2)) := {
    hom := CommRingCat.ofHom (baseRescaleAlgHom n a).toRingHom
    inv := CommRingCat.ofHom (baseRescaleInv n a ha).toRingHom
    hom_inv_id := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact congrArg (fun f : BaseCoord n →ₐ[ℚ] BaseCoord n => f x)
        (inv_comp_rescale n a ha)
    inv_hom_id := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact congrArg (fun f : BaseCoord (n * a ^ 2) →ₐ[ℚ]
        BaseCoord (n * a ^ 2) => f x) (rescale_comp_inv n a ha)
  }
  change IsIso (Scheme.Spec.mapIso e.op).hom
  infer_instance

theorem baseChangeGrpHom_isIso (n a : ℤ) (ha : a ≠ 0) :
    IsIso (baseChangeGrpHom n a) := by
  have hScheme : IsIso (baseChangeGrpHom n a).hom.hom.left := by
    rw [baseChangeGrpHom_left_eq_tensor]
    apply IsIso.comp_isIso'
    · exact (ExNormOneBaseRescaleSpecProjections.rawTensorSchemeIso (n * a ^ 2)).isIso_hom
    · apply IsIso.comp_isIso'
      · exact baseRescaleSpec_isIso n a ha
      · exact (ExNormOneBaseRescaleSpecProjections.rawTensorSchemeIso n).isIso_inv
  have hOverMap : IsIso ((Over.forget _).map (baseChangeGrpHom n a).hom.hom) := by
    change IsIso (baseChangeGrpHom n a).hom.hom.left
    exact hScheme
  have hOver : IsIso (baseChangeGrpHom n a).hom.hom := by
    letI := hOverMap
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hMonMap : IsIso ((Mon.forget _).map (baseChangeGrpHom n a).hom) := by
    change IsIso (baseChangeGrpHom n a).hom.hom
    exact hOver
  have hMon : IsIso (baseChangeGrpHom n a).hom := by
    letI := hMonMap
    exact isIso_of_reflects_iso _ (Mon.forget _)
  letI : (Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).ReflectsIsomorphisms :=
    (Grp.fullyFaithfulForget₂Mon _).reflectsIsomorphisms
  letI : IsIso ((Grp.forget₂Mon _).map (baseChangeGrpHom n a)) := by
    change IsIso (baseChangeGrpHom n a).hom
    exact hMon
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _)

#print axioms baseRescaleSpec_isIso
#print axioms baseChangeGrpHom_isIso

end CliffAuto.Representability.ExNormOneBaseChangeGroupIso
