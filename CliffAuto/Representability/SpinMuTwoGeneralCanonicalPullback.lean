import CliffAuto.Representability.SpinMuTwoGeneralCanonicalSchemeIso
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The scalar action is the kernel pair of the affine candidate projection

For every integral matrix form `CFq M` in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the scalar canonical map identifies the action relation
with the self-fiber product of Spin over the scalar coinvariant
candidate. This is a scheme pullback property, independent of the
remaining fppf sheaf comparison and quotient group law.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralActionRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants

/-- The scalar action relation is the kernel pair of the candidate
projection, as a pullback square of schemes. -/
theorem scalarAction_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actionSourceQ M)))
      (Spec.map (CommRingCat.ofHom (actionTargetQ M)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  let π := Spec.map (CommRingCat.ofHom
    (algebraMap (Coinvariants M) (SpinCoord M)))
  let γ := Spec.map (CommRingCat.ofHom (scalarIdealQ M).canonicalMap.toRingHom)
  letI : IsIso γ :=
    SpinMuTwoGeneralCanonicalSchemeIso.scalarCanonicalMap_spec_isIso M
  let e : Spec (CommRingCat.of (actionCoordQ M)) ≅ pullback π π :=
    asIso γ ≪≫ (pullbackSpecIso (Coinvariants M) (SpinCoord M) (SpinCoord M)).symm
  apply (IsPullback.of_hasPullback π π).of_iso' e
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · change e.hom ≫ pullback.fst π π =
      Spec.map (CommRingCat.ofHom (actionSourceQ M)) ≫ (Iso.refl _).hom
    rw [Iso.refl_hom, Category.comp_id]
    change γ ≫ (pullbackSpecIso (Coinvariants M) (SpinCoord M) (SpinCoord M)).inv ≫
      pullback.fst π π = Spec.map (CommRingCat.ofHom (actionSourceQ M))
    rw [pullbackSpecIso_inv_fst]
    rw [← Spec.map_comp]
    apply Spec.map_inj.mpr
    ext x
    simp [γ, actionSourceQ, TauCeti.HopfIdeal.canonicalMap_tmul]
  · change e.hom ≫ pullback.snd π π =
      Spec.map (CommRingCat.ofHom (actionTargetQ M)) ≫ (Iso.refl _).hom
    rw [Iso.refl_hom, Category.comp_id]
    change γ ≫ (pullbackSpecIso (Coinvariants M) (SpinCoord M) (SpinCoord M)).inv ≫
      pullback.snd π π = Spec.map (CommRingCat.ofHom (actionTargetQ M))
    rw [pullbackSpecIso_inv_snd]
    rw [← Spec.map_comp]
    apply Spec.map_inj.mpr
    ext x
    simp [γ, actionTargetQ]
  · rfl
  · rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback.scalarAction_isPullback

end CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback
