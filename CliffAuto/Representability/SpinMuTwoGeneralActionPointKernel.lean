import CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback

/-!
# Coinvariant-equal Spin points give scalar action points

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), two affine Spin points with equal images in
the scalar coinvariant candidate lift to a point of the scalar action
relation. This is the pointwise consequence of the checked pullback
square, prior to identifying the fppf quotient sheaf.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace CliffAuto.Representability.SpinMuTwoGeneralActionPointKernel

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralActionRelation
open SpinMuTwoGeneralCanonicalPullback

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants

/-- Coinvariant-equal Spin points extend to a point of the scalar action
relation, with the given source and target Spin points. -/
theorem exists_actionPoint_of_eq_coinvariants (A : CommRingCat.{0})
    (x y : SpinCoord M →+* A)
    (hxy : x.comp (algebraMap (Coinvariants M) (SpinCoord M)) =
      y.comp (algebraMap (Coinvariants M) (SpinCoord M))) :
    ∃ r : actionCoordQ M →+* A,
      r.comp (actionSourceQ M) = x ∧ r.comp (actionTargetQ M) = y := by
  let π := Spec.map (CommRingCat.ofHom
    (algebraMap (Coinvariants M) (SpinCoord M)))
  let sx := Spec.map (CommRingCat.ofHom x)
  let sy := Spec.map (CommRingCat.ofHom y)
  have hxycat :
      CommRingCat.ofHom (algebraMap (Coinvariants M) (SpinCoord M)) ≫
        CommRingCat.ofHom x =
      CommRingCat.ofHom (algebraMap (Coinvariants M) (SpinCoord M)) ≫
        CommRingCat.ofHom y := by
    apply CommRingCat.Hom.ext
    exact hxy
  have hs : sx ≫ π = sy ≫ π := by
    dsimp [sx, sy, π]
    simp only [← Spec.map_comp, hxycat]
  obtain ⟨t, htx, hty⟩ := (scalarAction_isPullback M).exists_lift sx sy hs
  obtain ⟨r, hr⟩ := Spec.map_surjective t
  refine ⟨r.hom, ?_, ?_⟩
  · have h : CommRingCat.ofHom (actionSourceQ M) ≫ r =
        CommRingCat.ofHom x := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, hr] using htx
    exact congrArg CommRingCat.Hom.hom h
  · have h : CommRingCat.ofHom (actionTargetQ M) ≫ r =
        CommRingCat.ofHom y := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, hr] using hty
    exact congrArg CommRingCat.Hom.hom h

/-- An affine scalar-action point is determined by its two Spin endpoints. -/
theorem actionPoint_unique (A : CommRingCat.{0})
    (x y : SpinCoord M →+* A)
    (r s : actionCoordQ M →+* A)
    (hrx : r.comp (actionSourceQ M) = x)
    (hry : r.comp (actionTargetQ M) = y)
    (hsx : s.comp (actionSourceQ M) = x)
    (hsy : s.comp (actionTargetQ M) = y) : r = s := by
  have hmaps : Spec.map (CommRingCat.ofHom r) =
      Spec.map (CommRingCat.ofHom s) := by
    apply (scalarAction_isPullback M).hom_ext
    · simp only [← Spec.map_comp]
      exact congrArg (fun q : SpinCoord M →+* A =>
        Spec.map (CommRingCat.ofHom q)) (hrx.trans hsx.symm)
    · simp only [← Spec.map_comp]
      exact congrArg (fun q : SpinCoord M →+* A =>
        Spec.map (CommRingCat.ofHom q)) (hry.trans hsy.symm)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmaps)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointKernel.exists_actionPoint_of_eq_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointKernel.actionPoint_unique

end CliffAuto.Representability.SpinMuTwoGeneralActionPointKernel
