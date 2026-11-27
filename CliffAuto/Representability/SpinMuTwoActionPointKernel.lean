import CliffAuto.Representability.SpinMuTwoCanonicalPullback

/-!
# Coinvariant-equal Spin points give scalar action points

For chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), two affine Spin points with equal images in
the scalar coinvariant candidate lift to a point of the scalar action
relation. This is the pointwise consequence of the checked pullback
square, prior to identifying the fppf quotient sheaf.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace CliffAuto.Representability.SpinMuTwoActionPointKernel

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoActionRelation
open SpinMuTwoCanonicalPullback

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants

/-- Coinvariant-equal Spin points extend to a point of the scalar action
relation, with the given source and target Spin points. -/
theorem exists_actionPoint_of_eq_coinvariants (A : CommRingCat.{0})
    (x y : SpinCoord M →+* A)
    (hxy : x.comp (algebraMap (Coinvariants M) (SpinCoord M)) =
      y.comp (algebraMap (Coinvariants M) (SpinCoord M))) :
    ∃ r : actionCoord M →+* A,
      r.comp (actionSource M) = x ∧ r.comp (actionTarget M) = y := by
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
  · have h : CommRingCat.ofHom (actionSource M) ≫ r =
        CommRingCat.ofHom x := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, hr] using htx
    exact congrArg CommRingCat.Hom.hom h
  · have h : CommRingCat.ofHom (actionTarget M) ≫ r =
        CommRingCat.ofHom y := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, hr] using hty
    exact congrArg CommRingCat.Hom.hom h

/-- An affine scalar-action point is determined by its two Spin endpoints. -/
theorem actionPoint_unique (A : CommRingCat.{0})
    (x y : SpinCoord M →+* A)
    (r s : actionCoord M →+* A)
    (hrx : r.comp (actionSource M) = x)
    (hry : r.comp (actionTarget M) = y)
    (hsx : s.comp (actionSource M) = x)
    (hsy : s.comp (actionTarget M) = y) : r = s := by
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

#print axioms CliffAuto.Representability.SpinMuTwoActionPointKernel.exists_actionPoint_of_eq_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoActionPointKernel.actionPoint_unique

end CliffAuto.Representability.SpinMuTwoActionPointKernel
