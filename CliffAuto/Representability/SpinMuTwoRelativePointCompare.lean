import CliffAuto.Representability.SpinMuTwoRootRelativePoints

/-!
# Pointwise comparison of the two relative μ₂ group structures

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the represented
scalar group and the standard Hopf-spectrum group both have roots of
unity as points on every relative test scheme. This compares their point
groups; naturality and the induced group-scheme isomorphism are separate.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoRelativePointCompare

open SpinMuTwoRelative SpinMuTwoRootRelativePoints
open SpinMuTwoStandardSchemePoints SpinMuTwoRoot

/-- The manuscript scalar group and the displayed standard Hopf-spectrum
group have isomorphic point groups on every relative test scheme. -/
noncomputable def relativePointEquiv
    (T : Over (Spec (CommRingCat.of ℤ))) :
    (T ⟶ muTwoRelative.X) ≃*
      (T ⟶ (Spec (CommRingCat.of MuTwoCoord)).asOver
        (Spec (CommRingCat.of ℤ))) :=
  (rootRelativePointEquiv T).trans (standardSchemePointEquiv T).symm

/-- The point-group comparison commutes with precomposition by any
relative test-scheme morphism. -/
theorem relativePointEquiv_natural
    {S T : Over (Spec (CommRingCat.of ℤ))} (φ : S ⟶ T)
    (g : T ⟶ muTwoRelative.X) :
    relativePointEquiv S (φ ≫ g) =
      φ ≫ relativePointEquiv T g := by
  apply (standardSchemePointEquiv S).injective
  rw [standardSchemePointEquiv_natural]
  change (standardSchemePointEquiv S)
      ((standardSchemePointEquiv S).symm (rootRelativePointEquiv S (φ ≫ g))) =
    restrictRootsOfUnity
      ((algΓ (CommRingCat.of ℤ)).map φ).unop.hom.toMonoidHom 2
      ((standardSchemePointEquiv T)
        ((standardSchemePointEquiv T).symm (rootRelativePointEquiv T g)))
  have hS := (standardSchemePointEquiv S).apply_symm_apply
    (rootRelativePointEquiv S (φ ≫ g))
  have hT := (standardSchemePointEquiv T).apply_symm_apply
    (rootRelativePointEquiv T g)
  rw [hS, hT]
  exact (rootRelativePointEquiv_natural φ g).trans (by rfl)

#print axioms CliffAuto.Representability.SpinMuTwoRelativePointCompare.relativePointEquiv
#print axioms CliffAuto.Representability.SpinMuTwoRelativePointCompare.relativePointEquiv_natural

end CliffAuto.Representability.SpinMuTwoRelativePointCompare
