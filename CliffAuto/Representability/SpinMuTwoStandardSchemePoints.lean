import CliffAuto.Representability.SpinMuTwoStandardAffinePoints

/-!
# Points of the standard μ₂ Hopf spectrum on arbitrary schemes

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the standard
integral μ₂ Hopf spectrum has roots of unity as its points over every
scheme relative to `Spec ℤ`. This uses Tau Ceti's multiplicative
relative Γ–Spec comparison and does not identify the separately
constructed `specGrpObj` group structure.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoStandardSchemePoints

open SpinMuTwoRoot SpinMuTwoStandardAffinePoints

/-- Points of the standard displayed μ₂ Hopf spectrum on an arbitrary
relative test scheme are roots of unity in its global sections. -/
noncomputable def standardSchemePointEquiv
    (T : Over (Spec (CommRingCat.of ℤ))) :
    (T ⟶ (Spec (CommRingCat.of MuTwoCoord)).asOver
      (Spec (CommRingCat.of ℤ))) ≃*
      rootsOfUnity 2 ((algΓ (CommRingCat.of ℤ)).obj T).unop :=
  (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv MuTwoCoord T).trans
    (TauCeti.RootsOfUnityGroup.pointsMulEquiv
      (R := ℤ) (A := ((algΓ (CommRingCat.of ℤ)).obj T).unop) 2)

/-- Precomposition of a scheme point corresponds to restriction of its
root of unity along the induced map on relative global sections. -/
theorem standardSchemePointEquiv_natural
    {S T : Over (Spec (CommRingCat.of ℤ))} (φ : S ⟶ T)
    (g : T ⟶ (Spec (CommRingCat.of MuTwoCoord)).asOver
      (Spec (CommRingCat.of ℤ))) :
    standardSchemePointEquiv S (φ ≫ g) =
      restrictRootsOfUnity
        ((algΓ (CommRingCat.of ℤ)).map φ).unop.hom.toMonoidHom 2
        (standardSchemePointEquiv T g) := by
  unfold standardSchemePointEquiv
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply,
    TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_precomp,
    TauCeti.RootsOfUnityGroup.pointsMulEquiv_mapValue]

/-- A root in the global sections gives its scheme point by first using
the relative Γ–Spec unit and then the standard affine spectrum map. -/
theorem standardSchemePointEquiv_symm_apply
    (T : Over (Spec (CommRingCat.of ℤ)))
    (ζ : rootsOfUnity 2 ((algΓ (CommRingCat.of ℤ)).obj T).unop) :
    (standardSchemePointEquiv T).symm ζ =
      (algΓAlgSpecAdjunction (CommRingCat.of ℤ)).unit.app T ≫
        AlgebraicGeometry.Spec.mapMulEquiv
          ((TauCeti.RootsOfUnityGroup.pointsMulEquiv
            (R := ℤ) (A := ((algΓ (CommRingCat.of ℤ)).obj T).unop) 2).symm ζ) := by
  change (TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv MuTwoCoord T).symm
      ((TauCeti.RootsOfUnityGroup.pointsMulEquiv
        (R := ℤ) (A := ((algΓ (CommRingCat.of ℤ)).obj T).unop) 2).symm ζ) = _
  rw [TauCeti.CommHopfAlgCat.schemePointsAlgΓMulEquiv_symm_apply]

#print axioms CliffAuto.Representability.SpinMuTwoStandardSchemePoints.standardSchemePointEquiv
#print axioms CliffAuto.Representability.SpinMuTwoStandardSchemePoints.standardSchemePointEquiv_natural
#print axioms CliffAuto.Representability.SpinMuTwoStandardSchemePoints.standardSchemePointEquiv_symm_apply

end CliffAuto.Representability.SpinMuTwoStandardSchemePoints
