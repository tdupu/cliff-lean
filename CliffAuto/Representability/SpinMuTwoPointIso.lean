import CliffAuto.Representability.SpinMuTwoPointNat

/-!
# Representability of μ₂ roots by the unlifted coordinate algebra

This is the point-functor equivalence needed to compare the scalar inclusion
in `thm:short-exact-sequence` (auto-tex L3594–L3614) with the affine scheme
map. Group compatibility of that map remains separate.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoPointIso

open SpinMuTwoCoord SpinMuTwoEval SpinMuTwoRoot SpinMuTwoPointNat

/-- Every μ₂ root gives a unique coordinate point, and every coordinate
point arises this way. -/
theorem rootPoint_bijective (R : CommRingCat.{0}) :
    Function.Bijective (rootPointNat.app R) := by
  constructor
  · intro ζ η h
    change (CommRingCat.ofHom (pointOfRoot ζ).toRingHom :
      CommRingCat.of SpinMuTwoCoord.MuTwoCoord ⟶ R) =
      CommRingCat.ofHom (pointOfRoot η).toRingHom at h
    have hp : pointOfRoot ζ = pointOfRoot η :=
      congrArg (fun (p : CommRingCat.of SpinMuTwoCoord.MuTwoCoord ⟶ R) =>
        p.hom.toIntAlgHom) h
    apply (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := ℤ) (A := R) 2).symm.injective
    change WithConv.toConv (pointOfRoot ζ) = WithConv.toConv (pointOfRoot η)
    exact congrArg WithConv.toConv hp
  · intro p
    let ζ : rootsOfUnity 2 R :=
      TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := ℤ) (A := R) 2
        (WithConv.toConv p.hom.toIntAlgHom)
    refine ⟨ζ, ?_⟩
    apply CommRingCat.hom_ext
    apply RingHom.toIntAlgHom_injective
    change pointOfRoot ζ = p.hom.toIntAlgHom
    simp [pointOfRoot, ζ, WithConv.ofConv_toConv]
    rfl

/-- The root-to-coordinate-point transformation is a natural isomorphism. -/
theorem rootPointNat_isIso : IsIso rootPointNat := by
  apply (NatTrans.isIso_iff_isIso_app rootPointNat).2
  intro R
  exact (isIso_iff_bijective _).2 (rootPoint_bijective R)

#print axioms CliffAuto.Representability.SpinMuTwoPointIso.rootPoint_bijective
#print axioms CliffAuto.Representability.SpinMuTwoPointIso.rootPointNat_isIso

end CliffAuto.Representability.SpinMuTwoPointIso
