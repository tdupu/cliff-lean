import CliffAuto.Representability.SpinMuTwoPointNat
import TauCeti.Algebra.AlgebraicGroup.PointsFunctor

/-!
# The displayed μ₂ Hopf algebra as a group-valued functor

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen scalar
Hopf algebra has so far been compared to the displayed group algebra only
as an underlying algebra. This module records the natural group-valued
point functor of the **displayed** Hopf algebra and its comparison with
the roots-of-unity functor. It does not identify the chosen Hopf structure.
-/

open CategoryTheory WithConv

namespace CliffAuto.Representability.SpinMuTwoExplicitPoints

open SpinMuTwoRoot SpinMuTwoEval SpinMuTwoFunctor

/-- Convolution points of the displayed integral μ₂ Hopf algebra, viewed
as a functor on commutative rings. -/
noncomputable def explicitPointsFunctor : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of (WithConv (MuTwoCoord →ₐ[ℤ] R))
  map {R S} f := GrpCat.ofHom
    (AlgHom.mapValue (H := MuTwoCoord) f.hom.toIntAlgHom)
  map_id R := by
    apply GrpCat.hom_ext
    ext p : 1
    apply WithConv.ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply]
  map_comp f g := by
    apply GrpCat.hom_ext
    ext p : 1
    apply WithConv.ofConv_injective
    ext x
    simp [AlgHom.mapValue_apply]

/-- The universal group-algebra point correspondence is multiplicative
and natural in the value ring. -/
noncomputable def rootsToExplicitPoints :
    rootsFunctor ⟶ explicitPointsFunctor where
  app R := GrpCat.ofHom
    ((TauCeti.RootsOfUnityGroup.pointsMulEquiv
      (R := ℤ) (A := R) 2).symm.toMonoidHom)
  naturality := by
    intro R S f
    apply GrpCat.hom_ext
    ext ζ : 1
    apply WithConv.ofConv_injective
    change pointOfRoot (restrictRootsOfUnity f.hom 2 ζ) =
      f.hom.toIntAlgHom.comp (pointOfRoot ζ)
    exact (SpinMuTwoPointNat.pointOfRoot_natural f.hom ζ).symm

/-- At every ring, the group-valued comparison is the previously
checked coordinate point associated to a root of unity. -/
theorem rootsToExplicitPoints_apply (R : CommRingCat.{0})
    (ζ : rootsOfUnity 2 R) :
    (rootsToExplicitPoints.app R ζ).ofConv = pointOfRoot ζ := by
  rfl

/-- Forgetting the convolution law recovers the same coordinate point
used to define the manuscript's scalar group scheme. -/
theorem rootsToExplicitPoints_underlying (R : CommRingCat.{0})
    (ζ : rootsOfUnity 2 R) :
    (CommRingCat.ofHom
      ((rootsToExplicitPoints.app R ζ).ofConv.toRingHom) :
        CommRingCat.of MuTwoCoord ⟶ R) =
      SpinMuTwoPointNat.rootPointNat.app R ζ := by
  rfl

/-- The natural transformation is an isomorphism of group-valued
functors. -/
theorem rootsToExplicitPoints_isIso : IsIso rootsToExplicitPoints := by
  apply (NatTrans.isIso_iff_isIso_app rootsToExplicitPoints).2
  intro R
  let e := (TauCeti.RootsOfUnityGroup.pointsMulEquiv
    (R := ℤ) (A := R) 2).symm
  apply (ConcreteCategory.isIso_iff_bijective
    (rootsToExplicitPoints.app R)).2
  change Function.Bijective
    (e : rootsOfUnity 2 R → WithConv (MuTwoCoord →ₐ[ℤ] R))
  exact e.bijective

#print axioms CliffAuto.Representability.SpinMuTwoExplicitPoints.explicitPointsFunctor
#print axioms CliffAuto.Representability.SpinMuTwoExplicitPoints.rootsToExplicitPoints
#print axioms CliffAuto.Representability.SpinMuTwoExplicitPoints.rootsToExplicitPoints_apply
#print axioms CliffAuto.Representability.SpinMuTwoExplicitPoints.rootsToExplicitPoints_underlying
#print axioms CliffAuto.Representability.SpinMuTwoExplicitPoints.rootsToExplicitPoints_isIso

end CliffAuto.Representability.SpinMuTwoExplicitPoints
