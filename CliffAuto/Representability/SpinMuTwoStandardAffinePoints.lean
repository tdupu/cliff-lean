import CliffAuto.Representability.SpinMuTwoExplicitGroupCompare
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints

/-!
# Roots of unity as points of the standard Hopf spectrum

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this compares the
previously constructed root-of-unity coordinate point with Mathlib's
standard Hopf-spectrum group law on affine test schemes. It does not yet
identify the group structure built by `specGrpObj` on arbitrary schemes.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoStandardAffinePoints

open SpinMuTwoRoot SpinMuTwoEval SpinMuTwoExplicitPoints

/-- The root-of-unity point correspondence, with the standard group law
on the relative spectrum of the displayed integral Hopf algebra. -/
noncomputable def standardAffinePointEquiv (A : CommRingCat.{0}) :
    rootsOfUnity 2 A ≃*
      ((Spec A).asOver (Spec (CommRingCat.of ℤ)) ⟶
        (Spec (CommRingCat.of MuTwoCoord)).asOver (Spec (CommRingCat.of ℤ))) :=
  (TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := ℤ) (A := A) 2).symm.trans
    (AlgebraicGeometry.Spec.mapMulEquiv (R := ℤ) (S := MuTwoCoord) (T := A))

/-- The affine standard Hopf-spectrum point has exactly the underlying
scheme map previously used to represent a root of unity. -/
theorem standardAffinePointEquiv_left (A : CommRingCat.{0})
    (ζ : rootsOfUnity 2 A) :
    (standardAffinePointEquiv A ζ).left =
      Spec.map (CommRingCat.ofHom (pointOfRoot ζ).toRingHom) := by
  change (AlgebraicGeometry.Spec.mapMulEquiv
    (rootsToExplicitPoints.app A ζ)).left = _
  simpa only [rootsToExplicitPoints_apply, AlgHom.toRingHom_eq_coe] using
    (TauCeti.CommHopfAlgCat.mapMulEquiv_left
      (rootsToExplicitPoints.app A ζ))

/-- The standard affine scheme point varies naturally with the value ring. -/
theorem standardAffinePointEquiv_natural {A B : CommRingCat.{0}}
    (f : A ⟶ B) (ζ : rootsOfUnity 2 A) :
    standardAffinePointEquiv B (restrictRootsOfUnity f.hom 2 ζ) =
      (Spec.map (CommRingCat.ofHom f.hom.toIntAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of ℤ)) ≫
        standardAffinePointEquiv A ζ := by
  apply Over.OverMorphism.ext
  rw [standardAffinePointEquiv_left, Over.comp_left,
    standardAffinePointEquiv_left]
  change Spec.map (CommRingCat.ofHom
      (pointOfRoot (restrictRootsOfUnity f.hom 2 ζ)).toRingHom) =
    Spec.map f ≫ Spec.map (CommRingCat.ofHom (pointOfRoot ζ).toRingHom)
  rw [← Spec.map_comp]
  apply congrArg
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (SpinMuTwoPointNat.pointOfRoot_natural f.hom ζ).symm

#print axioms CliffAuto.Representability.SpinMuTwoStandardAffinePoints.standardAffinePointEquiv
#print axioms CliffAuto.Representability.SpinMuTwoStandardAffinePoints.standardAffinePointEquiv_left
#print axioms CliffAuto.Representability.SpinMuTwoStandardAffinePoints.standardAffinePointEquiv_natural

end CliffAuto.Representability.SpinMuTwoStandardAffinePoints
