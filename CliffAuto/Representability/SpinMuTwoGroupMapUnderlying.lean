import CliffAuto.Representability.SpecRepresentableByEval
import CliffAuto.Representability.SpinMuTwoGroupMapPoint
import CliffAuto.Representability.SpinMuTwoPointCompare

/-!
# Underlying map of the scalar μ₂ group-scheme morphism

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the group-object
morphism constructed by Yoneda is the spectrum of the explicit scalar
coordinate homomorphism. This transfers the checked closed immersion to
the group-scheme map. The quotient and Picard clauses remain open.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGroupMapUnderlying

open SpinMuTwoCoord SpinMuTwoGroupMap
open SpinMuTwoGroupScheme SpinMuTwoPointNat SpinMuTwoPointCompare
open SpinMuTwoGroupMapPoint SpecRepresentableByEval
open SpinMuTwoFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The underlying scheme map of the represented scalar inclusion is the
explicit scalar coordinate map. -/
theorem scalarGrpHom_hom_eq :
    (scalarGrpHom M).hom.hom = Spec.map (scalarCoordHom M) := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (coordRing ((CFQ M).spinPolys (CFQ M).idElem))).inv ≫
      (scalarGrpHom M).hom.hom.appTop =
    (Scheme.ΓSpecIso (coordRing ((CFQ M).spinPolys (CFQ M).idElem))).inv ≫
      (Spec.map (scalarCoordHom M)).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  let X : Scheme := Spec (CommRingCat.of MuTwoCoord)
  let R : CommRingCat := Scheme.Γ.obj (op X)
  let ζ : rootsOfUnity 2 R :=
    (specRepresentableBy _ _ rootPointIso).homEquiv (𝟙 X)
  have hζ : rootPointNat.app R ζ = (Scheme.ΓSpecIso (CommRingCat.of MuTwoCoord)).inv := by
    change (rootPointIso.app R).inv ((rootPointIso.app R).hom
      ((Scheme.ΓSpecIso (CommRingCat.of MuTwoCoord)).inv)) = _
    exact (rootPointIso.app R).hom_inv_id_apply _
  have hs := scalarGrpHom_point M X (𝟙 X)
  have hc := congrArg
    (fun η : (SpinMuTwoFunctor.rootsFunctor ⋙ forget GrpCat) ⟶
        ((CFQ M).spinFunctor ⋙ forget GrpCat) => η.app R ζ)
    (scalarCoordHom_pointNat M)
  change ((CFQ M).spinIso.hom.app R)
      ((Scheme.ΓSpecIso (coordRing ((CFQ M).spinPolys (CFQ M).idElem))).inv ≫
        (scalarGrpHom M).hom.hom.appTop) =
    ((scalarNat M).app R).hom ζ at hs
  change ((CFQ M).spinIso.hom.app R)
      (scalarCoordHom M ≫ rootPointNat.app R ζ) =
    ((scalarNat M).app R).hom ζ at hc
  rw [hζ] at hc
  apply ((CFQ M).spinIso.app R).toEquiv.injective
  exact hs.trans hc.symm

/-- The scalar μ₂ subgroup scheme is closed in the represented Spin scheme. -/
theorem scalarGrpHom_isClosedImmersion :
    IsClosedImmersion (scalarGrpHom M).hom.hom := by
  rw [scalarGrpHom_hom_eq]
  exact SpinMuTwoSurj.scalarScheme_isClosedImmersion M

#print axioms CliffAuto.Representability.SpinMuTwoGroupMapUnderlying.scalarGrpHom_hom_eq
#print axioms CliffAuto.Representability.SpinMuTwoGroupMapUnderlying.scalarGrpHom_isClosedImmersion

end CliffAuto.Representability.SpinMuTwoGroupMapUnderlying
