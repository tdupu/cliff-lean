import CliffAuto.Representability.SpinMuTwoGeneralPointCompare
import CliffAuto.Representability.SpinMuTwoGroupMapPoint
import CliffAuto.Representability.SpecRepresentableByEval

/-!
# Underlying scalar subgroup map for arbitrary integral matrix forms

The represented scalar group map for `CFq M` agrees with the spectrum map of
its universal scalar coordinate homomorphism.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

open CliffAuto.Representability
open SpinMuTwoCoord SpinMuTwoPointNat SpinMuTwoGroupScheme
open SpinMuTwoGeneralFunctor SpinMuTwoGeneralCoord
open SpinMuTwoGeneralPointCompare SpinMuTwoGroupMapPoint
open SpecRepresentableByEval

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- On each scheme point, the general scalar group map is the natural
scalar transformation after the representing isomorphisms. -/
theorem scalarGrpHomQ_point (X : Scheme)
    (ζ : X ⟶ Spec (CommRingCat.of MuTwoCoord)) :
    (specRepresentableBy _ _ (CFq M).spinIso).homEquiv
      (ζ ≫ (scalarGrpHomQ M).hom.hom) =
    ((scalarNatCF (CFq M)).app (Scheme.Γ.obj (op X))).hom
      ((specRepresentableBy _ _ rootPointIso).homEquiv ζ) := by
  letI := muTwoGroupScheme
  letI := spinGroupScheme M
  let α : (yonedaGrp (C := Scheme)).obj SpinMuTwoGroupMap.muTwoGrp ⟶
      (yonedaGrp (C := Scheme)).obj (spinGrpQ M) :=
    (yonedaGrpObjIsoOfRepresentableBy
      (Spec (CommRingCat.of MuTwoCoord))
      (Scheme.Γ ⋙ SpinMuTwoFunctor.rootsFunctor)
      (specRepresentableBy _ _ rootPointIso)).hom ≫
      Functor.whiskerLeft Scheme.Γ (scalarNatCF (CFq M)) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
        (Scheme.Γ ⋙ (CFq M).spinFunctor)
        (specRepresentableBy _ _ (CFq M).spinIso)).inv
  have hmap : ζ ≫ (scalarGrpHomQ M).hom.hom =
      (α.app (op X)).hom ζ := by
    exact yonedaGrp_preimage_point SpinMuTwoGroupMap.muTwoGrp
      (spinGrpQ M) α X ζ
  have h1 := congrArg
    (fun f : X ⟶ Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)) =>
      (specRepresentableBy _ _ (CFq M).spinIso).homEquiv f) hmap
  refine h1.trans ?_
  let eS := yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFq M).spinFunctor)
    (specRepresentableBy _ _ (CFq M).spinIso)
  let eM := yonedaGrpObjIsoOfRepresentableBy
    (Spec (CommRingCat.of MuTwoCoord))
    (Scheme.Γ ⋙ SpinMuTwoFunctor.rootsFunctor)
    (specRepresentableBy _ _ rootPointIso)
  change (eS.hom.app (op X)).hom
      ((eS.inv.app (op X)).hom
        (((scalarNatCF (CFq M)).app (Scheme.Γ.obj (op X))).hom
          ((eM.hom.app (op X)).hom ζ))) =
    ((scalarNatCF (CFq M)).app (Scheme.Γ.obj (op X))).hom
      ((eM.hom.app (op X)).hom ζ)
  exact (eS.app (op X)).inv_hom_id_apply _

/-- The underlying scheme map of the scalar subgroup homomorphism for an
arbitrary integral matrix form is the spectrum of its coordinate map. -/
theorem scalarGrpHomQ_hom_eq :
    (scalarGrpHomQ M).hom.hom =
      Spec.map (scalarCoordHomCF (CFq M)) := by
  apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (coordRing ((CFq M).spinPolys (CFq M).idElem))).inv ≫
      (scalarGrpHomQ M).hom.hom.appTop =
    (Scheme.ΓSpecIso (coordRing ((CFq M).spinPolys (CFq M).idElem))).inv ≫
      (Spec.map (scalarCoordHomCF (CFq M))).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  let X : Scheme := Spec (CommRingCat.of MuTwoCoord)
  let R : CommRingCat := Scheme.Γ.obj (op X)
  let ζ : rootsOfUnity 2 R :=
    (specRepresentableBy _ _ rootPointIso).homEquiv (𝟙 X)
  have hζ : rootPointNat.app R ζ =
      (Scheme.ΓSpecIso (CommRingCat.of MuTwoCoord)).inv := by
    change (rootPointIso.app R).inv
      ((rootPointIso.app R).hom
        ((Scheme.ΓSpecIso (CommRingCat.of MuTwoCoord)).inv)) = _
    exact (rootPointIso.app R).hom_inv_id_apply _
  have hs := scalarGrpHomQ_point M X (𝟙 X)
  have hc := congrArg
    (fun η : (SpinMuTwoFunctor.rootsFunctor ⋙ forget GrpCat) ⟶
        ((CFq M).spinFunctor ⋙ forget GrpCat) => η.app R ζ)
    (scalarCoordHomCF_pointNat (CFq M))
  change ((CFq M).spinIso.hom.app R)
      ((Scheme.ΓSpecIso (coordRing ((CFq M).spinPolys (CFq M).idElem))).inv ≫
        (scalarGrpHomQ M).hom.hom.appTop) =
    ((scalarNatCF (CFq M)).app R).hom ζ at hs
  change ((CFq M).spinIso.hom.app R)
      (scalarCoordHomCF (CFq M) ≫ rootPointNat.app R ζ) =
    ((scalarNatCF (CFq M)).app R).hom ζ at hc
  rw [hζ] at hc
  apply ((CFq M).spinIso.app R).toEquiv.injective
  exact hs.trans hc.symm

/-- Scalar μ₂ is a closed subgroup scheme of Spin for every integral
matrix form on a finite free module. -/
theorem scalarGrpHomQ_isClosedImmersion :
    IsClosedImmersion (scalarGrpHomQ M).hom.hom := by
  rw [scalarGrpHomQ_hom_eq]
  exact scalarSpecMapCF_isClosedImmersion (CFq M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying.scalarGrpHomQ_point
#print axioms CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying.scalarGrpHomQ_hom_eq
#print axioms CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying.scalarGrpHomQ_isClosedImmersion

end CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying
