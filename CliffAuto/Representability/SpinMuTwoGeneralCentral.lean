import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

/-!
# Central scalar μ₂ subgroup for arbitrary integral matrix forms

The represented scalar subgroup map commutes with every Spin point over
every test scheme for `CFq M`.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralCentral

open CliffAuto.Representability
open SpinMuTwoGroupScheme SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralGroupMapUnderlying

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Every scalar μ₂ point commutes with every Spin point over each test
scheme, for an arbitrary integral matrix form on a finite free module. -/
theorem scalarGrpHomQ_central (X : Scheme)
    (ζ : X ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (x : X ⟶ (spinGrpQ M).X) :
    (letI := GrpObj.ofRepresentableBy
       (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
       (Scheme.Γ ⋙ (CFq M).spinFunctor)
       (specRepresentableBy _ _ (CFq M).spinIso)
     (ζ ≫ (scalarGrpHomQ M).hom.hom) * x =
       x * (ζ ≫ (scalarGrpHomQ M).hom.hom)) := by
  letI := muTwoGroupScheme
  letI := GrpObj.ofRepresentableBy
    (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFq M).spinFunctor)
    (specRepresentableBy _ _ (CFq M).spinIso)
  let eS := yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFq M).spinFunctor)
    (specRepresentableBy _ _ (CFq M).spinIso)
  let eM := yonedaGrpObjIsoOfRepresentableBy
    (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (Scheme.Γ ⋙ SpinMuTwoFunctor.rootsFunctor)
    (specRepresentableBy _ _ rootPointIso)
  let R := Scheme.Γ.obj (op X)
  have hf := scalarGrpHomQ_point M X ζ
  have hinj : Function.Injective (eS.hom.app (op X)).hom := by
    intro a b h
    have h' := congrArg (eS.inv.app (op X)).hom h
    calc
      a = (eS.inv.app (op X)).hom ((eS.hom.app (op X)).hom a) :=
        ((eS.app (op X)).hom_inv_id_apply a).symm
      _ = (eS.inv.app (op X)).hom ((eS.hom.app (op X)).hom b) := h'
      _ = b := (eS.app (op X)).hom_inv_id_apply b
  apply hinj
  change (eS.hom.app (op X)).hom
      ((ζ ≫ (scalarGrpHomQ M).hom.hom) * x) =
    (eS.hom.app (op X)).hom
      (x * (ζ ≫ (scalarGrpHomQ M).hom.hom))
  change (eS.hom.app (op X)).hom
      (ζ ≫ (scalarGrpHomQ M).hom.hom) =
    ((scalarNatCF (CFq M)).app R).hom ((eM.hom.app (op X)).hom ζ) at hf
  calc
    (eS.hom.app (op X)).hom ((ζ ≫ (scalarGrpHomQ M).hom.hom) * x) =
        (eS.hom.app (op X)).hom (ζ ≫ (scalarGrpHomQ M).hom.hom) *
          (eS.hom.app (op X)).hom x := by
            exact (eS.hom.app (op X)).hom.map_mul _ _
    _ = (eS.hom.app (op X)).hom x *
        (eS.hom.app (op X)).hom (ζ ≫ (scalarGrpHomQ M).hom.hom) := by
          rw [hf]
          exact (CFq M).muTwo_central ((eM.hom.app (op X)).hom ζ)
            ((eS.hom.app (op X)).hom x)
    _ = (eS.hom.app (op X)).hom (x * (ζ ≫ (scalarGrpHomQ M).hom.hom)) := by
      exact ((eS.hom.app (op X)).hom.map_mul _ _).symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCentral.scalarGrpHomQ_central

end CliffAuto.Representability.SpinMuTwoGeneralCentral
