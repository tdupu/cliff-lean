import CliffAuto.Representability.SpinMuTwoGroupMapUnderlying

/-!
# Centrality of the scalar μ₂ group-scheme map

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the scalar
subgroup commutes with every Spin point over every test scheme.
This proves the centrality clause for the matrix form `Q`; quotient
representability and exactness remain separate.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGroupMapCentral

open SpinMuTwoGroupMap SpinMuTwoFunctor SpinMuTwoGroupScheme
open SpinMuTwoGroupMapPoint

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Every scheme-valued scalar μ₂ point commutes with every scheme-valued
Spin point under the represented group-scheme inclusion. -/
theorem scalarGrpHom_central (X : Scheme)
    (ζ : X ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (x : X ⟶ (spinGrp M).X) :
    (letI := GrpObj.ofRepresentableBy
       (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
       (Scheme.Γ ⋙ (CFQ M).spinFunctor)
       (specRepresentableBy _ _ (CFQ M).spinIso)
     (ζ ≫ (scalarGrpHom M).hom.hom) * x =
       x * (ζ ≫ (scalarGrpHom M).hom.hom)) := by
  letI := muTwoGroupScheme
  letI := GrpObj.ofRepresentableBy
    (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFQ M).spinFunctor)
    (specRepresentableBy _ _ (CFQ M).spinIso)
  let eS := yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFQ M).spinFunctor)
    (specRepresentableBy _ _ (CFQ M).spinIso)
  let eM := yonedaGrpObjIsoOfRepresentableBy
    (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (Scheme.Γ ⋙ rootsFunctor)
    (specRepresentableBy _ _ rootPointIso)
  let R := Scheme.Γ.obj (op X)
  have hf := scalarGrpHom_point M X ζ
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
      ((ζ ≫ (scalarGrpHom M).hom.hom) * x) =
    (eS.hom.app (op X)).hom
      (x * (ζ ≫ (scalarGrpHom M).hom.hom))
  change (eS.hom.app (op X)).hom
      (ζ ≫ (scalarGrpHom M).hom.hom) =
    ((scalarNat M).app R).hom ((eM.hom.app (op X)).hom ζ) at hf
  calc
    (eS.hom.app (op X)).hom ((ζ ≫ (scalarGrpHom M).hom.hom) * x) =
        (eS.hom.app (op X)).hom (ζ ≫ (scalarGrpHom M).hom.hom) *
          (eS.hom.app (op X)).hom x := by
            exact (eS.hom.app (op X)).hom.map_mul _ _
    _ = (eS.hom.app (op X)).hom x *
        (eS.hom.app (op X)).hom (ζ ≫ (scalarGrpHom M).hom.hom) := by
          rw [hf]
          exact (CFQ M).muTwo_central ((eM.hom.app (op X)).hom ζ)
            ((eS.hom.app (op X)).hom x)
    _ = (eS.hom.app (op X)).hom (x * (ζ ≫ (scalarGrpHom M).hom.hom)) := by
      exact ((eS.hom.app (op X)).hom.map_mul _ _).symm

#print axioms CliffAuto.Representability.SpinMuTwoGroupMapCentral.scalarGrpHom_central

end CliffAuto.Representability.SpinMuTwoGroupMapCentral
