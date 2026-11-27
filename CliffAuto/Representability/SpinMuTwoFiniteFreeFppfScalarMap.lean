import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare

/-!
# Finite-free scalar subgroup map on affine fppf group sheaves

For `thm:short-exact-sequence` (auto-tex L3594–L3614), carry the
chosen-basis scalar μ₂ square to the category of group objects in
affine-fppf sheaves. This identifies the finite-free subgroup map
with the matrix-form map under the checked Spin group isomorphism.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap

open TauCeti SpinMuTwoFunctor SpinMuTwoFiniteFreeFamily
open SpinMuTwoFiniteFreeFppfGroup SpinMuTwoFiniteFreeFppfScalarSquare

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- The scalar μ₂ group sheaf arising from its group-valued affine
point presheaf. -/
noncomputable def scalarFppfGroup : Grp (Sheaf J (Type 1)) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.obj
    (CommHopfAlgCat.groupFunctorGrp
      ((ringOfAffineSite ⋙ rootsFunctor) ⋙ GrpCat.uliftFunctor.{1, 0}))

/-- The finite-free scalar subgroup inclusion as a morphism of
affine-fppf group sheaves. -/
noncomputable def finiteFreeScalarFppfGroupMap
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    scalarFppfGroup ⟶ finiteFreeSpinFppfGroup b q M hM := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.map
    (CommHopfAlgCat.groupFunctorGrpMap
      (finiteFreeScalarAffinePresheafMap b q M hM))

/-- The matrix-form scalar subgroup inclusion in the same presentation. -/
noncomputable def matrixScalarFppfGroupMap
    (M : Matrix (Fin m) (Fin m) ℤ) :
    scalarFppfGroup ⟶
      S.mapGrp.obj
        (CommHopfAlgCat.groupFunctorGrp
          ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
            GrpCat.uliftFunctor.{1, 0})) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.map
    (CommHopfAlgCat.groupFunctorGrpMap
      (matrixScalarAffinePresheafMap M))

/-- The scalar inclusion commutes with the chosen-basis Spin
isomorphism after affine-fppf sheafification. -/
theorem finiteFreeScalarFppfGroupMap_comp
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeScalarFppfGroupMap b q M hM ≫
        (finiteFreeSpinFppfGroupIso b q M hM).hom =
      matrixScalarFppfGroupMap M := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  change S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
      (finiteFreeScalarAffinePresheafMap b q M hM)) ≫
    S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
      (finiteFreeSpinAffineGroupPresheafIso b q M hM).hom) =
    S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
      (matrixScalarAffinePresheafMap M))
  rw [← S.mapGrp.map_comp]
  congr 1
  rw [← finiteFreeScalarAffinePresheafMap_comp b q M hM]
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap.scalarFppfGroup
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap.finiteFreeScalarFppfGroupMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap.matrixScalarFppfGroupMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap.finiteFreeScalarFppfGroupMap_comp

end CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap
