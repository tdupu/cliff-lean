import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafLaw

/-!
# Relating original Spin Yoneda groups before and after sheafification

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the group-valued Yoneda
presheaf of the original Spin Hopf group object with the
underlying presheaf of its affine-fppf Yoneda group sheaf.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpBridge

open TauCeti SpinMuTwoGeneralHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}
private noncomputable abbrev U := sheafToPresheaf J (Type 1)

private noncomputable instance : PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original Hopf group's lifted Yoneda presheaf group
is the presheaf underlying its affine-fppf Yoneda group. -/
theorem originalSpinGroupPresheaf_eq :
    TauCeti.CommHopfAlgCat.groupFunctorGrp
        (yonedaGrpObj (G M) ⋙ GrpCat.uliftFunctor.{1, 0}) =
      U.mapGrp.obj (F.mapGrp.obj (Grp.mk (G M))) := by
  unfold TauCeti.CommHopfAlgCat.groupFunctorGrp
  dsimp [Functor.mapGrp]
  congr 1
  apply GrpObj.ext
  apply MonObj.ext
  unfold MonObj.mul
  unfold GrpObj.toMonObj Functor.grpObjObj Functor.monObjObj
  ext A p
  rcases p with ⟨x, y⟩
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  simp only [sheafToPresheaf_μ, Category.id_comp]
  dsimp [U]
  let z :=
    (ConcreteCategory.hom ((Functor.LaxMonoidal.μ F (G M) (G M)).hom.app A))
      ({ down := x }, { down := y })
  have hfst : z.down ≫ CartesianMonoidalCategory.fst (G M) (G M) = x := by
    have h := Functor.Monoidal.μ_fst F (G M) (G M)
    have h' := congrArg
      (fun (f : MonoidalCategoryStruct.tensorObj (F.obj (G M)) (F.obj (G M)) ⟶
          F.obj (G M)) =>
        (ConcreteCategory.hom (f.hom.app A)) ({ down := x }, { down := y })) h
    have h'' := congrArg ULift.down h'
    change z.down ≫ CartesianMonoidalCategory.fst (G M) (G M) = x at h''
    exact h''
  have hsnd : z.down ≫ CartesianMonoidalCategory.snd (G M) (G M) = y := by
    have h := Functor.Monoidal.μ_snd F (G M) (G M)
    have h' := congrArg
      (fun (f : MonoidalCategoryStruct.tensorObj (F.obj (G M)) (F.obj (G M)) ⟶
          F.obj (G M)) =>
        (ConcreteCategory.hom (f.hom.app A)) ({ down := x }, { down := y })) h
    have h'' := congrArg ULift.down h'
    change z.down ≫ CartesianMonoidalCategory.snd (G M) (G M) = y at h''
    exact h''
  have hz : z.down = CartesianMonoidalCategory.lift x y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [hfst]
    · simp [hsnd]
  apply ULift.down_injective
  change (CartesianMonoidalCategory.lift x y ≫ μ) = z.down ≫ μ
  rw [hz]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpBridge.originalSpinGroupPresheaf_eq

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpBridge
