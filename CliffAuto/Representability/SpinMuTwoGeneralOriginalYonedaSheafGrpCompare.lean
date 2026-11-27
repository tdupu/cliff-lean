import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpBridge

/-!
# Original Spin Hopf group after affine-fppf sheafification

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the checked presheaf group-law
comparison identifies the sheafified original Hopf Yoneda
group with the affine-fppf Yoneda image of its original
affine group object.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpCompare

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaSheafGrpBridge

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}
private noncomputable abbrev U := sheafToPresheaf J (Type 1)
private noncomputable abbrev S := presheafToSheaf J (Type 1)

private noncomputable instance : PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Sheafifying the original Spin Hopf group's Yoneda
presheaf and mapping the original affine group into fppf
sheaves give isomorphic group objects. -/
noncomputable def originalSpinGroupSheafIso :
    S.mapGrp.obj
        (TauCeti.CommHopfAlgCat.groupFunctorGrp
          (yonedaGrpObj (G M) ⋙ GrpCat.uliftFunctor.{1, 0})) ≅
      F.mapGrp.obj (Grp.mk (G M)) := by
  rw [originalSpinGroupPresheaf_eq M]
  change ((U.mapGrp ⋙ S.mapGrp).obj (F.mapGrp.obj (Grp.mk (G M)))) ≅
    F.mapGrp.obj (Grp.mk (G M))
  exact asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
    (F.mapGrp.obj (Grp.mk (G M))))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpCompare.originalSpinGroupSheafIso

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpCompare
