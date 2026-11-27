import CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupBridge

/-!
# Carrier of the original Spin affine group comparison

This isolates the carrier map of the group-object sheafification counit
for every integral matrix form `CFq M` in `thm:short-exact-sequence`.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaSheafGrpCompare
open SpinMuTwoGeneralOriginalYonedaSheafCompare
open SpinMuTwoGeneralOriginalYonedaSheafGrpBridge

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}
private noncomputable abbrev U := sheafToPresheaf J (Type 1)
private noncomputable abbrev S := presheafToSheaf J (Type 1)
private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)

private noncomputable instance : CategoryTheory.Limits.PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- The group-object counit has the ordinary sheaf counit as its carrier map. -/
theorem sheafificationGrpCounit_carrier
    (X : Grp (Sheaf J (Type 1))) :
    ((((sheafificationAdjunction J (Type 1)).mapGrp).counit.app X).hom.hom.hom) =
      ((sheafificationAdjunction J (Type 1)).counit.app X.X).hom := by
  rfl

/-- The same counit carrier comparison as a map of sheaves. -/
theorem sheafificationGrpCounit_carrier_sheaf
    (X : Grp (Sheaf J (Type 1))) :
    (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app X).hom.hom =
      (sheafificationAdjunction J (Type 1)).counit.app X.X := by
  rfl

/-- The sheafification counit is the inverse of the canonical sheafification iso. -/
theorem sheafificationCounit_eq_iso_inv
    (P : Sheaf J (Type 1)) :
    ((sheafificationAdjunction J (Type 1)).counit.app P).hom =
      (sheafificationIso P).inv.hom := by
  simp only [sheafificationAdjunction_counit_app_val]
  change sheafifyLift J (𝟙 P.obj) P.property =
    (isoSheafify J P.property).inv
  simp

/-- The sheafification counit and canonical inverse agree as sheaf maps. -/
theorem sheafificationCounit_eq_iso_inv_sheaf
    (P : Sheaf J (Type 1)) :
    (sheafificationAdjunction J (Type 1)).counit.app P =
      (sheafificationIso P).inv := by
  apply Sheaf.hom_ext
  exact sheafificationCounit_eq_iso_inv P

/-- Equality transport of group objects has the corresponding carrier transport. -/
theorem groupEqToIso_carrier
    {X Y : Grp (Sheaf J (Type 1))} (h : X = Y) :
    (eqToIso h).hom.hom.hom = (eqToIso (congrArg Grp.X h)).hom := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An explicit version of the original Spin group sheafification comparison,
with the equality transport separated from the counit. -/
noncomputable def explicitOriginalGroupSheafIso :
    S.mapGrp.obj
        (TauCeti.CommHopfAlgCat.groupFunctorGrp
          (yonedaGrpObj (G M) ⋙ GrpCat.uliftFunctor.{1, 0})) ≅
      F.mapGrp.obj (Grp.mk (G M)) :=
  eqToIso (congrArg S.mapGrp.obj (originalSpinGroupPresheaf_eq M)) ≪≫
    asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
      (F.mapGrp.obj (Grp.mk (G M))))

set_option backward.isDefEq.respectTransparency false in
/-- The group-object sheafification counit has the canonical
inverse-sheafification carrier map. -/
theorem sheafificationGrpCounit_iso_carrier
    (X : Grp (Sheaf J (Type 1))) :
    (asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
      X)).hom.hom.hom = (sheafificationIso X.X).inv := by
  change (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
      X).hom.hom = (sheafificationIso X.X).inv
  exact (sheafificationGrpCounit_carrier_sheaf X).trans
    (sheafificationCounit_eq_iso_inv_sheaf X.X)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.sheafificationGrpCounit_carrier
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.sheafificationGrpCounit_carrier_sheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.sheafificationCounit_eq_iso_inv
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.sheafificationCounit_eq_iso_inv_sheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.groupEqToIso_carrier
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.explicitOriginalGroupSheafIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier.sheafificationGrpCounit_iso_carrier

end CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrier
