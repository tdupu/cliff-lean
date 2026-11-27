import CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrier

/-!
# Comparing the two original Spin sheaf carrier transports

The group-valued presheaf identification and the underlying Yoneda
presheaf identification should induce the same carrier equality.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrierCompare

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoOriginalYonedaSheafGrpBridge
open SpinMuTwoOriginalYonedaSheafCompare
open SpinMuTwoOriginalAffineGroupCarrier

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

local notation "J" =>
  CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrier.J
private noncomputable abbrev S := presheafToSheaf J (Type 1)
private noncomputable abbrev F := J.uliftYoneda.{1}
private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)

private noncomputable instance : CategoryTheory.Limits.PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- The equality induced on carriers by the group presheaf comparison
is the equality used in the original Spin sheaf carrier iso. -/
theorem originalSpinCarrierEqProofs :
    congrArg Grp.X (congrArg S.mapGrp.obj
      (originalSpinGroupPresheaf_eq M)) =
        congrArg S.obj (originalSpinPresheafCarrier_eq M) :=
  Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The two equality transports induce the same map on Spin sheaf carriers. -/
theorem originalSpinCarrierEqToIso_hom :
    (eqToIso (congrArg S.mapGrp.obj
      (originalSpinGroupPresheaf_eq M))).hom.hom.hom =
        (eqToIso (congrArg S.obj
          (originalSpinPresheafCarrier_eq M))).hom := by
  rw [groupEqToIso_carrier, originalSpinCarrierEqProofs]

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly transported group comparison has the canonical Spin
affine-fppf Yoneda carrier map. -/
theorem explicitOriginalGroupSheafIso_hom_eq_carrier :
    (explicitOriginalGroupSheafIso M).hom.hom.hom =
      (originalSpinSheafCarrierIso M).hom := by
  have hcounit :
      (asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
        (F.mapGrp.obj (Grp.mk (G M))))).hom.hom.hom =
        (sheafificationIso (F.obj (G M))).inv := by
    exact sheafificationGrpCounit_iso_carrier
      (F.mapGrp.obj (Grp.mk (G M)))
  calc
    (explicitOriginalGroupSheafIso M).hom.hom.hom =
        (eqToIso (congrArg S.mapGrp.obj
          (originalSpinGroupPresheaf_eq M))).hom.hom.hom ≫
          (asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
            (F.mapGrp.obj (Grp.mk (G M))))).hom.hom.hom := by
      rfl
    _ = (eqToIso (congrArg S.obj
          (originalSpinPresheafCarrier_eq M))).hom ≫
          (sheafificationIso (F.obj (G M))).inv := by
      rw [originalSpinCarrierEqToIso_hom, hcounit]
    _ = (originalSpinSheafCarrierIso M).hom := by
      rfl

#print axioms CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrierCompare.originalSpinCarrierEqProofs
#print axioms CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrierCompare.originalSpinCarrierEqToIso_hom
#print axioms CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrierCompare.explicitOriginalGroupSheafIso_hom_eq_carrier

end CliffAuto.Representability.SpinMuTwoOriginalAffineGroupCarrierCompare
