import CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupCarrierCompare

/-!
# Original Spin affine group law on the represented fppf sheaf

For every integral matrix form `CFq M` in `thm:short-exact-sequence`, compose
the canonical carrier comparison with the original Hopf/convolution
and transported Yoneda group comparisons.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalAffineGroupCarrier
open SpinMuTwoGeneralOriginalAffineGroupCarrierCompare
open SpinMuTwoGeneralOriginalYonedaSheafGroup
open SpinMuTwoGeneralOriginalYonedaSheafLaw
open SpinMuTwoGeneralOriginalYonedaSheafCompare
open SpinMuTwoGeneralCandidateYonedaGroup
open SpinMuTwoGeneralCandidateYonedaSheaf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}

private noncomputable instance : CategoryTheory.Limits.PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

/-- The original affine Spin group object and the group law transported
from Hopf convolution points have isomorphic affine-fppf Yoneda groups. -/
noncomputable def explicitOriginalToTransportedYonedaGroupIso :
    F.mapGrp.obj (Grp.mk (G M)) ≅ spinYonedaGroupSheaf M :=
  (explicitOriginalGroupSheafIso M).symm ≪≫
    (originalSpinFppfGroupIso M) ≪≫ (spinYonedaGroupIso M)

set_option backward.isDefEq.respectTransparency false in
/-- The transported Spin group isomorphism has the stated affine Yoneda
carrier map. -/
theorem spinYonedaGroupIso_hom_carrier :
    (spinYonedaGroupIso M).hom.hom.hom =
      (spinFppfYonedaIso M).hom := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original Hopf/convolution-point comparison followed by the
transported affine Yoneda comparison has the canonical carrier map. -/
theorem originalToTransportedSecondLeg_carrier :
    ((originalSpinFppfGroupIso M) ≪≫ (spinYonedaGroupIso M)).hom.hom.hom =
      (originalSpinSheafCarrierIso M).hom := by
  simpa only [Iso.trans_hom, Grp.comp_hom_hom,
    spinYonedaGroupIso_hom_carrier] using
      originalSpinFppfGroupIso_comp_yoneda M

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between the original affine Spin group image and the
transported affine Yoneda group is the identity on the represented sheaf. -/
theorem explicitOriginalToTransportedYonedaGroupIso_hom_carrier :
    (explicitOriginalToTransportedYonedaGroupIso M).hom.hom.hom =
      𝟙 ((F.mapGrp.obj (Grp.mk (G M))).X) := by
  let e := explicitOriginalGroupSheafIso M
  let f := (originalSpinFppfGroupIso M) ≪≫ (spinYonedaGroupIso M)
  have he : e.hom.hom.hom = (originalSpinSheafCarrierIso M).hom :=
    explicitOriginalGroupSheafIso_hom_eq_carrier M
  have hf : f.hom.hom.hom = (originalSpinSheafCarrierIso M).hom :=
    originalToTransportedSecondLeg_carrier M
  have hcomp : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := by
    have h := congrArg (fun k => k.hom.hom) e.inv_hom_id
    simpa only [Grp.comp_hom_hom, Grp.id_hom_hom] using h
  calc
    (explicitOriginalToTransportedYonedaGroupIso M).hom.hom.hom =
        e.inv.hom.hom ≫ f.hom.hom.hom := by rfl
    _ = e.inv.hom.hom ≫ e.hom.hom.hom :=
      congrArg (fun k => e.inv.hom.hom ≫ k) (hf.trans he.symm)
    _ = 𝟙 ((F.mapGrp.obj (Grp.mk (G M))).X) := hcomp

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw.explicitOriginalToTransportedYonedaGroupIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw.spinYonedaGroupIso_hom_carrier
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw.originalToTransportedSecondLeg_carrier
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw.explicitOriginalToTransportedYonedaGroupIso_hom_carrier

end CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw
