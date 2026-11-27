import CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLaw

/-!
# Equality of original and transported Spin sheaf group laws

The checked group isomorphism has identity carrier map. Its monoid
morphism law should identify the two group structures on that carrier.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLawEq

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalAffineGroupLaw
open SpinMuTwoGeneralCandidateYonedaGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}

private noncomputable instance : CategoryTheory.Limits.PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original Spin Hopf group law and the law transported through
convolution points agree on the affine-fppf Yoneda carrier. -/
theorem originalSpinSheafGrpObj_eq :
    (F.mapGrp.obj (Grp.mk (G M))).grp =
      (spinYonedaGroupSheaf M).grp := by
  let e := explicitOriginalToTransportedYonedaGroupIso M
  apply GrpObj.ext
  apply MonObj.ext
  letI : MonObj (F.mapGrp.obj (Grp.mk (G M))).X :=
    (F.mapGrp.obj (Grp.mk (G M))).grp.toMonObj
  letI : MonObj (spinYonedaGroupSheaf M).X :=
    (spinYonedaGroupSheaf M).grp.toMonObj
  have hmul := IsMonHom.mul_hom (e.hom.hom.hom)
  rw [explicitOriginalToTransportedYonedaGroupIso_hom_carrier M] at hmul
  simpa only [Category.comp_id, Category.id_comp,
    MonoidalCategory.id_tensorHom_id] using hmul

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLawEq.originalSpinSheafGrpObj_eq

end CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLawEq
