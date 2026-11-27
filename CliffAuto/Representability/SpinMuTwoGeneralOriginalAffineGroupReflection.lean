import CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupLawEq
import CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineProjection

/-!
# Reflecting the original Spin group law from affine-fppf Yoneda

For every integral matrix form `CFq M` in `thm:short-exact-sequence`,
fully faithful affine Yoneda should recover the original affine
group object from its checked sheaf group law.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open scoped CategoryTheory.MonObj

private theorem reflected_mapped_group_eq
    {C D : Type*} [Category C] [CartesianMonoidalCategory C]
    [Category D] [CartesianMonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]
    (hF : F.FullyFaithful) (X : C) (g : GrpObj X) :
    (letI : GrpObj X := g
     letI : GrpObj (F.obj X) := F.grpObjObj
     hF.grpObj X) = g := by
  letI : GrpObj X := g
  letI : GrpObj (F.obj X) := F.grpObjObj
  apply GrpObj.ext
  apply MonObj.ext
  change hF.preimage
      (Functor.OplaxMonoidal.δ F X X ≫
        (Functor.LaxMonoidal.μ F X X ≫ F.map g.mul)) = g.mul
  rw [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp,
    hF.preimage_map]

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupReflection

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalAffineGroupLawEq
open SpinMuTwoGeneralCandidateAffineProjection
open SpinMuTwoGeneralCandidateAffineGroup
open SpinMuTwoGeneralCandidateYonedaProjection
open SpinMuTwoGeneralCandidateYonedaGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}

set_option backward.isDefEq.respectTransparency false in
/-- Reflecting the transported Spin Yoneda group law recovers the original
generic Spin Hopf affine group object. -/
theorem spinAffineGrpObj_eq_original :
    spinAffineGrpObj M = (inferInstance : GrpObj (G M)) := by
  let g : GrpObj (G M) := inferInstance
  let hF : F.FullyFaithful := J.fullyFaithfulUliftYoneda.{1}
  letI : PreservesFiniteProducts F := ⟨fun _ => inferInstance⟩
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  have hreflect :
      (letI : GrpObj (F.obj (G M)) :=
          (F.mapGrp.obj (Grp.mk (G M))).grp
       hF.grpObj (G M)) = g :=
    reflected_mapped_group_eq hF (G M) g
  change (letI : GrpObj (F.obj (G M)) := (spinYonedaGroupSheaf M).grp
    hF.grpObj (G M)) = g
  have htransport := congrArg
    (fun t : GrpObj (F.obj (G M)) =>
      letI : GrpObj (F.obj (G M)) := t
      hF.grpObj (G M)) (originalSpinSheafGrpObj_eq M)
  exact htransport.symm.trans hreflect

set_option backward.isDefEq.respectTransparency false in
/-- The scalar coinvariant coordinate inclusion preserves the original
generic Spin affine group-object operations. -/
theorem affineProjection_isMonHom_original :
    (letI : MonObj (G M) := (inferInstance : GrpObj (G M)).toMonObj
     letI : MonObj (candidateAffineObject M) :=
       (candidateAffineGrpObj M).toMonObj
     IsMonHom (affineProjection M)) := by
  have h := affineProjection_isMonHom M
  rw [spinAffineGrpObj_eq_original M] at h
  exact h

#print axioms reflected_mapped_group_eq
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupReflection.spinAffineGrpObj_eq_original
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupReflection.affineProjection_isMonHom_original

end CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupReflection
