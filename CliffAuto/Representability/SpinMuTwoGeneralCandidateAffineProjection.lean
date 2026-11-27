import CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaProjection
import CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineGroup

/-!
# Affine group-object map of the scalar quotient projection

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), reflect the checked group-valued
affine fppf projection through the fully faithful affine
Yoneda embedding. This checks the coinvariant coordinate
inclusion against the *transported* affine group structures;
comparison with the original generic Spin Hopf structure
is a separate obligation.
-/

open CategoryTheory Opposite CategoryTheory.Limits

private theorem mapped_reflected_monObj
    {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalCategory D] {F : C ⥤ D}
    [F.Monoidal] (hF : F.FullyFaithful) (X : C)
    (h : MonObj (F.obj X)) :
    (letI : MonObj (F.obj X) := h
     letI : MonObj X := hF.monObj X
     F.monObjObj X) = h := by
  letI : MonObj (F.obj X) := h
  letI : MonObj X := hF.monObj X
  apply MonObj.ext
  change CategoryTheory.Functor.LaxMonoidal.μ F X X ≫
      F.map (hF.preimage (CategoryTheory.Functor.OplaxMonoidal.δ F X X ≫ h.mul)) = h.mul
  rw [hF.map_preimage]
  simp

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineProjection

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralCandidateAffineGroup SpinMuTwoGeneralCandidateGroupProjection
open SpinMuTwoGeneralCandidateYonedaGroup SpinMuTwoGeneralCandidateYonedaProjection

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev SpinAffine :=
  op (CommAlgCat.of ℤ (H M))

/-- The generic Spin coordinate object with the group structure
reflected from its checked affine fppf Yoneda sheaf model. -/
noncomputable def spinAffineGrpObj : GrpObj (SpinAffine M) := by
  let F := J.uliftYoneda.{1}
  letI : GrpObj (F.obj (SpinAffine M)) := by
    change GrpObj (spinYonedaGroupSheaf M).X
    exact (spinYonedaGroupSheaf M).grp
  letI : PreservesFiniteProducts F := ⟨fun _ => inferInstance⟩
  let hF : F.FullyFaithful := J.fullyFaithfulUliftYoneda.{1}
  exact @Functor.FullyFaithful.grpObj _ _ _ _ _ _ F
    (Functor.Monoidal.ofChosenFiniteProducts F) hF
    (SpinAffine M) inferInstance


set_option backward.isDefEq.respectTransparency false in
/-- The scalar coinvariant coordinate inclusion preserves
the reflected affine group-object operations. -/
theorem affineProjection_isMonHom :
    (letI : MonObj (SpinAffine M) := (spinAffineGrpObj M).toMonObj
     letI : MonObj (candidateAffineObject M) := (candidateAffineGrpObj M).toMonObj
     IsMonHom (affineProjection M)) := by
  let F := J.uliftYoneda.{1}
  letI : PreservesFiniteProducts F := ⟨fun _ => inferInstance⟩
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let hF : F.FullyFaithful := J.fullyFaithfulUliftYoneda.{1}
  letI : GrpObj (SpinAffine M) := spinAffineGrpObj M
  letI : MonObj (SpinAffine M) := (spinAffineGrpObj M).toMonObj
  letI : GrpObj (candidateAffineObject M) := candidateAffineGrpObj M
  letI : MonObj (candidateAffineObject M) := (candidateAffineGrpObj M).toMonObj
  letI : GrpObj (F.obj (SpinAffine M)) := by
    change GrpObj (spinYonedaGroupSheaf M).X
    exact (spinYonedaGroupSheaf M).grp
  letI : MonObj (F.obj (SpinAffine M)) := (spinYonedaGroupSheaf M).grp.toMonObj
  letI : GrpObj (F.obj (candidateAffineObject M)) := by
    change GrpObj (candidateGroupSheaf M).X
    exact (candidateGroupSheaf M).grp
  letI : MonObj (F.obj (candidateAffineObject M)) :=
    (candidateGroupSheaf M).grp.toMonObj
  letI : MonObj (spinYonedaGroupSheaf M).X :=
    (spinYonedaGroupSheaf M).grp.toMonObj
  letI : MonObj (candidateGroupSheaf M).X :=
    (candidateGroupSheaf M).grp.toMonObj
  letI : IsMonHom ((groupProjection M).hom.hom) := by infer_instance
  have hmap : IsMonHom (F.map (affineProjection M)) := by
    rw [← groupProjection_eq_yoneda M]
    infer_instance
  have hsrc : (F.monObjObj (SpinAffine M) : MonObj (F.obj (SpinAffine M))) =
      (spinYonedaGroupSheaf M).grp.toMonObj := by
    exact mapped_reflected_monObj hF (SpinAffine M)
      (spinYonedaGroupSheaf M).grp.toMonObj
  have htgt : (F.monObjObj (candidateAffineObject M) :
      MonObj (F.obj (candidateAffineObject M))) =
      (candidateGroupSheaf M).grp.toMonObj := by
    exact mapped_reflected_monObj hF (candidateAffineObject M)
      (candidateGroupSheaf M).grp.toMonObj
  have hmap' : @IsMonHom _ _ _ (F.obj (SpinAffine M))
      (F.obj (candidateAffineObject M)) (F.monObjObj (SpinAffine M))
      (F.monObjObj (candidateAffineObject M)) (F.map (affineProjection M)) := by
    rw [hsrc, htgt]
    exact hmap
  have hpre : IsMonHom (hF.preimage (F.map (affineProjection M))) := by
    exact @Functor.FullyFaithful.isMonHom_preimage _ _ _ _ _ _ F _ hF _ _ _ _
      (F.map (affineProjection M)) hmap'
  simpa only [hF.preimage_map] using hpre

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineProjection.spinAffineGrpObj
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineProjection.affineProjection_isMonHom

end CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineProjection
