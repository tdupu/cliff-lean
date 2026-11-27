import CliffAuto.Representability.SpinMuTwoCandidateYonedaGroup
import CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints

/-!
# Affine Yoneda map of the scalar quotient projection

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the transported group-valued
affine fppf quotient projection with the affine Yoneda map induced
by the scalar coinvariant coordinate inclusion.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateAffineGroup SpinMuTwoCandidateSheaf
open SpinMuTwoCandidateGroupProjection SpinMuTwoCandidateYonedaGroup
open SpinMuTwoCandidateYonedaPoints SpinMuTwoCandidateYonedaSheaf
open SpinMuTwoCandidateProjectionPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev P := (CommHopfAlgCat.pointsPresheafGrp (H M)).X
private noncomputable abbrev Coinvariants :=
  (scalarIdeal M).coinvariants.toSubring

/-- The affine coordinate map of the represented scalar quotient,
before proving that it is a Hopf morphism. -/
noncomputable def affineProjection :
    op (CommAlgCat.of ℤ (H M)) ⟶ candidateAffineObject M :=
  (CommAlgCat.ofHom
    ({ toRingHom := algebraMap (Coinvariants M) (H M)
       commutes' := by intro r; simp } : Coinvariants M →ₐ[ℤ] H M)).op

/-- The same coordinate map viewed through the chosen Spin
convolution-point/Yoneda comparison. -/
theorem candidateProjection_eq_yoneda' :
    (spinPointsYonedaIso M).hom ≫
      ((J.uliftYoneda.{1}).map (affineProjection M)).hom =
        candidateProjection M := by
  exact candidateProjection_eq_yoneda M

/-- The quotient projection, transported to the two represented
group sheaves, is a group morphism. -/
noncomputable def groupProjection :
    spinYonedaGroupSheaf M ⟶ candidateGroupSheaf M :=
  (spinYonedaGroupIso M).inv ≫ candidateGroupProjection M

/-- The fppf sheaf/Yoneda comparison agrees with its pointwise
comparison after the sheafification unit. -/
theorem spinFppfYonedaIso_unit :
    CategoryTheory.toSheafify J (P M) ≫
        eqToHom (congrArg
          (fun Z : Sheaf J (Type 1) => Z.obj)
          (CommHopfAlgCat.pointsFppfGroupObject_X_eq (H M)).symm) ≫
          (spinFppfYonedaIso M).hom.hom =
      eqToHom
          (SpinMuTwoCandidateProjectionPoints.pointsPresheafGrp_X_eq_pointsPresheaf M) ≫
        (spinPointsYonedaIso M).hom := by
  simp [spinFppfYonedaIso]

set_option backward.isDefEq.respectTransparency false in
/-- After the chosen Spin and coinvariant quotient are both written
as affine Yoneda sheaves, the underlying group quotient projection
is induced by the coinvariant coordinate inclusion. -/
theorem groupProjection_eq_yoneda :
    (groupProjection M).hom.hom =
      (J.uliftYoneda.{1}).map (affineProjection M) := by
  change (spinFppfYonedaIso M).inv ≫
    (candidateGroupProjection M).hom.hom =
      (J.uliftYoneda.{1}).map (affineProjection M)
  rw [(spinFppfYonedaIso M).inv_comp_eq]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J
    ((candidateGroupProjection M).hom.hom.hom)
    (((spinFppfYonedaIso M).hom ≫
      (J.uliftYoneda.{1}).map (affineProjection M)).hom)
    (candidateSheaf M).property
  calc
    CategoryTheory.toSheafify J (P M) ≫
        (candidateGroupProjection M).hom.hom.hom =
      eqToHom
          (SpinMuTwoCandidateProjectionPoints.pointsPresheafGrp_X_eq_pointsPresheaf M) ≫
        candidateProjection M := by
          simpa only [P, J, H, eqToHom_refl, Category.id_comp,
            Category.assoc] using candidateGroupProjection_on_points M
    _ = eqToHom
          (SpinMuTwoCandidateProjectionPoints.pointsPresheafGrp_X_eq_pointsPresheaf M) ≫
        (spinPointsYonedaIso M).hom ≫
          ((J.uliftYoneda.{1}).map (affineProjection M)).hom := by
            rw [candidateProjection_eq_yoneda' M]
    _ = CategoryTheory.toSheafify J (P M) ≫
        ((spinFppfYonedaIso M).hom ≫
          (J.uliftYoneda.{1}).map (affineProjection M)).hom := by
            have h := congrArg
              (fun f => f ≫ ((J.uliftYoneda.{1}).map (affineProjection M)).hom)
              (spinFppfYonedaIso_unit M)
            simpa only [P, H, J, eqToHom_refl, Category.id_comp,
              Category.assoc, ObjectProperty.FullSubcategory.comp_hom] using h.symm

#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection.affineProjection
#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection.candidateProjection_eq_yoneda'
#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection.groupProjection
#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection.spinFppfYonedaIso_unit
#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection.groupProjection_eq_yoneda

end CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection
