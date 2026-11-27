import CliffAuto.Representability.SpinMuTwoOriginalSheafProjection

/-!
# Affine-fppf exactness for the original Spin Hopf group sheaf

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), transfer the checked scalar quotient
epimorphism and kernel from convolution-point sheaves to the
sheafified Yoneda group of the original Spin Hopf group object.
-/

open CategoryTheory Opposite CategoryTheory.Limits
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoOriginalSheafExactness

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoOriginalYonedaSheafGroup SpinMuTwoOriginalSheafProjection
open SpinMuTwoCandidateGroupProjection SpinMuTwoCandidateYonedaProjection
open SpinMuTwoFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)
private noncomputable abbrev Original :=
  S.mapGrp.obj
    (TauCeti.CommHopfAlgCat.groupFunctorGrp
      (yonedaGrpObj (CommHopfAlgCat.grpObj (H M)) ⋙
        GrpCat.uliftFunctor.{1, 0}))

/-- The original quotient projection factors through the
convolution-point comparison isomorphism. -/
theorem originalGroupProjection_eq :
    originalGroupProjection M =
      (originalSpinFppfGroupIso M).hom ≫ candidateGroupProjection M := by
  simp [originalGroupProjection, groupProjection]

/-- The original Spin Hopf group's scalar quotient projection
is epimorphic on affine-fppf group sheaves. -/
theorem originalGroupProjection_epi : Epi (originalGroupProjection M) := by
  rw [originalGroupProjection_eq]
  exact epi_comp' inferInstance (candidateGroupProjection_epi M)

/-- The scalar closed subgroup, viewed inside the original Spin
Hopf group's affine-fppf Yoneda sheaf. -/
noncomputable def originalScalarInclusion :=
  TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
    (H M) (scalarIdeal M) ≫ (originalSpinFppfGroupIso M).inv

theorem originalScalarInclusion_comp_projection :
    originalScalarInclusion M ≫ originalGroupProjection M = 0 := by
  rw [originalScalarInclusion, originalGroupProjection_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
      (H M) (scalarIdeal M) ≫
        scalarFppfProjection M ≫ (quotientCandidateGroupIso M).hom = 0
  rw [← Category.assoc,
    TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection]
  simp

/-- The scalar closed subgroup is the kernel of the quotient
projection from the original Spin Hopf group's sheafified Yoneda group. -/
noncomputable def originalScalarInclusion_kernel :
    IsLimit (KernelFork.ofι (originalScalarInclusion M)
      (originalScalarInclusion_comp_projection M) :
        KernelFork (originalGroupProjection M)) := by
  have hcomp :
      (originalSpinFppfGroupIso M).inv ≫ originalGroupProjection M =
        candidateGroupProjection M := by
    rw [originalGroupProjection_eq]
    simp
  refine KernelFork.isLimitOfIsLimitOfIff
    (candidateGroupProjection_kernel M)
    (originalGroupProjection M)
    (originalSpinFppfGroupIso M).symm ?_
  intro W φ
  change φ ≫ candidateGroupProjection M = 0 ↔
    φ ≫ ((originalSpinFppfGroupIso M).inv ≫ originalGroupProjection M) = 0
  rw [hcomp]

#print axioms CliffAuto.Representability.SpinMuTwoOriginalSheafExactness.originalGroupProjection_eq
#print axioms CliffAuto.Representability.SpinMuTwoOriginalSheafExactness.originalGroupProjection_epi
#print axioms CliffAuto.Representability.SpinMuTwoOriginalSheafExactness.originalScalarInclusion_kernel

end CliffAuto.Representability.SpinMuTwoOriginalSheafExactness
