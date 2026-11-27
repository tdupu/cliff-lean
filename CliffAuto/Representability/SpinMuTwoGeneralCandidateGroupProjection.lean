import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme
import CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient

/-!
# The scalar quotient projection as a group morphism on the affine fppf site

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), transport the verified normal quotient's
group structure to the represented coinvariant sheaf. This identifies
the quotient projection as a morphism of group-valued affine fppf sheaves.
The comparison with the coordinate-ring inclusion and the big-site
assertion are separate obligations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralNormalCoset SpinMuTwoGeneralCandidateAffineGroup
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The coinvariant candidate, bundled with the transported quotient group law. -/
noncomputable def candidateGroupSheaf :
    Grp (Sheaf (CommAlgCat.fppfTopology ℤ) (Type 1)) := by
  letI : GrpObj (candidateSheaf M) := candidateSheafGrpObj M
  exact Grp.mk (candidateSheaf M)

/-- The represented candidate sheaf is isomorphic to the normal scalar
quotient as a group object in affine fppf sheaves. -/
noncomputable def quotientCandidateGroupIso :
    scalarFppfQuotientQ M ≅ candidateGroupSheaf M := by
  let e := groupQuotientCandidateIso M
  letI : GrpObj (scalarFppfQuotientQ M).X := (scalarFppfQuotientQ M).grp
  letI : MonObj (scalarFppfQuotientQ M).X := (scalarFppfQuotientQ M).grp.toMonObj
  refine Grp.mkIso e ?_ ?_
  · change MonObj.one (X := (scalarFppfQuotientQ M).X) ≫ e.hom =
      MonObj.one (X := (scalarFppfQuotientQ M).X) ≫ e.hom
    rfl
  · change MonObj.mul (X := (scalarFppfQuotientQ M).X) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫
        ((e.inv ⊗ₘ e.inv) ≫ MonObj.mul (X := (scalarFppfQuotientQ M).X) ≫ e.hom)
    have hcancel : (e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    rw [← Category.assoc, hcancel, Category.id_comp]

/-- The scalar quotient projection, transported to the represented
coinvariant sheaf, is a morphism of group objects. -/
noncomputable def candidateGroupProjection :
    CommHopfAlgCat.pointsFppfGroupObject (spinHopfObjQ M).unop ⟶
      candidateGroupSheaf M :=
  scalarFppfProjectionQ M ≫ (quotientCandidateGroupIso M).hom

/-- The represented affine-site quotient projection is epimorphic as a
map of group objects. -/
theorem candidateGroupProjection_epi : Epi (candidateGroupProjection M) := by
  change Epi (scalarFppfProjectionQ M ≫ (quotientCandidateGroupIso M).hom)
  infer_instance

/-- The classified scalar closed subgroup is the kernel of the
represented affine-site quotient projection. -/
noncomputable def candidateGroupProjection_kernel :
    IsLimit (KernelFork.ofι
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObjQ M).unop (scalarIdealQ M))
      (by
        change TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
          (spinHopfObjQ M).unop (scalarIdealQ M) ≫
          scalarFppfProjectionQ M ≫ (quotientCandidateGroupIso M).hom = 0
        rw [← Category.assoc,
          TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection]
        simp) : KernelFork (candidateGroupProjection M)) := by
  exact isKernelCompMono
    (scalarFppfProjectionQ_kernel M)
    (quotientCandidateGroupIso M).hom rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection.candidateGroupSheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection.quotientCandidateGroupIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection.candidateGroupProjection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection.candidateGroupProjection_epi
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection.candidateGroupProjection_kernel

end CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection
