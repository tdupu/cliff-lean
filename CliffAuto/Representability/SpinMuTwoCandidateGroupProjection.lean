import CliffAuto.Representability.SpinMuTwoCandidateGroupScheme
import CliffAuto.Representability.SpinMuTwoFppfQuotient

/-!
# The scalar quotient projection as a group morphism on the affine fppf site

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), transport the verified normal quotient's
group structure to the represented coinvariant sheaf. This identifies
the quotient projection as a morphism of group-valued affine fppf sheaves.
The comparison with the coordinate-ring inclusion and the big-site
assertion are separate obligations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CliffAuto.Representability.SpinMuTwoCandidateGroupProjection

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoNormalCoset SpinMuTwoCandidateAffineGroup
open SpinMuTwoCandidateSheaf SpinMuTwoFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The coinvariant candidate, bundled with the transported quotient group law. -/
noncomputable def candidateGroupSheaf :
    Grp (Sheaf (CommAlgCat.fppfTopology ℤ) (Type 1)) := by
  letI : GrpObj (candidateSheaf M) := candidateSheafGrpObj M
  exact Grp.mk (candidateSheaf M)

/-- The represented candidate sheaf is isomorphic to the normal scalar
quotient as a group object in affine fppf sheaves. -/
noncomputable def quotientCandidateGroupIso :
    scalarFppfQuotient M ≅ candidateGroupSheaf M := by
  let e := groupQuotientCandidateIso M
  letI : GrpObj (scalarFppfQuotient M).X := (scalarFppfQuotient M).grp
  letI : MonObj (scalarFppfQuotient M).X := (scalarFppfQuotient M).grp.toMonObj
  refine Grp.mkIso e ?_ ?_
  · change MonObj.one (X := (scalarFppfQuotient M).X) ≫ e.hom =
      MonObj.one (X := (scalarFppfQuotient M).X) ≫ e.hom
    rfl
  · change MonObj.mul (X := (scalarFppfQuotient M).X) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫
        ((e.inv ⊗ₘ e.inv) ≫ MonObj.mul (X := (scalarFppfQuotient M).X) ≫ e.hom)
    have hcancel : (e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    rw [← Category.assoc, hcancel, Category.id_comp]

/-- The scalar quotient projection, transported to the represented
coinvariant sheaf, is a morphism of group objects. -/
noncomputable def candidateGroupProjection :
    CommHopfAlgCat.pointsFppfGroupObject (spinHopfObj M).unop ⟶
      candidateGroupSheaf M :=
  scalarFppfProjection M ≫ (quotientCandidateGroupIso M).hom

/-- The represented affine-site quotient projection is epimorphic as a
map of group objects. -/
theorem candidateGroupProjection_epi : Epi (candidateGroupProjection M) := by
  change Epi (scalarFppfProjection M ≫ (quotientCandidateGroupIso M).hom)
  infer_instance

/-- The classified scalar closed subgroup is the kernel of the
represented affine-site quotient projection. -/
noncomputable def candidateGroupProjection_kernel :
    IsLimit (KernelFork.ofι
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObj M).unop (scalarIdeal M))
      (by
        change TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
          (spinHopfObj M).unop (scalarIdeal M) ≫
          scalarFppfProjection M ≫ (quotientCandidateGroupIso M).hom = 0
        rw [← Category.assoc,
          TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection]
        simp) : KernelFork (candidateGroupProjection M)) := by
  exact isKernelCompMono
    (scalarFppfProjection_kernel M)
    (quotientCandidateGroupIso M).hom rfl

#print axioms CliffAuto.Representability.SpinMuTwoCandidateGroupProjection.candidateGroupSheaf
#print axioms CliffAuto.Representability.SpinMuTwoCandidateGroupProjection.quotientCandidateGroupIso
#print axioms CliffAuto.Representability.SpinMuTwoCandidateGroupProjection.candidateGroupProjection
#print axioms CliffAuto.Representability.SpinMuTwoCandidateGroupProjection.candidateGroupProjection_epi
#print axioms CliffAuto.Representability.SpinMuTwoCandidateGroupProjection.candidateGroupProjection_kernel

end CliffAuto.Representability.SpinMuTwoCandidateGroupProjection
