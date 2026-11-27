import CliffAuto.Representability.SpinMuTwoHopfIdeal

/-!
# Identifying the scalar Hopf ideal with a coordinate kernel

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the ideal obtained
from Tau Ceti's closed-subgroup classification is the kernel of the
surjective coordinate map representing scalar μ₂ in the chosen abstract
Hopf presentations. This identifies two descriptions of the subgroup;
it does not construct the manuscript's quotient `Spin/μ₂`.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoHopfIdealKernelEq

open SpinMuTwoRelative SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

private theorem scalarSubgroupAtHopf_eq_mk :
    letI : IsClosedImmersion (scalarRelative M).hom.hom.left :=
      scalarRelative_isClosedImmersion M
    scalarSubgroupAtHopf M =
      TauCeti.ClosedSubgroupScheme.mk
        (scalarRelative M ≫ (spinHopfIso M).inv) := by
  letI : IsClosedImmersion (scalarRelative M).hom.hom.left :=
    scalarRelative_isClosedImmersion M
  unfold scalarSubgroupAtHopf scalarClosedSubgroup
  exact TauCeti.ClosedSubgroupScheme.mapIso_mk
    (spinHopfIso M).symm (scalarRelative M)

/-- The classified ideal of scalar μ₂ is the kernel of its surjective
Hopf-coordinate map, for the chosen abstract presentations. -/
theorem scalarIdeal_eq_scalarKernelIdeal :
    scalarIdeal M = scalarKernelIdeal M := by
  letI : IsClosedImmersion (scalarRelative M).hom.hom.left :=
    scalarRelative_isClosedImmersion M
  let i := scalarRelative M ≫ (spinHopfIso M).inv
  have hP : scalarSubgroupAtHopf M = TauCeti.ClosedSubgroupScheme.mk i := by
    exact scalarSubgroupAtHopf_eq_mk M
  let e := muTwoHopfIso ≪≫ (TauCeti.ClosedSubgroupScheme.mkIso i).symm
  have hmap : F.map (scalarHopf M).op =
      e.hom ≫ (TauCeti.ClosedSubgroupScheme.mk i).1.arrow := by
    have hmap' : F.map (scalarHopf M).op =
        muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv := by
      exact (AlgebraicGeometry.hopfSpec.fullyFaithful
        (R := CommRingCat.of ℤ)).map_preimage _
    rw [hmap']
    dsimp [e]
    rw [Category.assoc,
      TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]
  have hker := TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_symm_apply_eq_ker
    (spinHopfObj M).unop muTwoHopfObj.unop
    (TauCeti.ClosedSubgroupScheme.mk i) e
    (scalarHopf M) (scalarHopf_surjective M) hmap
  change OrderDual.ofDual
      ((TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup
        (spinHopfObj M).unop).symm (scalarSubgroupAtHopf M)) =
      scalarKernelIdeal M
  rw [hP, scalarKernelIdeal]
  exact congrArg OrderDual.ofDual hker

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealKernelEq.scalarIdeal_eq_scalarKernelIdeal

end CliffAuto.Representability.SpinMuTwoHopfIdealKernelEq
