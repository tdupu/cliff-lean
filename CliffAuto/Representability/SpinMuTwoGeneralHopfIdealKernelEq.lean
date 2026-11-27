import CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal

/-!
# Identifying the arbitrary-form scalar Hopf ideal with a kernel

The ideal classified by the scalar closed subgroup is the kernel of its
surjective map of chosen Hopf coordinates, for every integral matrix form.
This does not construct the quotient of Spin by scalar μ₂.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdealKernelEq

open SpinMuTwoGeneralRelative SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralHopfIdeal SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

private theorem scalarSubgroupAtHopfQ_eq_mk :
    letI : IsClosedImmersion (scalarRelativeQ M).hom.hom.left :=
      scalarRelativeQ_isClosedImmersion M
    scalarSubgroupAtHopfQ M =
      TauCeti.ClosedSubgroupScheme.mk
        (scalarRelativeQ M ≫ (spinHopfIsoQ M).inv) := by
  letI : IsClosedImmersion (scalarRelativeQ M).hom.hom.left :=
    scalarRelativeQ_isClosedImmersion M
  unfold scalarSubgroupAtHopfQ scalarClosedSubgroupQ
  exact TauCeti.ClosedSubgroupScheme.mapIso_mk
    (spinHopfIsoQ M).symm (scalarRelativeQ M)

/-- The classified scalar Hopf ideal is exactly the kernel of the
surjective scalar coordinate Hopf map. -/
theorem scalarIdealQ_eq_scalarKernelIdealQ :
    scalarIdealQ M = scalarKernelIdealQ M := by
  letI : IsClosedImmersion (scalarRelativeQ M).hom.hom.left :=
    scalarRelativeQ_isClosedImmersion M
  let i := scalarRelativeQ M ≫ (spinHopfIsoQ M).inv
  have hP : scalarSubgroupAtHopfQ M = TauCeti.ClosedSubgroupScheme.mk i := by
    exact scalarSubgroupAtHopfQ_eq_mk M
  let e := muTwoHopfIso ≪≫ (TauCeti.ClosedSubgroupScheme.mkIso i).symm
  have hmap : F.map (scalarHopfQ M).op =
      e.hom ≫ (TauCeti.ClosedSubgroupScheme.mk i).1.arrow := by
    have hmap' : F.map (scalarHopfQ M).op =
        muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv := by
      exact (AlgebraicGeometry.hopfSpec.fullyFaithful
        (R := CommRingCat.of ℤ)).map_preimage _
    rw [hmap']
    dsimp [e]
    rw [Category.assoc,
      TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]
  have hker := TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_symm_apply_eq_ker
    (spinHopfObjQ M).unop muTwoHopfObj.unop
    (TauCeti.ClosedSubgroupScheme.mk i) e
    (scalarHopfQ M) (scalarHopfQ_surjective M) hmap
  change OrderDual.ofDual
      ((TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup
        (spinHopfObjQ M).unop).symm (scalarSubgroupAtHopfQ M)) =
      scalarKernelIdealQ M
  rw [hP, scalarKernelIdealQ]
  exact congrArg OrderDual.ofDual hker

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealKernelEq.scalarIdealQ_eq_scalarKernelIdealQ

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdealKernelEq
