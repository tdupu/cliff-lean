import CliffAuto.Representability.SpinMuTwoFiniteFreeHopfScalarSquare
import CliffAuto.Representability.SpinMuTwoGeneralFppfExact

/-!
# Finite-free scalar kernel on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the scalar
`μ₂` group sheaf is the kernel of the represented coinvariant quotient
projection for a finite-free integral quadratic form with a chosen basis.
This is an affine-site statement. The big-site exact sequence and the
other clauses of the manuscript theorem remain separate obligations.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupExact

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralFppfQuotient SpinMuTwoGeneralFppfExact
open SpinMuTwoGeneralFppfKernelModel SpinMuTwoGeneralCandidateGroupProjection
open SpinMuTwoFiniteFreeCandidateGroupProjection
open SpinMuTwoFiniteFreeHopfScalarSquare SpinMuTwoFiniteFreeFppfScalarMap
open SpinMuTwoChosenRootFppfGroup SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private theorem finiteFreeScalar_comp_candidateProjection
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeScalarFppfGroupMap b q M hM ≫
      finiteFreeCandidateGroupProjection b q M hM = 0 := by
  have hzero :
      CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) ≫
        scalarFppfProjectionQ M = 0 := by
    rw [← scalarKernelQFppfIso_hom_comp_inclusion M]
    simp only [Category.assoc,
      CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection,
      comp_zero]
  change finiteFreeScalarFppfGroupMap b q M hM ≫
    ((finiteFreeSpinChosenHopfFppfIso b q M hM).hom ≫
      (scalarFppfProjectionQ M ≫ (quotientCandidateGroupIso M).hom)) = 0
  rw [← Category.assoc, finiteFreeHopfScalarSquare]
  change (chosenHopfRootFppfGroupIso.inv ≫
    CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M)) ≫
      (scalarFppfProjectionQ M ≫ (quotientCandidateGroupIso M).hom) = 0
  have hz : (chosenHopfRootFppfGroupIso.inv ≫
      CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M)) ≫
        scalarFppfProjectionQ M = 0 := by
    rw [Category.assoc, hzero]
    simp
  rw [← Category.assoc, hz]
  simp

/-- The finite-free scalar `μ₂` is the categorical kernel of the
represented affine-fppf quotient projection. -/
noncomputable def finiteFreeCandidateGroupProjection_kernel
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    IsLimit (KernelFork.ofι (f := finiteFreeCandidateGroupProjection b q M hM)
      (finiteFreeScalarFppfGroupMap b q M hM)
      (finiteFreeScalar_comp_candidateProjection b q M hM)) := by
  let eSpin := finiteFreeSpinChosenHopfFppfIso b q M hM
  let eRoot := chosenHopfRootFppfGroupIso
  let eQuot := quotientCandidateGroupIso M
  refine IsKernel.ofIso (scalarFppfProjectionQ M)
    (scalarFppfProjectionQ_kernel_muTwo M)
    (KernelFork.ofι (finiteFreeScalarFppfGroupMap b q M hM)
      (finiteFreeScalar_comp_candidateProjection b q M hM))
    eSpin.symm eQuot eRoot ?_ ?_
  · change eSpin.inv ≫
        (eSpin.hom ≫ scalarFppfProjectionQ M ≫ eQuot.hom) =
        scalarFppfProjectionQ M ≫ eQuot.hom
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · change eRoot.hom ≫ finiteFreeScalarFppfGroupMap b q M hM =
        CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) ≫ eSpin.inv
    have hsq := finiteFreeHopfScalarSquare b q M hM
    change finiteFreeScalarFppfGroupMap b q M hM ≫ eSpin.hom =
      eRoot.inv ≫ CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) at hsq
    calc
      eRoot.hom ≫ finiteFreeScalarFppfGroupMap b q M hM =
          eRoot.hom ≫ (finiteFreeScalarFppfGroupMap b q M hM ≫ eSpin.hom) ≫
            eSpin.inv := by simp
      _ = eRoot.hom ≫
          (eRoot.inv ≫ CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M)) ≫
            eSpin.inv := by rw [hsq]
      _ = CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) ≫ eSpin.inv := by
            simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupExact.finiteFreeCandidateGroupProjection_kernel

end CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupExact
