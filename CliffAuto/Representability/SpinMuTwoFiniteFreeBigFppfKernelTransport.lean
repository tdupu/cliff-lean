import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfScalarTriangle
import CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel

/-!
# Finite-free scalar kernel on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-presented scalar kernel transports through the chosen-basis
Spin group-sheaf isomorphism. The quotient universal property,
intrinsic basis independence, Orthogonal/GSpin and Picard clauses
remain separate.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfKernelTransport

open SpinMuTwoGeneralBigFppfKernel
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoFiniteFreeBigFppfProjection
open SpinMuTwoFiniteFreeBigFppfScalarTriangle
open SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The chosen scalar μ₂ is the categorical kernel of the
finite-free matrix-presented Spin projection on the big fppf site. -/
noncomputable def finiteFreeScalarBigFppfKernel
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    IsLimit (KernelFork.ofι
      (finiteFreeScalarBigFppfMap b q M hM)
      (finiteFreeScalarBigFppfMap_comp_projection b q M hM)) := by
  let eSpin := finiteFreeSpinChosenHopfBigFppfIso b q M hM
  let eKernel := scalarKernelBigFppfIso M
  have hk : eKernel.inv ≫ chosenScalarBigFppfMap M =
      kernel.ι (candidateBigFppfProjection M) := by
    apply eKernel.inv_comp_eq.mpr
    exact (scalarKernelBigFppfIso_hom_comp_ι M).symm
  refine IsKernel.ofIso (candidateBigFppfProjection M)
    (kernelIsKernel (candidateBigFppfProjection M))
    (KernelFork.ofι (finiteFreeScalarBigFppfMap b q M hM)
      (finiteFreeScalarBigFppfMap_comp_projection b q M hM))
    eSpin.symm (Iso.refl _) eKernel.symm ?_ ?_
  · simp [finiteFreeCandidateBigFppfProjection, eSpin]
  · change eKernel.inv ≫
        (chosenScalarBigFppfMap M ≫ eSpin.inv) =
      kernel.ι (candidateBigFppfProjection M) ≫ eSpin.inv
    simpa only [← Category.assoc] using
      congrArg (fun f => f ≫ eSpin.inv) hk

/-- Exactness of the matrix-presented scalar sequence on the big
fppf site for a finite-free form with chosen basis. -/
theorem finiteFreeScalarBigFppfExact
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    (finiteFreeScalarBigFppfMap b q M hM ≫
      finiteFreeCandidateBigFppfProjection b q M hM = 0) ∧
    (Nonempty (IsLimit (KernelFork.ofι
      (finiteFreeScalarBigFppfMap b q M hM)
      (finiteFreeScalarBigFppfMap_comp_projection b q M hM)))) ∧
    Epi (finiteFreeCandidateBigFppfProjection b q M hM) := by
  exact ⟨finiteFreeScalarBigFppfMap_comp_projection b q M hM,
    ⟨finiteFreeScalarBigFppfKernel b q M hM⟩,
    finiteFreeCandidateBigFppfProjection_epi b q M hM⟩

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfKernelTransport.finiteFreeScalarBigFppfKernel
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfKernelTransport.finiteFreeScalarBigFppfExact

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfKernelTransport
