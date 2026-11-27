import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfCokernelTransport

/-!
# Remove the describing-matrix hypothesis from the finite-free quotient

For `thm:short-exact-sequence` (auto-tex L3594–L3614), every integral
quadratic form on a finite-free module has a describing integer matrix
in any chosen basis. We choose such a matrix and package the already
checked big-fppf scalar kernel and cokernel with no matrix parameter
or matrix-compatibility hypothesis in their external statements.

The construction still depends on a chosen basis; its intrinsic
basis-independent comparison and the Orthogonal, GSpin, and Picard
clauses remain separate.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix

open SpinMuTwoFiniteFreeBigFppfProjection
open SpinMuTwoFiniteFreeBigFppfScalarTriangle
open SpinMuTwoFiniteFreeBigFppfKernelTransport
open SpinMuTwoFiniteFreeBigFppfCokernelTransport
open SpinMuTwoGeneralCandidateBigFppfGroup

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- An integral matrix describing `q` in the chosen basis. -/
noncomputable def describingMatrix (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) : Matrix (Fin m) (Fin m) ℤ :=
  Classical.choose (exists_matrix_qR (q.comp b.equivFun.symm.toLinearMap))

theorem describingMatrix_spec (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    qR (describingMatrix b q) ℤ = q.comp b.equivFun.symm.toLinearMap :=
  Classical.choose_spec (exists_matrix_qR (q.comp b.equivFun.symm.toLinearMap))

/-- A represented quotient group sheaf for `q`, with a basis chosen but
with the describing matrix chosen internally. -/
noncomputable def pspinBigFppfGroup (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) : Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  candidateBigFppfGroup (describingMatrix b q)

/-- The chosen-basis Spin sheaf used for the quotient sequence. -/
noncomputable def spinBigFppfGroup (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) : Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  finiteFreeSpinBigFppfGroup b q (describingMatrix b q)
    (describingMatrix_spec b q)

/-- Scalar μ₂ inclusion, with no describing-matrix argument. -/
noncomputable def scalarMap (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    SpinMuTwoGeneralBigFppfScalar.chosenMuTwoBigFppfGroup ⟶
      spinBigFppfGroup b q :=
  finiteFreeScalarBigFppfMap b q (describingMatrix b q)
    (describingMatrix_spec b q)

/-- Projection to the represented quotient, with no matrix argument. -/
noncomputable def projection (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    spinBigFppfGroup b q ⟶ pspinBigFppfGroup b q :=
  finiteFreeCandidateBigFppfProjection b q (describingMatrix b q)
    (describingMatrix_spec b q)

/-- The scalar inclusion is the categorical kernel of the projection. -/
noncomputable def scalar_isKernel (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    IsLimit (KernelFork.ofι (scalarMap b q)
      (finiteFreeScalarBigFppfMap_comp_projection b q
        (describingMatrix b q) (describingMatrix_spec b q))) :=
  finiteFreeScalarBigFppfKernel b q (describingMatrix b q)
    (describingMatrix_spec b q)

/-- The quotient projection is the categorical cokernel of scalar μ₂. -/
noncomputable def scalar_isCokernel (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    IsColimit (CokernelCofork.ofπ (projection b q)
      (finiteFreeScalarBigFppfMap_comp_projection b q
        (describingMatrix b q) (describingMatrix_spec b q))) :=
  finiteFreeScalarBigFppf_isCokernel b q (describingMatrix b q)
    (describingMatrix_spec b q)

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix.describingMatrix_spec
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix.scalar_isKernel
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix.scalar_isCokernel

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix
