import CliffAuto.Representability.SpinMuTwoGeneralFppfKernelModel

/-!
# Abstract affine fppf exactness for arbitrary integral matrix forms

The chosen μ₂ Hopf algebra's fppf points are the categorical kernel of
the abstract quotient projection for each `CFq M`. The projection is
fppf-locally surjective by `SpinMuTwoGeneralFppfQuotient`. This is an
affine-site statement in chosen coordinates; representability and the
manuscript's big-site claim remain separate.
-/

open CategoryTheory Limits

namespace CliffAuto.Representability.SpinMuTwoGeneralFppfExact

open SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralFppfQuotient
open SpinMuTwoGeneralFppfKernelModel

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Chosen μ₂ fppf points form the kernel of the arbitrary matrix-form
scalar quotient projection in affine fppf group sheaves. -/
noncomputable def scalarFppfProjectionQ_kernel_muTwo :
    IsLimit (KernelFork.ofι (f := scalarFppfProjectionQ M)
      (TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M))
      (by
        rw [← scalarKernelQFppfIso_hom_comp_inclusion M]
        simp only [Category.assoc,
          TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection,
          comp_zero])) :=
  IsKernel.isoKernel
    (scalarFppfProjectionQ M)
    (TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M))
    (scalarFppfProjectionQ_kernel M)
    (scalarKernelQFppfIso M)
    (scalarKernelQFppfIso_hom_comp_inclusion M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfExact.scalarFppfProjectionQ_kernel_muTwo

end CliffAuto.Representability.SpinMuTwoGeneralFppfExact
