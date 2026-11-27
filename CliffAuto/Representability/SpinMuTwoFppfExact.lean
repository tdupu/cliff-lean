import CliffAuto.Representability.SpinMuTwoFppfKernelModel

/-!
# Short exact fppf sequence in chosen matrix-form coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen μ₂
Hopf algebra's fppf points are the categorical kernel of the abstract
quotient projection for matrix-form `Q`. The projection is already checked
fppf-locally surjective in `SpinMuTwoFppfQuotient`. This remains a special
case in abstract Hopf coordinates over the affine fppf algebra site; affine
representability of the quotient over `ℤ`, comparison with the manuscript's
displayed models, and arbitrary finite-free `q` remain open.
-/

open CategoryTheory Limits

namespace CliffAuto.Representability.SpinMuTwoFppfExact

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints SpinMuTwoFppfQuotient
open SpinMuTwoFppfKernelModel

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The chosen μ₂ fppf points form the kernel of the scalar quotient
projection in the category of fppf group sheaves. -/
noncomputable def scalarFppfProjection_kernel_muTwo :
    IsLimit (KernelFork.ofι (f := scalarFppfProjection M)
      (TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopf M))
      (by
        rw [← scalarKernelFppfIso_hom_comp_inclusion M]
        simp only [Category.assoc,
          TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection,
          comp_zero])) :=
  IsKernel.isoKernel
    (scalarFppfProjection M)
    (TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopf M))
    (scalarFppfProjection_kernel M)
    (scalarKernelFppfIso M)
    (scalarKernelFppfIso_hom_comp_inclusion M)

#print axioms CliffAuto.Representability.SpinMuTwoFppfExact.scalarFppfProjection_kernel_muTwo

end CliffAuto.Representability.SpinMuTwoFppfExact
