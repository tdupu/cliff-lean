import CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-!
# The scalar group scheme is the categorical kernel

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
scalar μ₂ group scheme is the categorical kernel of the represented
coinvariant projection over `Spec ℤ`. This is still before transport
to sheaves on the big fppf site.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralKernelScheme

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralCandidateHopf
open SpinMuTwoGeneralOriginalHopfProjection
open SpinMuTwoGeneralKernelSpecCompare SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F :=
  AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The chosen scalar μ₂ is the categorical kernel of the matrix-form
coinvariant projection in group schemes over `Spec ℤ`. -/
noncomputable def scalarKernelSchemeIso :
    F.obj muTwoHopfObj ≅
      kernel (F.map (candidateHopfToSpin M).op) :=
  (chosenScalar_isPullback M).isoIsPullback _ _
    (TauCeti.GroupScheme.isPullback_kernel
      (F.map (candidateHopfToSpin M).op))

/-- The categorical kernel inclusion is the chosen scalar map. -/
theorem scalarKernelSchemeIso_hom_comp_ι :
    (scalarKernelSchemeIso M).hom ≫
        kernel.ι (F.map (candidateHopfToSpin M).op) =
      F.map (scalarHopfQ M).op :=
  (chosenScalar_isPullback M).isoIsPullback_hom_fst _ _
    (TauCeti.GroupScheme.isPullback_kernel
      (F.map (candidateHopfToSpin M).op))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelScheme.scalarKernelSchemeIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelScheme.scalarKernelSchemeIso_hom_comp_ι

end CliffAuto.Representability.SpinMuTwoGeneralKernelScheme
