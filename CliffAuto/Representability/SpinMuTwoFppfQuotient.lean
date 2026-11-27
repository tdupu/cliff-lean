import CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Exact

/-!
# The abstract fppf quotient by the scalar ideal

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the classified
scalar Hopf ideal for the matrix-form `Q` is normal. The generic Tau Ceti
construction therefore gives its quotient as a group object in fppf sheaves,
with a locally surjective projection and the classified subgroup as kernel.
This does not prove that the quotient is affine over `ℤ`, nor identify its
source and kernel with the manuscript's displayed integral models for an
arbitrary finite-free quadratic form.
-/

open CategoryTheory Limits

namespace CliffAuto.Representability.SpinMuTwoFppfQuotient

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The fppf sheaf quotient of matrix-form Spin by its classified scalar
Hopf ideal. -/
noncomputable abbrev scalarFppfQuotient :=
  TauCeti.CommHopfAlgCat.fppfQuotientSheaf (spinHopfObj M).unop
    (scalarIdeal M) (scalarIdeal_isNormal M)

/-- The canonical quotient projection in fppf group sheaves. -/
noncomputable abbrev scalarFppfProjection :=
  TauCeti.CommHopfAlgCat.fppfQuotientProjection (spinHopfObj M).unop
    (scalarIdeal M) (scalarIdeal_isNormal M)

/-- The projection is an epimorphism of fppf group sheaves. -/
theorem scalarFppfProjection_epi : Epi (scalarFppfProjection M) :=
  inferInstance

/-- Every quotient section lifts after an fppf cover. -/
theorem scalarFppfProjection_locallySurjective :
    Sheaf.IsLocallySurjective (scalarFppfProjection M).hom.hom :=
  TauCeti.CommHopfAlgCat.isLocallySurjective_fppfQuotientProjection
    (spinHopfObj M).unop (scalarIdeal M) (scalarIdeal_isNormal M)

/-- The classified scalar closed subgroup is the categorical kernel of
the quotient projection in fppf group sheaves. -/
noncomputable def scalarFppfProjection_kernel :
    IsLimit (KernelFork.ofι
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObj M).unop (scalarIdeal M))
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection
        (spinHopfObj M).unop (scalarIdeal M) (scalarIdeal_isNormal M))) :=
  TauCeti.CommHopfAlgCat.isLimitFppfQuotientKernel
    (spinHopfObj M).unop (scalarIdeal M) (scalarIdeal_isNormal M)

#print axioms CliffAuto.Representability.SpinMuTwoFppfQuotient.scalarFppfProjection_epi
#print axioms CliffAuto.Representability.SpinMuTwoFppfQuotient.scalarFppfProjection_locallySurjective
#print axioms CliffAuto.Representability.SpinMuTwoFppfQuotient.scalarFppfProjection_kernel

end CliffAuto.Representability.SpinMuTwoFppfQuotient
