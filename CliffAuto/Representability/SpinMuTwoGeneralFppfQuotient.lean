import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Exact

/-!
# Abstract affine fppf quotient for arbitrary integral matrix forms

For every `CFq M`, Tau Ceti's normal-Hopf-ideal construction gives the
quotient by scalar μ₂ as a group object in affine fppf sheaves. Its
projection is locally surjective, with the classified scalar subgroup
as categorical kernel. Affine representability and the big-site claim
are separate obligations.
-/

open CategoryTheory Limits

namespace CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealCentralPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The abstract affine fppf quotient of arbitrary matrix-form Spin
by the classified scalar Hopf ideal. -/
noncomputable abbrev scalarFppfQuotientQ :=
  TauCeti.CommHopfAlgCat.fppfQuotientSheaf (spinHopfObjQ M).unop
    (scalarIdealQ M) (scalarIdealQ_isNormal M)

/-- The canonical projection to the abstract affine fppf quotient. -/
noncomputable abbrev scalarFppfProjectionQ :=
  TauCeti.CommHopfAlgCat.fppfQuotientProjection (spinHopfObjQ M).unop
    (scalarIdealQ M) (scalarIdealQ_isNormal M)

/-- The projection is an epimorphism of affine fppf group sheaves. -/
theorem scalarFppfProjectionQ_epi : Epi (scalarFppfProjectionQ M) :=
  inferInstance

/-- Every quotient section lifts after an affine fppf cover. -/
theorem scalarFppfProjectionQ_locallySurjective :
    Sheaf.IsLocallySurjective (scalarFppfProjectionQ M).hom.hom :=
  TauCeti.CommHopfAlgCat.isLocallySurjective_fppfQuotientProjection
    (spinHopfObjQ M).unop (scalarIdealQ M) (scalarIdealQ_isNormal M)

/-- The classified scalar subgroup is the categorical kernel of the
quotient projection in affine fppf group sheaves. -/
noncomputable def scalarFppfProjectionQ_kernel :
    IsLimit (KernelFork.ofι
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObjQ M).unop (scalarIdealQ M))
      (TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion_comp_fppfQuotientProjection
        (spinHopfObjQ M).unop (scalarIdealQ M) (scalarIdealQ_isNormal M))) :=
  TauCeti.CommHopfAlgCat.isLimitFppfQuotientKernel
    (spinHopfObjQ M).unop (scalarIdealQ M) (scalarIdealQ_isNormal M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient.scalarFppfProjectionQ_epi
#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient.scalarFppfProjectionQ_locallySurjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient.scalarFppfProjectionQ_kernel

end CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient
