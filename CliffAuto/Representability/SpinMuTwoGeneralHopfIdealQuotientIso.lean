import CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient

/-!
# The arbitrary-form scalar subgroup's coordinate quotient

The coordinate Hopf algebra of the classified scalar subgroup is
isomorphic to the chosen μ₂ Hopf algebra for every integral matrix form.
This is a quotient of Spin coordinates by the subgroup's defining ideal,
not the group-scheme quotient `Spin/μ₂`.
-/

open CategoryTheory Opposite AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso

open SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralHopfIdealKernelEq

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The coordinate Hopf algebra of the scalar subgroup is the chosen
μ₂ Hopf algebra. -/
noncomputable def scalarIdealQQuotientIso :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M) ≅
      muTwoHopfObj.unop :=
  TauCeti.CommHopfAlgCat.quotientIsoOfKerOfSurjectiveEq
    (scalarHopfQ M) (scalarHopfQ_surjective M)
    (scalarIdealQ_eq_scalarKernelIdealQ M).symm

/-- The scalar Hopf map factors through the classified ideal's
coordinate quotient. -/
theorem mkQuotient_comp_scalarIdealQQuotientIso_hom :
    TauCeti.CommHopfAlgCat.mkQuotient (spinHopfObjQ M).unop (scalarIdealQ M) ≫
      (scalarIdealQQuotientIso M).hom = scalarHopfQ M :=
  TauCeti.CommHopfAlgCat.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom
    (scalarHopfQ M) (scalarHopfQ_surjective M)
    (scalarIdealQ_eq_scalarKernelIdealQ M).symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso.scalarIdealQQuotientIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso.mkQuotient_comp_scalarIdealQQuotientIso_hom

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso
