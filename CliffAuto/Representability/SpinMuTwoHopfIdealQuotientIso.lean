import CliffAuto.Representability.SpinMuTwoFppfQuotient

/-!
# Identifying the scalar ideal's coordinate quotient

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the closed
subgroup occurring as the kernel of the abstract fppf quotient has
coordinate Hopf algebra isomorphic to the chosen scalar μ₂ Hopf algebra.
This identifies coordinate presentations; comparison with the full integral
models and the quotient's affine representability remain separate.
-/

open CategoryTheory Opposite AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealKernelEq

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The coordinate Hopf algebra of the classified scalar subgroup is the
chosen μ₂ Hopf algebra. -/
noncomputable def scalarIdealQuotientIso :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M) ≅
      muTwoHopfObj.unop :=
  TauCeti.CommHopfAlgCat.quotientIsoOfKerOfSurjectiveEq
    (scalarHopf M) (scalarHopf_surjective M)
    (scalarIdeal_eq_scalarKernelIdeal M).symm

/-- The quotient coordinate map becomes the original scalar Hopf map
under the isomorphism. -/
theorem mkQuotient_comp_scalarIdealQuotientIso_hom :
    TauCeti.CommHopfAlgCat.mkQuotient (spinHopfObj M).unop (scalarIdeal M) ≫
      (scalarIdealQuotientIso M).hom = scalarHopf M :=
  TauCeti.CommHopfAlgCat.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom
    (scalarHopf M) (scalarHopf_surjective M)
    (scalarIdeal_eq_scalarKernelIdeal M).symm

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso.scalarIdealQuotientIso
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso.mkQuotient_comp_scalarIdealQuotientIso_hom

end CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso
