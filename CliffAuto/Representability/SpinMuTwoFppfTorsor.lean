import CliffAuto.Representability.SpinMuTwoFppfExact
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Torsor

/-!
# The scalar fppf quotient projection is a μ₂ torsor

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the quotient
projection by the classified central scalar subgroup of matrix-form
`Spin_Q` has the torsor kernel-pair property on the affine fppf algebra
site. The subgroup is identified with chosen μ₂ Hopf points in
`SpinMuTwoFppfKernelModel`. This theorem does not assert that the quotient
sheaf is represented by an affine group scheme over `ℤ`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CliffAuto.Representability.SpinMuTwoFppfTorsor

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints SpinMuTwoFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The fppf quotient projection has the scalar subgroup as its torsor
kernel pair: `(g,n) ↦ (g,gn)` identifies `Spin_Q × μ₂` with the pullback
of the projection along itself, in the chosen affine-fppf coordinates. -/
theorem scalarFppfProjection_torsor :
    IsPullback
      (CartesianMonoidalCategory.fst _ _)
      (TauCeti.CommHopfAlgCat.fppfQuotientTorsorAction
        (spinHopfObj M).unop (scalarIdeal M))
      (scalarFppfProjection M).hom.hom
      (scalarFppfProjection M).hom.hom :=
  TauCeti.CommHopfAlgCat.isPullback_fppfQuotientTorsor
    (spinHopfObj M).unop (scalarIdeal M) (scalarIdeal_isNormal M)

#print axioms CliffAuto.Representability.SpinMuTwoFppfTorsor.scalarFppfProjection_torsor

end CliffAuto.Representability.SpinMuTwoFppfTorsor
