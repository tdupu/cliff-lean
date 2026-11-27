import CliffAuto.Representability.SpinMuTwoPointwiseProjectionCompare
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Torsor

/-!
# The normal and homogeneous scalar quotient sheaf projections

For the chosen matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the normal fppf quotient's underlying
sheaf projection with the homogeneous scalar-coset sheaf projection.
This concerns the affine fppf site only.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoSheafProjectionCompare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints SpinMuTwoFppfQuotient
open SpinMuTwoNormalCoset SpinMuTwoPointwiseProjectionCompare

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The underlying normal-quotient sheaf projection is the homogeneous
scalar-coset sheaf projection. -/
theorem fppfProjection_eq_homogeneous :
    (scalarFppfProjection M).hom.hom ≫
      eqToHom (fppfQuotientUnderlying_eq_cosets M) =
    CommHopfAlgCat.fppfHomogeneousQuotientSheafProjection
      (spinHopfObj M).unop (scalarIdeal M) := by
  ext A x
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoSheafProjectionCompare.fppfProjection_eq_homogeneous

end CliffAuto.Representability.SpinMuTwoSheafProjectionCompare
