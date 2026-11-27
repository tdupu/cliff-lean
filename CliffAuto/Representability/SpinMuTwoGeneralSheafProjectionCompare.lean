import CliffAuto.Representability.SpinMuTwoGeneralPointwiseProjectionCompare
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Torsor

/-!
# The normal and homogeneous scalar quotient sheaf projections

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the normal fppf quotient's underlying
sheaf projection with the homogeneous scalar-coset sheaf projection.
This concerns the affine fppf site only.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralSheafProjectionCompare

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealCentralPoints SpinMuTwoGeneralFppfQuotient
open SpinMuTwoGeneralNormalCoset SpinMuTwoGeneralPointwiseProjectionCompare

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The underlying normal-quotient sheaf projection is the homogeneous
scalar-coset sheaf projection. -/
theorem fppfProjection_eq_homogeneous :
    (scalarFppfProjectionQ M).hom.hom ≫
      eqToHom (fppfQuotientUnderlying_eq_cosets M) =
    CommHopfAlgCat.fppfHomogeneousQuotientSheafProjection
      (spinHopfObjQ M).unop (scalarIdealQ M) := by
  ext A x
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralSheafProjectionCompare.fppfProjection_eq_homogeneous

end CliffAuto.Representability.SpinMuTwoGeneralSheafProjectionCompare
