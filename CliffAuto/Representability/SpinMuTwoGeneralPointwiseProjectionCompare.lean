import CliffAuto.Representability.SpinMuTwoGeneralNormalCoset
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic

/-!
# The normal scalar quotient and homogeneous scalar coset point maps

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the underlying point map of Tau Ceti's
normal quotient presheaf with its homogeneous scalar-coset projection.
This is a presheaf-level comparison on the affine site.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralPointwiseProjectionCompare

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralHopfIdealCentralPoints
open SpinMuTwoGeneralNormalCoset

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop

/-- The underlying normal-quotient projection sends each Spin point to
the same scalar coset as the homogeneous quotient projection. -/
theorem pointwiseProjection_eq_homogeneous :
    (CommHopfAlgCat.pointwiseQuotientPresheafGrpProjection
        (H M) (scalarIdealQ M) (scalarIdealQ_isNormal M)).hom.hom ≫
      eqToHom (pointwiseQuotientUnderlying_eq_cosets M) =
    eqToHom ((CommHopfAlgCat.pointsPresheafGrp_X_eq (H M)).trans
      (CommHopfAlgCat.pointsGroupPresheaf_ulift_forget_eq_pointsPresheaf_ulift (H M))) ≫
      CommHopfAlgCat.homogeneousQuotientPresheafProjection (H M) (scalarIdealQ M) := by
  ext A x
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralPointwiseProjectionCompare.pointwiseProjection_eq_homogeneous

end CliffAuto.Representability.SpinMuTwoGeneralPointwiseProjectionCompare
