import CliffAuto.Representability.SpinMuTwoHopfIdealKernelEq
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# Points of the scalar μ₂ Hopf ideal

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the subgroup of
points cut out by the classified ideal equals the image of the scalar
Hopf-coordinate map on every commutative ℤ-algebra. This is the input for
transferring the already checked scheme-point centrality to the ideal.
It does not identify the group-scheme quotient `Spin/μ₂`.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoHopfIdealPoints

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealKernelEq

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar subgroup cut out by its classified Hopf ideal is, on every
value algebra, exactly the image of the scalar Hopf-coordinate point map. -/
theorem scalarIdeal_points_eq_range (A : CommAlgCat ℤ) :
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObj M).unop (scalarIdeal M) A =
      ((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopf M)).app A).hom.range := by
  rw [scalarIdeal_eq_scalarKernelIdeal]
  exact TauCeti.HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor
    (scalarHopf M) (scalarHopf_surjective M) A

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealPoints.scalarIdeal_points_eq_range

end CliffAuto.Representability.SpinMuTwoHopfIdealPoints
