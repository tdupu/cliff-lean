import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealKernelEq
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# Points of the arbitrary-form scalar Hopf ideal

For any integral matrix form, the subgroup cut out by the classified
scalar Hopf ideal equals the image of the scalar Hopf point map on every
commutative ℤ-algebra.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdealPoints

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealKernelEq

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The points cut out by the scalar Hopf ideal are exactly the range
of the scalar coordinate point map. -/
theorem scalarIdealQ_points_eq_range (A : CommAlgCat ℤ) :
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A =
      ((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)).app A).hom.range := by
  rw [scalarIdealQ_eq_scalarKernelIdealQ]
  exact TauCeti.HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor
    (scalarHopfQ M) (scalarHopfQ_surjective M) A

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealPoints.scalarIdealQ_points_eq_range

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdealPoints
