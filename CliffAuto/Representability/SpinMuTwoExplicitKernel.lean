import CliffAuto.Representability.SpinMuTwoChosenCoordRingMap
import CliffAuto.Representability.SpinMuTwoHopfIdealKernelEq

/-!
# Scalar subgroup equations in displayed Spin coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the checked
coordinate-ring square compares the kernel cutting out the displayed
scalar subscheme with the kernel of the chosen Hopf-coordinate map.
This is for the manuscript's matrix-form `Q`, not arbitrary finite-free `q`.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoExplicitKernel

open SpinMuTwoHopfPresentation SpinMuTwoChosenCoordIso SpinChosenCoordIso
open SpinMuTwoChosenCoordRingMap SpinMuTwoCoord
open SpinMuTwoHopfIdeal SpinMuTwoHopfIdealKernelEq

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Vanishing under the displayed scalar coordinate map is equivalent to
vanishing under the chosen Hopf map after changing Spin coordinates. -/
theorem mem_scalarKernel_iff
    (x : coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)) :
    (scalarCoordHom M).hom x = 0 ↔
      (scalarHopf M).hom ((chosenSpinRingEquiv M) x) = 0 := by
  have h := congrArg (fun f => f.hom x) (scalarRing_comm M)
  change (scalarHopf M).hom ((chosenSpinRingEquiv M) x) =
    chosenRingEquiv ((scalarCoordHom M).hom x) at h
  rw [h]
  exact chosenRingEquiv.injective.eq_iff.symm.trans (by simp)

/-- The defining ideal of the displayed scalar closed subscheme is the
pullback of the chosen scalar Hopf-map kernel along the Spin coordinate
equivalence. -/
theorem scalarKernel_comap :
    Ideal.comap (chosenSpinRingEquiv M).toRingHom
        (RingHom.ker (scalarHopf M).hom.toAlgHom.toRingHom) =
      RingHom.ker (scalarCoordHom M).hom := by
  ext x
  change (scalarHopf M).hom ((chosenSpinRingEquiv M) x) = 0 ↔
    (scalarCoordHom M).hom x = 0
  exact (mem_scalarKernel_iff M x).symm

/-- The ideal classified from the scalar closed subgroup has exactly the
displayed scalar equations after the chosen Spin coordinate change. -/
theorem scalarIdeal_comap :
    Ideal.comap (chosenSpinRingEquiv M).toRingHom (scalarIdeal M).toIdeal =
      RingHom.ker (scalarCoordHom M).hom := by
  rw [scalarIdeal_eq_scalarKernelIdeal, scalarKernelIdeal,
    TauCeti.HopfIdeal.kerOfSurjective_toIdeal]
  exact scalarKernel_comap M

#print axioms CliffAuto.Representability.SpinMuTwoExplicitKernel.mem_scalarKernel_iff
#print axioms CliffAuto.Representability.SpinMuTwoExplicitKernel.scalarKernel_comap
#print axioms CliffAuto.Representability.SpinMuTwoExplicitKernel.scalarIdeal_comap

end CliffAuto.Representability.SpinMuTwoExplicitKernel
