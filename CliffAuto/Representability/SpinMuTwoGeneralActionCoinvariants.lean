import CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective
import CliffAuto.Representability.SpinMuTwoGeneralActionTarget

/-!
# Generic scalar action equalizer and Hopf coinvariants

For every integral matrix form `CFq M`, the invariant equalizer of the
chosen scalar action is the Hopf coinvariant subalgebra of Spin.
This is a coordinate input for `thm:short-exact-sequence`
(auto-tex L3594–L3614); it does not assert affine quotient
representability or cover the basis-free form.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionCoinvariants

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop

/-- The source-target equalizer of the generic scalar action is precisely
the underlying subring of Hopf coinvariants. -/
theorem actionEqLocusQ_eq_coinvariants :
    (actionSourceQ M).eqLocus (actionTargetQ M) =
      (scalarIdealQ M).coinvariants.toSubring := by
  ext h
  rw [RingHom.mem_eqLocus, Subalgebra.mem_toSubring,
    TauCeti.HopfIdeal.mem_coinvariants_iff,
    actionTargetQ_eq]
  exact eq_comm

/-- The Spin coordinate algebra of every integral matrix form is integral
over the Hopf coinvariants of its classified scalar subgroup. -/
theorem spinIntegralQ_coinvariants :
    Algebra.IsIntegral (scalarIdealQ M).coinvariants.toSubring (SpinCoordQ M) := by
  rw [← actionEqLocusQ_eq_coinvariants,
    SpinMuTwoGeneralActionFiniteProjective.actionSourceQ_eq_algebraMap]
  exact SpinMuTwoGeneralActionFiniteProjective.actionInvariant_isIntegral M

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionCoinvariants.actionEqLocusQ_eq_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionCoinvariants.spinIntegralQ_coinvariants

end CliffAuto.Representability.SpinMuTwoGeneralActionCoinvariants
