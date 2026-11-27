import CliffAuto.Representability.SpinMuTwoActionFiniteProjective
import CliffAuto.Representability.SpinMuTwoActionTarget

/-!
# The scalar action equalizer and Hopf coinvariants

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the invariant equalizer of the chosen
scalar action is the Hopf coinvariant subalgebra of Spin.
This does not assert affine quotient representability.
-/

namespace CliffAuto.Representability.SpinMuTwoActionCoinvariants

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop

/-- The source-target equalizer of the chosen scalar action is precisely
the underlying subring of Hopf coinvariants. -/
theorem actionEqLocus_eq_coinvariants :
    (actionSource M).eqLocus (actionTarget M) =
      (scalarIdeal M).coinvariants.toSubring := by
  ext h
  rw [RingHom.mem_eqLocus, Subalgebra.mem_toSubring,
    TauCeti.HopfIdeal.mem_coinvariants_iff,
    actionTarget_eq]
  exact eq_comm

/-- The Spin coordinate algebra is integral over the Hopf coinvariants
of its classified scalar subgroup. This is the integral invariant-ring
step for matrix-form `Q`, not quotient representability. -/
theorem spinIntegral_coinvariants :
    Algebra.IsIntegral (scalarIdeal M).coinvariants.toSubring (SpinCoord M) := by
  rw [← actionEqLocus_eq_coinvariants,
    SpinMuTwoActionFiniteProjective.actionSource_eq_algebraMap]
  exact SpinMuTwoActionFiniteProjective.actionInvariant_isIntegral M

#print axioms CliffAuto.Representability.SpinMuTwoActionCoinvariants.actionEqLocus_eq_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoActionCoinvariants.spinIntegral_coinvariants

end CliffAuto.Representability.SpinMuTwoActionCoinvariants
