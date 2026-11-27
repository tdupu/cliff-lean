import CliffAuto.Representability.SpinMuTwoCoinvariantWeight

/-!
# Multiplication of odd scalar weights in Spin coordinates

For the classified scalar μ₂ action on matrix-form Spin, products of
two odd-weight coordinates are invariant. This is one direction of the
strong-grading condition needed for the affine quotient argument.
-/

namespace CliffAuto.Representability.SpinMuTwoScalarWeightMultiplication

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoRoot
open SpinMuTwoScalarWeightTwo SpinMuTwoCoinvariantWeight SpinMuTwoWeightTwo

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule

/-- The odd weight space for the transported standard μ₂ coaction on
the chosen matrix-form Spin coordinate algebra. -/
private def IsOdd (h : SpinCoord M) : Prop :=
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    standardScalarComoduleAlgebra M
  h ∈ Comodule.weightSpace ℤ (Multiplicative (ZMod 2))
    (SpinCoord M) (Multiplicative.ofAdd 1)

/-- The product of two odd scalar weights is a classified scalar
Hopf coinvariant, for the actual Spin coordinate algebra. -/
theorem odd_mul_odd_coinvariant (a b : SpinCoord M)
    (ha : IsOdd M a) (hb : IsOdd M b) :
    a * b ∈ (scalarIdeal M).coinvariants := by
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    standardScalarComoduleAlgebra M
  apply (mem_coinvariants_iff_even M (a * b)).2
  apply (SpinMuTwoWeightTwo.mem_coinvariants_iff_even (SpinCoord M) (a * b)).1
  exact SpinMuTwoWeightTwo.odd_mul_odd_even (SpinCoord M) a b ha hb

#print axioms CliffAuto.Representability.SpinMuTwoScalarWeightMultiplication.odd_mul_odd_coinvariant

end CliffAuto.Representability.SpinMuTwoScalarWeightMultiplication
