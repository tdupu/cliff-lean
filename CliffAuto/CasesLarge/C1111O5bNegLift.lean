import CliffAuto.CasesLarge.C1111O5bBitCode

/-!
# Scalar-negative lifts of oddball Clifford units

For the 1920-unit count in the proof of `rem:not-invariant` (auto tex
L7437–7438), the action-code fiber theorem gives at most two lifts.
The scalar `-1` belongs to the concrete Clifford-unit subgroup, and
multiplying by it produces the distinct negative lift. Counting the
finite action image remains a separate obligation.
-/

namespace CliffAuto.CasesLarge.C1111O5bNegLift

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

private theorem neg_one_val : ((-1 : Aˣ) : A) = -(1 : A) := Units.coe_neg_one

private theorem neg_one_rev : Cl.rev (-(1 : A)) = -(1 : A) := by decide +kernel

private theorem neg_one_conj : Cl.conj (-(1 : A)) = -(1 : A) := by decide +kernel

/-- Scalar `-1` is a Clifford unit of the displayed oddball order. -/
theorem neg_one_mem : (-1 : Aˣ) ∈ CU O5b orders.2 := by
  refine ⟨?_, ?_, ⟨1, ?_⟩, ?_⟩
  · rw [neg_one_val]
    exact O5b.neg_mem orders.2.one_mem
  · rw [show (-1 : Aˣ)⁻¹ = -1 by simp, neg_one_val]
    exact O5b.neg_mem orders.2.one_mem
  · rw [neg_one_val, neg_one_conj]
    simp
  · intro x hx
    rw [neg_one_val, neg_one_rev]
    convert hx using 1 <;> noncomm_ring

/-- Scalar `-1`, as an element of the oddball Clifford-unit subgroup. -/
def negOne : U := ⟨-1, neg_one_mem⟩

/-- Multiplication by scalar `-1` negates the underlying algebra element. -/
theorem negOne_mul_val (u : U) :
    (((negOne * u : U) : Aˣ) : A) = -((u : Aˣ) : A) := by
  change (((-1 : Aˣ) * (u : Aˣ) : Aˣ) : A) = _
  rw [Units.val_mul, Units.coe_neg_one, neg_one_mul]

/-- The scalar-negative lift is different from the original unit. -/
theorem negOne_mul_ne (u : U) : negOne * u ≠ u := by
  intro h
  have hval := congrArg (fun w : U => (((w : Aˣ) : A))) h
  rw [negOne_mul_val] at hval
  have hz : ((u : Aˣ) : A) = 0 := by
    funext j
    have hj := congrFun hval j
    change -(((u : Aˣ) : A) j) = (((u : Aˣ) : A) j) at hj
    change (((u : Aˣ) : A) j) = 0
    linarith
  exact (Units.ne_zero (u : Aˣ)) hz

#print axioms CliffAuto.CasesLarge.C1111O5bNegLift.neg_one_mem
#print axioms CliffAuto.CasesLarge.C1111O5bNegLift.negOne_mul_val
#print axioms CliffAuto.CasesLarge.C1111O5bNegLift.negOne_mul_ne

end CliffAuto.CasesLarge.C1111O5bNegLift
