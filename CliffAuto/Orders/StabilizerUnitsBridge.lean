import CliffAuto.Domains.Stabilizer
import CliffAuto.Orders.ProperUnitsBridge

/-!
# The stabilizer's Clifford units

`defn:CliffordGroup` (auto-tex L1315) defines the Clifford units of an
order as `U(O) ∩ Clf(W,q)^×`. The stabilizer formalization presents them as
a subgroup of ambient algebra units, whereas the order formalization uses
a predicate on algebra elements. These descriptions agree for the rational
weighted Clifford algebra. The comparison with the generated-vector
predicate additionally uses nondegeneracy.
-/

namespace CliffAuto.Orders.StabilizerUnitsBridge

open CliffAuto.Clifford

variable {n : ℕ} (d : Fin n → ℚ)

/-- The stabilizer subgroup and the order predicate describe the same
`O^×` in `defn:CliffordGroup` (auto-tex L1315). No nondegeneracy is needed:
both use the norm/adjoint Clifford-group predicate. -/
theorem stabilizer_iff_cliffordUnits
    (O : Subring (Clf (wSumSq d))) (u : (Clf (wSumSq d))ˣ) :
    u ∈ CliffAuto.Domains.cliffordUnits (wSumSq d) O ↔
      (u : Clf (wSumSq d)) ∈ CliffAuto.Orders.Units.cliffordUnits d O := by
  let q := wSumSq d
  constructor
  · rintro ⟨huO, huInvO, huGroup⟩
    have huOrder : IsUnit (⟨(u : Clf q), huO⟩ : O) := by
      refine ⟨⟨⟨(u : Clf q), huO⟩,
        ⟨((u⁻¹ : (Clf q)ˣ) : Clf q), huInvO⟩, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        exact Units.mul_inv u
      · apply Subtype.ext
        exact Units.inv_mul u
    exact ⟨huO, huOrder, huGroup⟩
  · rintro ⟨huO, huOrder, huGroup⟩
    obtain ⟨v, hv⟩ := huOrder
    have hv_u : ((v : O) : Clf q) = (u : Clf q) := congrArg Subtype.val hv
    have hmul : (u : Clf q) * (((v⁻¹ : Oˣ) : O) : Clf q) = 1 := by
      rw [← hv_u]
      exact congrArg Subtype.val (Units.mul_inv v)
    have hinv : ((u⁻¹ : (Clf q)ˣ) : Clf q) =
        (((v⁻¹ : Oˣ) : O) : Clf q) := by
      calc
        ((u⁻¹ : (Clf q)ˣ) : Clf q) =
            ((u⁻¹ : (Clf q)ˣ) : Clf q) *
              ((u : Clf q) * (((v⁻¹ : Oˣ) : O) : Clf q)) := by rw [hmul, mul_one]
        _ = (((v⁻¹ : Oˣ) : O) : Clf q) := by simp [← mul_assoc]
    exact ⟨huO, hinv ▸ (v⁻¹ : Oˣ).1.property, huGroup⟩

/-- The stabilizer's Clifford-unit subgroup agrees with the generated-vector
unit predicate of `ProperInputs` under nondegeneracy
(`lem:generated-by-clifford-vectors`, auto-tex L1410–1412). -/
theorem stabilizer_iff_proper (hq : (wSumSq d).Nondegenerate)
    (O : Subring (Clf (wSumSq d))) (u : (Clf (wSumSq d))ˣ) :
    u ∈ CliffAuto.Domains.cliffordUnits (wSumSq d) O ↔
      CliffAuto.Orders.ProperInputs.IsCliffordUnit (wSumSq d) O u := by
  exact (stabilizer_iff_cliffordUnits d O u).trans
    (CliffAuto.Orders.ProperUnitsBridge.proper_iff_cliffordUnits d hq u).symm

#print axioms stabilizer_iff_cliffordUnits
#print axioms stabilizer_iff_proper

end CliffAuto.Orders.StabilizerUnitsBridge
