import CliffAuto.Orders.ProperInputs
import CliffAuto.Orders.UnitsBridge

/-!
# Two encodings of Clifford units of an order

The manuscript defines `S^× = U(S) ∩ Clf(W,q)^×` in
`defn:CliffordGroup` at auto-tex L1315. `ProperInputs.IsCliffordUnit`
expresses this using an ambient unit and its inverse in the subring;
`Units.cliffordUnits` expresses it using a unit of the subring and
Clifford-group membership. The comparison below is for the weighted
rational quadratic form and assumes its nondegeneracy so that
`lem:generated-by-clifford-vectors` (L1410) identifies the generated
vector group with the norm/adjoint Clifford group.
-/

namespace CliffAuto.Orders.ProperUnitsBridge

open CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Orders.ProperInputs CliffAuto.Orders.Units
open CliffAuto.Clifford.Generation

variable {n : ℕ} (d : Fin n → ℚ)

/-- The two descriptions of `S^×` (auto-tex L1315) agree when the
weighted quadratic form is nondegenerate. -/
theorem proper_iff_cliffordUnits (hq : (wSumSq d).Nondegenerate)
    {O : Subring (Clf (wSumSq d))} (u : (Clf (wSumSq d))ˣ) :
    IsCliffordUnit (wSumSq d) O u ↔
      (u : Clf (wSumSq d)) ∈ cliffordUnits d O := by
  let q := wSumSq d
  have heq := generated_by_clifford_vectors q (by norm_num : (2 : ℚ) ≠ 0) hq
  constructor
  · rintro ⟨huGen, huO, huInvO⟩
    have huGroup : (u : Clf q) ∈ cliffordGroup q := by
      have hu' : u ∈ {v : (Clf q)ˣ | (v : Clf q) ∈ cliffordGroup q} := by
        rw [heq]
        exact huGen
      exact hu'
    have huOrder : IsUnit (⟨(u : Clf q), huO⟩ : O) := by
      refine ⟨⟨⟨(u : Clf q), huO⟩, ⟨((u⁻¹ : (Clf q)ˣ) : Clf q), huInvO⟩,
        ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        exact Units.mul_inv u
      · apply Subtype.ext
        exact Units.inv_mul u
    exact ⟨huO, huOrder, huGroup⟩
  · rintro ⟨huO, huOrder, huGroup⟩
    have huGen : u ∈ vecGroup q := by
      have hu' : u ∈ {v : (Clf q)ˣ | (v : Clf q) ∈ cliffordGroup q} := huGroup
      rw [heq] at hu'
      exact hu'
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
    exact ⟨huGen, huO, hinv ▸ (v⁻¹ : Oˣ).1.property⟩

#print axioms proper_iff_cliffordUnits

end CliffAuto.Orders.ProperUnitsBridge
