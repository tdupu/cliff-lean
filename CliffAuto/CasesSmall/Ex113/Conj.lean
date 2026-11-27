import CliffAuto.CasesSmall.Ex113.Iso

/-!
# `ex:113`, part 6: Clifford conjugacy classes

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L567–569:

> in Example `ex:113` the `B(-1,-1,-3)_i` for `i = 0,1,2` are one Clifford conjugacy class
> while `A(-1,-1,-3)` is in its own Clifford conjugacy class,

with `def:clifford-conjugacy` (`CliffAuto.Orders.CliffordConjugacy.CliffordConjugate`) and the
explicit conjugations of `sec:1-1-3` (L7199–7200): "the conjugate of `B_j` by `i_j + i_k` is
`B_k`" (with `i₀ = 1`): `(1+i₁)⁻¹ B₀ (1+i₁) = B₁`, `(1+i₂)⁻¹ B₀ (1+i₂) = B₂`,
`(i₁+i₂)⁻¹ B₁ (i₁+i₂) = B₂`. The conjugating elements are Clifford vectors, hence in
`Clf^mon`.

`A` is not Clifford conjugate to any `B_i`: Clifford conjugate orders have isomorphic Clifford
unit groups (`CliffordConjugate.cliffordUnitsEquiv`), and `A^×` has no element of order `12`
while `B_i^×` has one (`Iso.lean`).

This file also transports `|B₀^×| = 24` and `B₀^× ≅ QuaternionGroup 6` to `B₁`, `B₂`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex113

open CliffCases Matrix CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps
open CliffAuto.Orders.CliffordConjugacy

/-- **Clifford conjugacy from lattice checks.** If `x ∈ Clf^mon` is a unit with `Φ x = w`,
`Φ x⁻¹ = w'`, and `w' B_i w ∈ lat B'`, `w B'_i w' ∈ lat B` on basis rows, then
`x⁻¹ O x = O'`. -/
theorem conj_of_check (O O' : Subring K) (B B' D D' : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)
    (hBD : B * D = 1) (hDB : D * B = 1) (hBD' : B' * D' = 1) (hDB' : D' * B' = 1)
    (hO : ∀ x, x ∈ O ↔ Φ x ∈ lat B) (hO' : ∀ x, x ∈ O' ↔ Φ x ∈ lat B')
    (x : Kˣ) (hx : (x : K) ∈ cliffordMonoid q113) (w w' : A) (hw : Φ (x : K) = w)
    (hw' : Φ ((x⁻¹ : Kˣ) : K) = w')
    (c1 : ((List.finRange 8).all fun i => latCheck D' (w' * Cl.mk (B i) * w)) = true)
    (c2 : ((List.finRange 8).all fun i => latCheck D (w * Cl.mk (B' i) * w')) = true) :
    CliffordConjugate q113 O O' := by
  refine ⟨x, hx, ?_⟩
  have hww' : w * w' = 1 := by rw [← hw, ← hw', ← map_mul, Units.mul_inv, map_one]
  have hw'w : w' * w = 1 := by rw [← hw, ← hw', ← map_mul, Units.inv_mul, map_one]
  have L1 : (lat B : AddSubgroup A) ≤ (lat B').comap (sandwich w' w) := by
    refine lat_le_of_rows B _ fun i => ?_
    change w' * Cl.mk (B i) * w ∈ lat B'
    rw [← latCheck_iff B' D' hBD' hDB']
    rw [List.all_eq_true] at c1; exact c1 i (List.mem_finRange i)
  have L2 : (lat B' : AddSubgroup A) ≤ (lat B).comap (sandwich w w') := by
    refine lat_le_of_rows B' _ fun i => ?_
    change w * Cl.mk (B' i) * w' ∈ lat B
    rw [← latCheck_iff B D hBD hDB]
    rw [List.all_eq_true] at c2; exact c2 i (List.mem_finRange i)
  ext y
  rw [mem_map_conjBy_iff, conjBy_apply, inv_inv, hO, hO', map_mul, map_mul, hw, hw']
  constructor
  · intro h
    have h' := L1 h
    change w' * (w * Φ y * w') * w ∈ lat B' at h'
    have e : w' * (w * Φ y * w') * w = Φ y := by
      simp only [← mul_assoc]; rw [hw'w, one_mul, mul_assoc, hw'w, mul_one]
    rwa [e] at h'
  · intro h
    exact L2 h

/-- A unit of `K` given with its inverse. -/
noncomputable def unitOfInv (g h : K) (h1 : g * h = 1) (h2 : h * g = 1) : Kˣ := ⟨g, h, h1, h2⟩

theorem mul_inv_of {g h : K} {v v' : A} (hv : Φ g = v) (hv' : Φ h = v')
    (c : v * v' = 1 ∧ v' * v = 1) : g * h = 1 ∧ h * g = 1 := by
  constructor <;> apply Φ.injective <;> rw [map_mul, hv, hv', map_one]
  exacts [c.1, c.2]

/-- `1 + i₁`, `1 + i₂`, `i₁ + i₂` and their inverses in the model. -/
def w01 : A := Cl.mk ![1, 1, 0, 0, 0, 0, 0, 0]
def w01' : A := Cl.mk ![1/2, -1/2, 0, 0, 0, 0, 0, 0]
def w02 : A := Cl.mk ![1, 0, 1, 0, 0, 0, 0, 0]
def w02' : A := Cl.mk ![1/2, 0, -1/2, 0, 0, 0, 0, 0]
def w12 : A := Cl.mk ![0, 1, 1, 0, 0, 0, 0, 0]
def w12' : A := Cl.mk ![0, -1/2, -1/2, 0, 0, 0, 0, 0]

theorem Φ_x01 : Φ (1 + e 0) = w01 := by rw [map_add, map_one, Φ_e0]; decide +kernel
theorem Φ_y01 : Φ ((1/2 : ℚ) • (1 - e 0)) = w01' := by
  rw [map_smul, map_sub, map_one, Φ_e0]; decide +kernel
theorem Φ_x02 : Φ (1 + e 1) = w02 := by rw [map_add, map_one, Φ_e1]; decide +kernel
theorem Φ_y02 : Φ ((1/2 : ℚ) • (1 - e 1)) = w02' := by
  rw [map_smul, map_sub, map_one, Φ_e1]; decide +kernel
theorem Φ_x12 : Φ (e 0 + e 1) = w12 := by rw [map_add, Φ_e0, Φ_e1]; decide +kernel
theorem Φ_y12 : Φ ((-1/2 : ℚ) • (e 0 + e 1)) = w12' := by
  rw [map_smul, map_add, Φ_e0, Φ_e1]; decide +kernel

/-- The Clifford vector `1 + i₁` as a unit. -/
noncomputable def x01 : Kˣ := unitOfInv _ _ (mul_inv_of Φ_x01 Φ_y01 (by decide +kernel)).1
  (mul_inv_of Φ_x01 Φ_y01 (by decide +kernel)).2
/-- The Clifford vector `1 + i₂` as a unit. -/
noncomputable def x02 : Kˣ := unitOfInv _ _ (mul_inv_of Φ_x02 Φ_y02 (by decide +kernel)).1
  (mul_inv_of Φ_x02 Φ_y02 (by decide +kernel)).2
/-- The Clifford vector `i₁ + i₂` as a unit. -/
noncomputable def x12 : Kˣ := unitOfInv _ _ (mul_inv_of Φ_x12 Φ_y12 (by decide +kernel)).1
  (mul_inv_of Φ_x12 Φ_y12 (by decide +kernel)).2

/-- **`B₀` and `B₁` are Clifford conjugate**: `(1+i₁)⁻¹ B₀ (1+i₁) = B₁` (L7199–7200). -/
theorem conj_B0_B1 : CliffordConjugate q113 B0K B1K :=
  conj_of_check B0K B1K B0B B1B B0D B1D B0_inv.1 B0_inv.2 B1_inv.1 B1_inv.2 mem_B0K mem_B1K x01
    (vec_mem_monoid _ (add_mem (one_mem_Vec _) (e_mem_Vec 0))) w01 w01' Φ_x01 Φ_y01
    (by decide +kernel) (by decide +kernel)

/-- **`B₀` and `B₂` are Clifford conjugate**: `(1+i₂)⁻¹ B₀ (1+i₂) = B₂` (L7199–7200). -/
theorem conj_B0_B2 : CliffordConjugate q113 B0K B2K :=
  conj_of_check B0K B2K B0B B2B B0D B2D B0_inv.1 B0_inv.2 B2_inv.1 B2_inv.2 mem_B0K mem_B2K x02
    (vec_mem_monoid _ (add_mem (one_mem_Vec _) (e_mem_Vec 1))) w02 w02' Φ_x02 Φ_y02
    (by decide +kernel) (by decide +kernel)

/-- **`B₁` and `B₂` are Clifford conjugate**: `(i₁+i₂)⁻¹ B₁ (i₁+i₂) = B₂` (L7199–7200). -/
theorem conj_B1_B2 : CliffordConjugate q113 B1K B2K :=
  conj_of_check B1K B2K B1B B2B B1D B2D B1_inv.1 B1_inv.2 B2_inv.1 B2_inv.2 mem_B1K mem_B2K x12
    (vec_mem_monoid _ (add_mem (e_mem_Vec 0) (e_mem_Vec 1))) w12 w12' Φ_x12 Φ_y12
    (by decide +kernel) (by decide +kernel)

/-! ### Transport to `B₁`, `B₂` -/

/-- `B₁^× ≅ B₀^×`. -/
noncomputable def UB1_equiv_UB0 : UB1 ≃* UB0 := conj_B0_B1.cliffordUnitsEquiv.symm
/-- `B₂^× ≅ B₀^×`. -/
noncomputable def UB2_equiv_UB0 : UB2 ≃* UB0 := conj_B0_B2.cliffordUnitsEquiv.symm

/-- **`|B(-1,-1,-3)₁^×| = 24`** (`ex:113`, L561). -/
theorem card_UB1 : Nat.card UB1 = 24 := by
  rw [← card_UB0]; exact Nat.card_congr UB1_equiv_UB0.toEquiv
/-- **`|B(-1,-1,-3)₂^×| = 24`** (`ex:113`, L561). -/
theorem card_UB2 : Nat.card UB2 = 24 := by
  rw [← card_UB0]; exact Nat.card_congr UB2_equiv_UB0.toEquiv

/-- **`B(-1,-1,-3)₁^×` is the dicyclic group of order `24`** (`ex:113`, L561). -/
noncomputable def UB1_equiv : UB1 ≃* QuaternionGroup 6 := UB1_equiv_UB0.trans UB0_equiv
/-- **`B(-1,-1,-3)₂^×` is the dicyclic group of order `24`** (`ex:113`, L561). -/
noncomputable def UB2_equiv : UB2 ≃* QuaternionGroup 6 := UB2_equiv_UB0.trans UB0_equiv

theorem UB1_order12 : ∃ u : UB1, orderOf u = 12 := by
  obtain ⟨u, hu⟩ := UB0_order12
  exact ⟨UB1_equiv_UB0.symm u, by rw [MulEquiv.orderOf_eq, hu]⟩
theorem UB2_order12 : ∃ u : UB2, orderOf u = 12 := by
  obtain ⟨u, hu⟩ := UB0_order12
  exact ⟨UB2_equiv_UB0.symm u, by rw [MulEquiv.orderOf_eq, hu]⟩

theorem UA_not_iso_UB1 : IsEmpty (UA ≃* UB1) :=
  ⟨fun e => UA_not_iso_UB0.false (e.trans UB1_equiv_UB0)⟩
theorem UA_not_iso_UB2 : IsEmpty (UA ≃* UB2) :=
  ⟨fun e => UA_not_iso_UB0.false (e.trans UB2_equiv_UB0)⟩

/-! ### `A` is in its own Clifford conjugacy class -/

/-- **`A(-1,-1,-3)` is not Clifford conjugate to `B(-1,-1,-3)₀`** (L567–569). -/
theorem not_conj_A_B0 : ¬ CliffordConjugate q113 AK B0K := fun h =>
  UA_not_iso_UB0.false h.cliffordUnitsEquiv
/-- **`A(-1,-1,-3)` is not Clifford conjugate to `B(-1,-1,-3)₁`** (L567–569). -/
theorem not_conj_A_B1 : ¬ CliffordConjugate q113 AK B1K := fun h =>
  UA_not_iso_UB1.false h.cliffordUnitsEquiv
/-- **`A(-1,-1,-3)` is not Clifford conjugate to `B(-1,-1,-3)₂`** (L567–569). -/
theorem not_conj_A_B2 : ¬ CliffordConjugate q113 AK B2K := fun h =>
  UA_not_iso_UB2.false h.cliffordUnitsEquiv

end CliffAuto.CasesSmall.Ex113
