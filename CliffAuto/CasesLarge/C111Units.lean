import CliffAuto.CasesO4.O4FCor
import CliffAuto.CasesO4.Index120

/-!
# Sorry-free replacements for the unit-group statements of `CasesLarge/C111.lean`

NIGHT-QUEUE item 6. `CasesLarge/C111.lean` states with `sorry`:

* `CliffCases.C111.units_O4_card` (C111.lean L328): `(units O4).ncard = 576`;
* `CliffCases.C111.image_units_card` (C111.lean L338): `(piMat '' units O4).ncard = 288`.

Here `units O4` is the set of **ring** units of `𝒪₄` (`CliffCases.units`: `x ∈ 𝒪₄` with a
two-sided inverse in `𝒪₄`), not the Clifford units.

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the description of
`𝒪₄^×` in `sec:maximal-c4` (L6677–6690, "`𝒪₄^×` ... has order `576`"), and L6709–6710 ("`288`
arises as the order of `𝒪₄^×/{±1}`", i.e. of its image under `π`). The manuscript's `𝒪₄^×` is
the group of Clifford units; `units_eq_cliffordUnits` below shows that for `𝒪₄` the ring units
and the Clifford units coincide, so the `C111.lean` statements are faithful.

Main declarations (exactly the `C111.lean` statements):
* `units_eq_cliffordUnits : units O4 = cliffordUnits O4`;
* `units_O4_card' : (units O4).ncard = 576`;
* `image_units_card' : (piMat '' units O4).ncard = 288`.

## Proof

`(-1,-1,-1 / ℚ) ≅ ℍ ⊕ ℍ` through the central idempotents `(1 ± i₁₂₃)/2`. With coordinates
`x = ∑ x_k e_k`, the two components have reduced norms
`P(x) = (x₀+x₇)² + (x₁-x₆)² + (x₂+x₅)² + (x₃-x₄)²` and
`M(x) = (x₀-x₇)² + (x₁+x₆)² + (x₂-x₅)² + (x₃+x₄)²`, which are multiplicative
(`P_mul`, `M_mul`, polynomial identities). On `𝒪₄` both take integer values (`P_int`, `M_int`,
an explicit integer polynomial in the lattice coordinates). If `x y = 1` in `𝒪₄` then
`P(x) P(y) = 1` with `P ≥ 0`, so `P(x) = M(x) = 1`, which gives `x x̄ = 1` (`norm_of_unit`).
Then `x` lies in the list `O4F.unitN` of `576` elements (`mem_unitN`, the argument of
`O4F.cliffordUnit_mem`), each of which passes the kernel check `O4F.goodM`, so `x` is a Clifford
unit (`O4FCor.goodM_spec`). The count `576` is the length of the duplicate-free list `unitN`;
the count `288` is `O4FCor.Uset_ncard` (the image `π(𝒪₄^×)` as real matrices).

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-12, working for Taylor Dupuy. The norm forms `P`, `M` and their
integer expressions in the lattice coordinates were found by the agent with sympy; the Lean
kernel checks everything. No human has reviewed this file.
-/

namespace CliffAuto.CasesLarge.C111Units

open CliffCases Matrix
open CliffAuto.CasesO4.O4F
open CliffAuto.CasesO4.O4FCor (goodM_spec Uset Uset_ncard piR)

local notation "Aq" => CliffCases.C111.A
local notation "O4q" => CliffCases.C111.O4

/-- Coordinates of a product in the model. -/
theorem mul_coord (x y : Aq) (k : Fin 8) :
    (x * y) k = ∑ a : Fin 8, x a * y (CliffAuto.CasesO4.Index120.xtab a k) *
      (CliffAuto.CasesO4.Index120.ctab a k : ℚ) :=
  CliffAuto.CasesO4.Index120.mk_mul_apply x y k

/-- Reduced norm of the first `ℍ`-component. -/
def Pn (x : Aq) : ℚ := (x 0 + x 7) ^ 2 + (x 1 - x 6) ^ 2 + (x 2 + x 5) ^ 2 + (x 3 - x 4) ^ 2

/-- Reduced norm of the second `ℍ`-component. -/
def Mn (x : Aq) : ℚ := (x 0 - x 7) ^ 2 + (x 1 + x 6) ^ 2 + (x 2 - x 5) ^ 2 + (x 3 + x 4) ^ 2

theorem Pn_nonneg (x : Aq) : 0 ≤ Pn x := by unfold Pn; positivity
theorem Mn_nonneg (x : Aq) : 0 ≤ Mn x := by unfold Mn; positivity

theorem Pn_mul (x y : Aq) : Pn (x * y) = Pn x * Pn y := by
  simp only [Pn, mul_coord, Fin.sum_univ_eight]
  simp [CliffAuto.CasesO4.Index120.xtab, CliffAuto.CasesO4.Index120.ctab]
  ring

theorem Mn_mul (x y : Aq) : Mn (x * y) = Mn x * Mn y := by
  simp only [Mn, mul_coord, Fin.sum_univ_eight]
  simp [CliffAuto.CasesO4.Index120.xtab, CliffAuto.CasesO4.Index120.ctab]
  ring

theorem one_coords : (1 : Aq) 0 = 1 ∧ (1 : Aq) 1 = 0 ∧ (1 : Aq) 2 = 0 ∧ (1 : Aq) 3 = 0 ∧
    (1 : Aq) 4 = 0 ∧ (1 : Aq) 5 = 0 ∧ (1 : Aq) 6 = 0 ∧ (1 : Aq) 7 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Pn_one : Pn 1 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := one_coords
  simp only [Pn, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num

theorem Mn_one : Mn 1 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := one_coords
  simp only [Mn, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num

/-- The coordinates of an element of `𝒪₄` in terms of its lattice coordinates. -/
theorem coords_of_mem {x : Aq} (hx : x ∈ O4q) : ∃ z : Fin 8 → ℤ,
    x 0 = z 0 / 4 ∧ x 1 = z 0 / 4 + z 1 / 2 ∧ x 2 = z 0 / 4 + z 2 / 2 ∧
    x 3 = z 0 / 4 + z 3 / 2 ∧ x 4 = z 0 / 4 + z 4 / 2 ∧
    x 5 = 3 * z 0 / 4 + z 2 / 2 + z 3 / 2 + z 4 / 2 + z 5 ∧
    x 6 = z 0 / 4 + z 1 / 2 + z 3 / 2 + z 4 / 2 + z 6 ∧
    x 7 = 3 * z 0 / 4 + z 3 / 2 + z 4 / 2 + z 7 := by
  obtain ⟨z, hz⟩ := (mem_lat_iff_exists CliffCases.C111.O4B x).1 hx
  have hc : ∀ k : Fin 8, x k = vecMul (fun i => (z i : ℚ)) CliffCases.C111.O4B k :=
    fun k => by rw [hz]; rfl
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hc 0; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 1; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 2; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 3; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 4; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 5; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 6; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith
  · have := hc 7; simp [vecMul, dotProduct, Fin.sum_univ_eight, CliffCases.C111.O4B] at this
    linarith

theorem Pn_int {x : Aq} (hx : x ∈ O4q) : ∃ n : ℤ, Pn x = n := by
  obtain ⟨z, c0, c1, c2, c3, c4, c5, c6, c7⟩ := coords_of_mem hx
  refine ⟨2*z 0^2 + 2*z 0*z 2 + 2*z 0*z 3 + 2*z 0*z 4 + 2*z 0*z 5 + 2*z 0*z 7 + z 2^2 +
    z 2*z 3 + z 2*z 4 + 2*z 2*z 5 + z 3^2 + z 3*z 4 + z 3*z 5 + z 3*z 6 + z 3*z 7 + z 4^2 +
    z 4*z 5 + z 4*z 6 + z 4*z 7 + z 5^2 + z 6^2 + z 7^2, ?_⟩
  rw [Pn, c0, c1, c2, c3, c4, c5, c6, c7]; push_cast; ring

theorem Mn_int {x : Aq} (hx : x ∈ O4q) : ∃ n : ℤ, Mn x = n := by
  obtain ⟨z, c0, c1, c2, c3, c4, c5, c6, c7⟩ := coords_of_mem hx
  refine ⟨z 0^2 + z 0*z 1 + 2*z 0*z 3 + 2*z 0*z 4 + z 0*z 5 + z 0*z 6 + z 0*z 7 + z 1^2 +
    z 1*z 3 + z 1*z 4 + 2*z 1*z 6 + z 3^2 + 2*z 3*z 4 + z 3*z 5 + z 3*z 6 + z 3*z 7 + z 4^2 +
    z 4*z 5 + z 4*z 6 + z 4*z 7 + z 5^2 + z 6^2 + z 7^2, ?_⟩
  rw [Mn, c0, c1, c2, c3, c4, c5, c6, c7]; push_cast; ring

/-- A nonnegative integer-valued multiplicative function equals `1` on units. -/
theorem eq_one_of {a b : ℚ} (ha : 0 ≤ a) (hab : a * b = 1) (hai : ∃ n : ℤ, a = n)
    (hbi : ∃ n : ℤ, b = n) : a = 1 := by
  obtain ⟨n, rfl⟩ := hai
  obtain ⟨m, rfl⟩ := hbi
  have h : n * m = 1 := by exact_mod_cast hab
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1
  · rw [h1]; simp
  · exfalso; rw [h1] at ha; norm_num at ha

theorem conj_mul_coords (x : Aq) :
    (x * Cl.conj x) 0 = ∑ k : Fin 8, x k ^ 2 ∧ (x * Cl.conj x) 1 = 0 ∧ (x * Cl.conj x) 2 = 0 ∧
    (x * Cl.conj x) 3 = 0 ∧ (x * Cl.conj x) 4 = 0 ∧ (x * Cl.conj x) 5 = 0 ∧
    (x * Cl.conj x) 6 = 0 ∧
    (x * Cl.conj x) 7 = 2 * (x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4) := by
  rw [CliffAuto.CasesO4.Index120.conj_eq]
  simp only [mul_coord, Fin.sum_univ_eight]
  simp [CliffAuto.CasesO4.Index120.xtab, CliffAuto.CasesO4.Index120.ctab, Cl.mk]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Ring units of `𝒪₄` have norm `1`**: `x ∈ units 𝒪₄ → x x̄ = 1`. -/
theorem norm_of_unit {x : Aq} (hx : x ∈ units O4q) : x * Cl.conj x = 1 := by
  obtain ⟨hx0, y, hy0, hxy, -⟩ := hx
  have hP : Pn x = 1 :=
    eq_one_of (Pn_nonneg x) (by rw [← Pn_mul, hxy, Pn_one]) (Pn_int hx0) (Pn_int hy0)
  have hM : Mn x = 1 :=
    eq_one_of (Mn_nonneg x) (by rw [← Mn_mul, hxy, Mn_one]) (Mn_int hx0) (Mn_int hy0)
  unfold Pn at hP
  unfold Mn at hM
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := conj_mul_coords x
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := one_coords
  rw [Fin.sum_univ_eight] at d0
  funext k
  fin_cases k
  · change (x * Cl.conj x) 0 = (1 : Aq) 0
    rw [d0, o0]; linear_combination (1/2 : ℚ) * hP + (1/2 : ℚ) * hM
  · change (x * Cl.conj x) 1 = (1 : Aq) 1; rw [d1, o1]
  · change (x * Cl.conj x) 2 = (1 : Aq) 2; rw [d2, o2]
  · change (x * Cl.conj x) 3 = (1 : Aq) 3; rw [d3, o3]
  · change (x * Cl.conj x) 4 = (1 : Aq) 4; rw [d4, o4]
  · change (x * Cl.conj x) 5 = (1 : Aq) 5; rw [d5, o5]
  · change (x * Cl.conj x) 6 = (1 : Aq) 6; rw [d6, o6]
  · change (x * Cl.conj x) 7 = (1 : Aq) 7
    rw [d7, o7]; linear_combination (1/2 : ℚ) * hP - (1/2 : ℚ) * hM

/-- The argument of `O4F.cliffordUnit_mem`, from `x x̄ = x̄ x = 1` only. -/
theorem mem_unitN {u : Aq} (hu0 : u ∈ O4q) (hq : u * Cl.conj u = 1) (h2 : Cl.conj u * u = 1) :
    ∃ n ∈ unitN, u = mk4 (mvec n) := by
  have hc0 : Cl.conj u ∈ O4q := conj_mem hu0
  have hqs : (1 : ℚ) = ∑ k, u k * u k := by rw [← scalar_coord, hq]; rfl
  obtain ⟨n, rfl⟩ := O4_mk4 hu0
  have hS : (sum8 fun k => mvec n k * mvec n k) = 16 := by
    have h' : ∑ k, ((mvec n k : ℚ) / 4) * ((mvec n k : ℚ) / 4) = 1 := hqs.symm
    have : ((sum8 fun k => mvec n k * mvec n k : ℤ) : ℚ) = 16 := by
      rw [sum8_eq]; push_cast
      have e : ∑ k, (mvec n k : ℚ) * mvec n k =
          16 * ∑ k, ((mvec n k : ℚ) / 4) * ((mvec n k : ℚ) / 4) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, h', mul_one]
    exact_mod_cast this
  refine ⟨n, List.mem_filter.2 ⟨mem_enumN (by rw [← sum8_eq, hS]), ?_⟩, rfl⟩
  rw [conj_mk4, mk4_mul] at hq
  rw [conj_mk4, mk4_mul] at h2
  rw [conj_mk4, mem_O4_mk4] at hc0
  simp only [good, Bool.and_eq_true, beq_iff_eq, beq8_iff, all8_iff]
  exact ⟨⟨⟨hS, mk4_eq_one_iff hq⟩, mk4_eq_one_iff h2⟩, fun i => Int.emod_eq_zero_of_dvd (hc0 i)⟩

/-- Every element of `unitN` passes the full Clifford-unit check `goodM`. -/
theorem unitN_goodM_all : (unitN.all fun n => goodM (mvec n)) = true := by decide +kernel

theorem unitN_goodM : ∀ n ∈ unitN, goodM (mvec n) = true :=
  fun n hn => List.all_eq_true.1 unitN_goodM_all n hn

/-- An integer key on lattice coordinates (used only to check duplicate-freeness fast). -/
def key (n : Fin 8 → ℤ) : ℤ :=
  ((((((n 0 * 101 + n 1) * 101 + n 2) * 101 + n 3) * 101 + n 4) * 101 + n 5) * 101 + n 6) * 101 +
    n 7

theorem unitN_key_nodup : (unitN.map key).Nodup := by decide +kernel

theorem unitN_nodup : unitN.Nodup := List.Nodup.of_map key unitN_key_nodup

/-- **Ring units of `𝒪₄` are Clifford units.** -/
theorem units_eq_cliffordUnits : units O4q = cliffordUnits O4q := by
  ext x
  refine ⟨fun hx => ?_, fun hx => hx.1⟩
  have h1 := norm_of_unit hx
  have hx0 := hx.1
  obtain ⟨-, y, -, hxy, hyx⟩ := hx
  have hy : y = Cl.conj x := by
    calc y = y * (x * Cl.conj x) := by rw [h1, Cl.mul_one]
      _ = y * x * Cl.conj x := assoc _ _ _
      _ = Cl.conj x := by rw [hyx, Cl.one_mul]
  have h2 : Cl.conj x * x = 1 := by rw [← hy, hyx]
  obtain ⟨n, hn, rfl⟩ := mem_unitN hx0 h1 h2
  exact (goodM_spec (unitN_goodM n hn)).1

theorem mk4_mvec_inj : Function.Injective (fun n => mk4 (mvec n)) := by
  intro n n' h
  have e : ∀ k, mvec n k = mvec n' k := by
    intro k
    have := congrFun (show mk4 (mvec n) = mk4 (mvec n') from h) k
    simp only [mk4, Cl.mk] at this
    have : (mvec n k : ℚ) = mvec n' k := by linarith
    exact_mod_cast this
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp [mvec] at e0 e1 e2 e3 e4 e5 e6 e7
  funext k
  fin_cases k <;> simp <;> omega

theorem cliffordUnits_eq_image :
    cliffordUnits O4q = (fun n => mk4 (mvec n)) '' {n | n ∈ unitN} := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := cliffordUnit_mem hx
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact (goodM_spec (unitN_goodM n hn)).1

/-- **`units_O4_card`** (C111.lean L328; auto tex L6677–6690): `|𝒪₄^×| = 576`, for the ring
units of `𝒪₄` (which are its Clifford units, `units_eq_cliffordUnits`). -/
theorem units_O4_card' : (units O4q).ncard = 576 := by
  rw [units_eq_cliffordUnits, cliffordUnits_eq_image,
    Set.ncard_image_of_injective _ mk4_mvec_inj]
  have : {n | n ∈ unitN} = (unitN.toFinset : Set (Fin 8 → ℤ)) := by ext; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup unitN_nodup, unitN_length]

/-- **`image_units_card`** (C111.lean L338; auto tex L6709–6710): the image
`U = π(𝒪₄^×)` of `u ↦ (x ↦ u x u*)` on `V₄` has `288` elements. -/
theorem image_units_card' : (CliffCases.C111.piMat '' units O4q).ncard = 288 := by
  rw [units_eq_cliffordUnits, ← Uset_ncard, Uset]
  have : piR = (fun M : Matrix (Fin 4) (Fin 4) ℚ => M.map (fun q : ℚ => (q : ℝ))) ∘
      CliffCases.C111.piMat := by
    funext u; ext r c; rfl
  rw [this, Set.image_comp,
    Set.ncard_image_of_injective _ (Matrix.map_injective Rat.cast_injective)]

end CliffAuto.CasesLarge.C111Units

