import CliffAuto.CasesSmall.CliffordSL2

/-!
# The case `(-1,-1/ℚ)`: Lipschitz and Hurwitz orders
(`cliff-revised.tex` §`S:hamilton`, l. 6034–6315)

## AI statement

Written by an AI agent (Claude, Anthropic) working for Taylor Dupuy, in an
automated formalization workflow. Not reviewed by a human. The kernel checks
the proofs; the fidelity of the statements to the manuscript has to be
checked by a human.

## Model

The manuscript's `(-1,-1/ℚ) = Clf(ℚ², x² + y²)` with `i₁ = i`, `i₂ = j`,
`ij = k`. With Mathlib's convention `ι(m)^2 = +Q(m)` this is
`CliffordAlgebra (-q) = CliffordAlgebra (CliffordAlgebraQuaternion.Q (-1) (-1))`,
identified by Mathlib with `ℍ[R,-1,0,-1] = ℍ[R]` (`CliffordAlgebraQuaternion.equiv`).
The Lipschitz order `ℤ[i,j]` is `ℍ[ℤ]`; the Hurwitz order `𝒪₃` is modelled
inside `ℍ[ℚ]` by `InO3` (all coordinates in `ℤ`, or all in `ℤ + 1/2`).
-/

namespace CasesSmall.Hamilton

open scoped Quaternion
open Matrix

/-! ### Lipschitz order `ℤ[i,j] = ℍ[ℤ]` -/

namespace Lipschitz

/-- `i`. -/
def qi : ℍ[ℤ] := ⟨0, 1, 0, 0⟩
/-- `j`. -/
def qj : ℍ[ℤ] := ⟨0, 0, 1, 0⟩

/-- `τ_1` (manuscript l. 6276). -/
def τ1 : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![1, 1; 0, 1]
/-- `τ_1^{-1}` (manuscript l. 6280). -/
def τ1inv : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![1, -1; 0, 1]
/-- `γ_3 = [[i,-1],[0,-i]]` as printed (manuscript l. 6284). (Referee S11-01:
not the facet pairing; only the relations are claimed.) -/
def γ3 : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![qi, -1; 0, -qi]
/-- `γ_4 = π_i = diag(i, -i)` (manuscript l. 6288; the relations call it `π_i`,
referee S11-02). -/
def πi : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![qi, 0; 0, -qi]
/-- `γ_5 = [[j,-1],[0,-j]]` as printed (manuscript l. 6293). -/
def γ5 : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![qj, -1; 0, -qj]
/-- `π_j = diag(j, -j)` (manuscript l. 6297). -/
def πj : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![qj, 0; 0, -qj]
/-- `S = [[0,1],[-1,0]]` (manuscript l. 6301). -/
def S : Matrix (Fin 2) (Fin 2) ℍ[ℤ] := !![0, 1; -1, 0]

/-- The seven listed generators satisfy `Δ = 1`, `a^*c, b^*d ∈ V`
(eqn:clifford-algebraic). -/
theorem generators_mem_SL2 :
    IsCliffordSL2 τ1 ∧ IsCliffordSL2 τ1inv ∧ IsCliffordSL2 γ3 ∧ IsCliffordSL2 πi ∧
      IsCliffordSL2 γ5 ∧ IsCliffordSL2 πj ∧ IsCliffordSL2 S := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩ <;> quat_mat [τ1, τ1inv, γ3, πi, γ5, πj, S, qi, qj]

/-- The 18 relations of manuscript l. 6306–6314, each holding in `PSL₂(ℤ[i,j])`
(the referee checked they hold up to `-I`). -/
theorem relations :
    PSLEq (τ1 * γ3 * τ1 * γ3) 1 ∧ PSLEq (τ1 * πi * τ1 * πi) 1 ∧
    PSLEq (τ1 * γ5 * τ1 * γ5) 1 ∧ PSLEq (τ1 * πj * τ1 * πj) 1 ∧
    PSLEq (τ1 * S * τ1 * S * τ1 * S) 1 ∧ PSLEq (τ1inv * γ3 * τ1inv * γ3) 1 ∧
    PSLEq (τ1inv * πi * τ1inv * πi) 1 ∧ PSLEq (τ1inv * γ5 * τ1inv * γ5) 1 ∧
    PSLEq (τ1inv * πj * τ1inv * πj) 1 ∧ PSLEq (τ1inv * S * τ1inv * S * τ1inv * S) 1 ∧
    PSLEq (γ3 * γ5 * γ3 * γ5) 1 ∧ PSLEq (γ3 * πj * γ3 * πj) 1 ∧
    PSLEq (γ3 * S * γ3 * S * γ3 * S) 1 ∧ PSLEq (πi * γ5 * πi * γ5) 1 ∧
    PSLEq (πi * πj * πi * πj) 1 ∧ PSLEq (πi * S * πi * S) 1 ∧
    PSLEq (γ5 * S * γ5 * S * γ5 * S) 1 ∧ PSLEq (πj * S * πj * S) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    quat_mat [τ1, τ1inv, γ3, πi, γ5, πj, S, qi, qj]

/-- Referee S11-02: the switch relations `τ_1 τ_1^{-1} = γ_3² = π_i² = γ_5² =
π_j² = S² = 1` in `PSL₂`, missing from the manuscript's display. -/
theorem switch_relations :
    τ1 * τ1inv = 1 ∧ PSLEq (γ3 ^ 2) 1 ∧ PSLEq (πi ^ 2) 1 ∧ PSLEq (γ5 ^ 2) 1 ∧
      PSLEq (πj ^ 2) 1 ∧ PSLEq (S ^ 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> quat_mat [τ1, τ1inv, γ3, πi, γ5, πj, S, qi, qj]

/-- The Lipschitz unit group is `Q₈ = {±1, ±i, ±j, ±k}` (manuscript l. 6040,
6250). -/
theorem units_eq (x : ℍ[ℤ]) :
    IsUnit x ↔ x ∈ ([⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,-1,0,0⟩,
      ⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,1⟩, ⟨0,0,0,-1⟩] : List ℍ[ℤ]) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have hn : Quaternion.normSq x * Quaternion.normSq y = 1 := by
      rw [← map_mul, hy, map_one]
    have h1 : Quaternion.normSq x = 1 := by
      have h0 := Quaternion.normSq_nonneg (a := x)
      have h0' := Quaternion.normSq_nonneg (a := y)
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with h | h
      · exact h
      · omega
    obtain ⟨a, b, c, d⟩ := x
    rw [Quaternion.normSq_def'] at h1
    try simp only at h1
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg a, sq_nonneg d]
    have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg a]
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      simp_all
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨star x, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> ext <;> simp

end Lipschitz

/-! ### Hurwitz order `𝒪₃ ⊂ ℍ[ℚ]` (manuscript §`S:hurwitz`, l. 6100–6244) -/

namespace Hurwitz

/-- Membership in the Hurwitz order `𝒪₃ = ℤ[i, j, ζ]`: all coordinates are
integers, or all are in `ℤ + 1/2`. -/
def InO3 (x : ℍ[ℚ]) : Prop :=
  ∃ a b c d : ℤ, x = ⟨a, b, c, d⟩ ∨ x = ⟨a + 1/2, b + 1/2, c + 1/2, d + 1/2⟩

/-- `ζ = (1 + i + j + k)/2` (manuscript l. 6040, 6107). -/
def ζ : ℍ[ℚ] := ⟨1/2, 1/2, 1/2, 1/2⟩

/-- `ζ⁶ = 1` and `ζ = (1+i)(1+j)/2` (manuscript l. 6107–6110). -/
theorem ζ_pow_six_and_factor :
    ζ ^ 6 = 1 ∧ ζ = (1/2 : ℚ) • ((⟨1, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨1, 0, 1, 0⟩) := by
  refine ⟨?_, ?_⟩
  · quat_mat [ζ]
  · rw [QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num [ζ]

/-- `ζ` has order exactly `6`. -/
theorem orderOf_ζ : orderOf ζ = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by quat_mat [ζ], ?_⟩
  intro m hm hm0
  interval_cases m <;> quat_mat [ζ]

/-- The 24 Hurwitz units: `±1, ±i, ±j, ±k` and `(±1 ± i ± j ± k)/2`. -/
def unitList : List ℍ[ℚ] :=
  [⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,-1,0,0⟩,
    ⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,1⟩, ⟨0,0,0,-1⟩,
    ⟨1/2,1/2,1/2,1/2⟩, ⟨1/2,1/2,1/2,-1/2⟩, ⟨1/2,1/2,-1/2,1/2⟩, ⟨1/2,1/2,-1/2,-1/2⟩,
    ⟨1/2,-1/2,1/2,1/2⟩, ⟨1/2,-1/2,1/2,-1/2⟩, ⟨1/2,-1/2,-1/2,1/2⟩, ⟨1/2,-1/2,-1/2,-1/2⟩,
    ⟨-1/2,1/2,1/2,1/2⟩, ⟨-1/2,1/2,1/2,-1/2⟩, ⟨-1/2,1/2,-1/2,1/2⟩, ⟨-1/2,1/2,-1/2,-1/2⟩,
    ⟨-1/2,-1/2,1/2,1/2⟩, ⟨-1/2,-1/2,1/2,-1/2⟩, ⟨-1/2,-1/2,-1/2,1/2⟩, ⟨-1/2,-1/2,-1/2,-1/2⟩]

theorem unitList_length : unitList.length = 24 := by
  rfl

theorem unitList_nodup : unitList.Nodup := by
  simp only [unitList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  norm_num [QuaternionAlgebra.mk.injEq]

/-- The reduced norm of `ℍ[ℚ]`. -/
def nrm (x : ℍ[ℚ]) : ℚ := x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2

theorem nrm_mul (x y : ℍ[ℚ]) : nrm (x * y) = nrm x * nrm y := by
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [nrm, QuaternionAlgebra.mk_mul_mk]
  ring

/-- The reduced norm of an element of `𝒪₃` is a nonnegative integer. -/
theorem nrm_of_InO3 {x : ℍ[ℚ]} (hx : InO3 x) : ∃ n : ℤ, 0 ≤ n ∧ nrm x = n := by
  obtain ⟨a, b, c, d, rfl | rfl⟩ := hx
  · exact ⟨a^2 + b^2 + c^2 + d^2, by positivity, by simp [nrm]⟩
  · refine ⟨a^2 + a + b^2 + b + c^2 + c + d^2 + d + 1, ?_, ?_⟩
    · nlinarith [sq_nonneg (2*a+1), sq_nonneg (2*b+1), sq_nonneg (2*c+1), sq_nonneg (2*d+1)]
    · simp only [nrm]; push_cast; ring

set_option maxHeartbeats 2000000 in
/-- Manuscript l. 6105: the Clifford unit group `𝒪₃^×` has order 24; it is the
list `unitList` (of length 24, without repetitions). -/
theorem units_O3 (x : ℍ[ℚ]) : (InO3 x ∧ ∃ y, InO3 y ∧ x * y = 1) ↔ x ∈ unitList := by
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨n, hn0, hn⟩ := nrm_of_InO3 hx
    obtain ⟨m, hm0, hm⟩ := nrm_of_InO3 hy
    have h1 : (n : ℚ) * m = 1 := by
      rw [← hn, ← hm, ← nrm_mul, hxy]; simp [nrm]
    have h1' : n * m = 1 := by exact_mod_cast h1
    have hn1 : n = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1' with h | h
      · exact h
      · omega
    subst hn1
    obtain ⟨a, b, c, d, rfl | rfl⟩ := hx
    · have h2 : a^2 + b^2 + c^2 + d^2 = 1 := by
        have := hn; simp only [nrm] at this; exact_mod_cast this
      have ha : -1 ≤ a ∧ a ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hb : -1 ≤ b ∧ b ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
      have hc : -1 ≤ c ∧ c ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg b, sq_nonneg a, sq_nonneg d]
      have hd : -1 ≤ d ∧ d ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg a]
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
        norm_num at h2 <;> norm_num [unitList, QuaternionAlgebra.mk.injEq]
    · have h2 : a^2 + a + b^2 + b + c^2 + c + d^2 + d = 0 := by
        have := hn; simp only [nrm] at this
        have h3 : ((a^2 + a + b^2 + b + c^2 + c + d^2 + d : ℤ) : ℚ) = 0 := by
          push_cast; linarith
        exact_mod_cast h3
      have ha : -1 ≤ a ∧ a ≤ 0 := by
        constructor <;> nlinarith [sq_nonneg (2*b+1), sq_nonneg (2*c+1), sq_nonneg (2*d+1)]
      have hb : -1 ≤ b ∧ b ≤ 0 := by
        constructor <;> nlinarith [sq_nonneg (2*a+1), sq_nonneg (2*c+1), sq_nonneg (2*d+1)]
      have hc : -1 ≤ c ∧ c ≤ 0 := by
        constructor <;> nlinarith [sq_nonneg (2*b+1), sq_nonneg (2*a+1), sq_nonneg (2*d+1)]
      have hd : -1 ≤ d ∧ d ≤ 0 := by
        constructor <;> nlinarith [sq_nonneg (2*b+1), sq_nonneg (2*c+1), sq_nonneg (2*a+1)]
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
        norm_num [unitList, QuaternionAlgebra.mk.injEq]
  · intro hx
    simp only [unitList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 0, 0, 0, Or.inl (by ext <;> norm_num)⟩, ⟨1,0,0,0⟩, ⟨1, 0, 0, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, 0, 0, 0, Or.inl (by ext <;> norm_num)⟩, ⟨-1,0,0,0⟩, ⟨-1, 0, 0, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 1, 0, 0, Or.inl (by ext <;> norm_num)⟩, ⟨0,-1,0,0⟩, ⟨0, -1, 0, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, -1, 0, 0, Or.inl (by ext <;> norm_num)⟩, ⟨0,1,0,0⟩, ⟨0, 1, 0, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, 1, 0, Or.inl (by ext <;> norm_num)⟩, ⟨0,0,-1,0⟩, ⟨0, 0, -1, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, -1, 0, Or.inl (by ext <;> norm_num)⟩, ⟨0,0,1,0⟩, ⟨0, 0, 1, 0, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, 0, 1, Or.inl (by ext <;> norm_num)⟩, ⟨0,0,0,-1⟩, ⟨0, 0, 0, -1, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, 0, -1, Or.inl (by ext <;> norm_num)⟩, ⟨0,0,0,1⟩, ⟨0, 0, 0, 1, Or.inl (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, 0, 0, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,-1/2,-1/2,-1/2⟩, ⟨0, -1, -1, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, 0, -1, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,-1/2,-1/2,1/2⟩, ⟨0, -1, -1, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, -1, 0, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,-1/2,1/2,-1/2⟩, ⟨0, -1, 0, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, 0, -1, -1, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,-1/2,1/2,1/2⟩, ⟨0, -1, 0, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, -1, 0, 0, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,1/2,-1/2,-1/2⟩, ⟨0, 0, -1, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, -1, 0, -1, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,1/2,-1/2,1/2⟩, ⟨0, 0, -1, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, -1, -1, 0, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,1/2,1/2,-1/2⟩, ⟨0, 0, 0, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0, -1, -1, -1, Or.inr (by ext <;> norm_num)⟩, ⟨1/2,1/2,1/2,1/2⟩, ⟨0, 0, 0, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, 0, 0, 0, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,-1/2,-1/2,-1/2⟩, ⟨-1, -1, -1, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, 0, 0, -1, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,-1/2,-1/2,1/2⟩, ⟨-1, -1, -1, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, 0, -1, 0, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,-1/2,1/2,-1/2⟩, ⟨-1, -1, 0, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, 0, -1, -1, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,-1/2,1/2,1/2⟩, ⟨-1, -1, 0, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, -1, 0, 0, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,1/2,-1/2,-1/2⟩, ⟨-1, 0, -1, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, -1, 0, -1, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,1/2,-1/2,1/2⟩, ⟨-1, 0, -1, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, -1, -1, 0, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,1/2,1/2,-1/2⟩, ⟨-1, 0, 0, -1, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1, -1, -1, -1, Or.inr (by ext <;> norm_num)⟩, ⟨-1/2,1/2,1/2,1/2⟩, ⟨-1, 0, 0, 0, Or.inr (by ext <;> norm_num)⟩,
        by ext <;> norm_num⟩

/-- Referee S11-08: `Vec(𝒪₃) = ℤ³`: a Hurwitz element with zero `k`-part has
integer coordinates. -/
theorem vec_O3 (x : ℍ[ℚ]) (hx : InO3 x) (hv : x.imK = 0) :
    ∃ a b c : ℤ, x = ⟨a, b, c, 0⟩ := by
  obtain ⟨a, b, c, d, rfl | rfl⟩ := hx
  · simp only at hv
    exact ⟨a, b, c, by ext <;> simp [hv]⟩
  · exfalso
    simp only at hv
    have : (2 * d + 1 : ℚ) = 0 := by linarith
    have h' : (2 * d + 1 : ℤ) = 0 := by exact_mod_cast this
    omega

/-- `S = [[0,1],[-1,0]]`, `τ_1`, `τ_i`, `τ_j` (manuscript l. 6242–6244). -/
def S : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![0, 1; -1, 0]
/-- `τ_1`. -/
def τ1 : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![1, 1; 0, 1]
/-- `τ_i`. -/
def τi : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![1, ⟨0, 1, 0, 0⟩; 0, 1]
/-- `τ_j`. -/
def τj : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![1, ⟨0, 0, 1, 0⟩; 0, 1]
/-- `π_i = diag(i, -i)`. -/
def πi : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![⟨0, 1, 0, 0⟩, 0; 0, ⟨0, -1, 0, 0⟩]
/-- `π_j = diag(j, -j)`. -/
def πj : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![⟨0, 0, 1, 0⟩, 0; 0, ⟨0, 0, -1, 0⟩]
/-- `π_ζ = diag(ζ, (ζ^*)^{-1})` with `(ζ^*)^{-1} = (1 - i - j + k)/2`
(referee S11-07; not printed in the manuscript). -/
def πζ : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![ζ, 0; 0, ⟨1/2, -1/2, -1/2, 1/2⟩]

/-- `(1 - i - j + k)/2` is the inverse of `ζ^* = (1 + i + j - k)/2`. -/
theorem rev_ζ_inv : rev ζ * ⟨1/2, -1/2, -1/2, 1/2⟩ = 1 := by
  quat_mat [ζ]

/-- The seven Hurwitz generators of manuscript l. 6242–6244 satisfy
`Δ = 1`, `a^*c, b^*d ∈ V`. -/
theorem generators_mem_SL2 :
    IsCliffordSL2 S ∧ IsCliffordSL2 τ1 ∧ IsCliffordSL2 τi ∧ IsCliffordSL2 τj ∧
      IsCliffordSL2 πζ ∧ IsCliffordSL2 πi ∧ IsCliffordSL2 πj := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩ <;> quat_mat [S, τ1, τi, τj, πζ, πi, πj, ζ]

/-- Referee S11-05 (repairs manuscript l. 6140): `π_ζ` acts on `V_3` by
`x + yi + zj ↦ ζ (x + yi + zj) ζ^* = -y - zi + xj`. -/
theorem πζ_action (x y z : ℚ) : ζ * ⟨x, y, z, 0⟩ * rev ζ = ⟨-y, -z, x, 0⟩ := by
  simp only [ζ, QuaternionAlgebra.mk_mul_mk, rev_mk]
  ext <;> ring

/-- Manuscript l. 6118: `π_i(x+yi+zj) = -x - yi + zj` and
`π_j(x+yi+zj) = -x + yi - zj` (action `v ↦ a v d^{-1}` of `diag(a, d)`, with
`(-i)^{-1} = i`). -/
theorem πi_πj_action (x y z : ℚ) :
    (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨x, y, z, 0⟩ * ⟨0, 1, 0, 0⟩ = ⟨-x, -y, z, 0⟩ ∧
      (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) * ⟨x, y, z, 0⟩ * ⟨0, 0, 1, 0⟩ = ⟨-x, y, -z, 0⟩ := by
  simp only [QuaternionAlgebra.mk_mul_mk]
  constructor <;> ext <;> ring

end Hurwitz

end CasesSmall.Hamilton
