import CliffAuto.CasesO5.NotInvariant

/-!
# Unlabelled example at auto tex L579–604, item (4): six maximal orders of `ℚ[i₁,…,i₄]`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the example at
L579–604, item (4) (L595–602). See `CliffAuto/CasesSmall/Ex579.lean` for the statement as a
whole and the divergences.

Model: the rational blade model `A = CliffCases.Cl 4 (fun _ => -1)` of
`(-1,-1,-1,-1 / ℚ) ⊂ ℂ₅` and the orders `𝒪_{5,0} = O50`, `𝒪_{5,!} = O5b` of
`CliffAuto/CasesO5/NotInvariant.lean` (maximality there: `maximal_O50`, `maximal_O5b`).
Orders are `CliffCases.IsOrder` (finitely generated additive subgroup, containing `1`, closed
under products), as in that file. `E k` is `i_k` (`E 0 = i₀ = 1`).

## Content

* `O5k k = w_k⁻¹ 𝒪_{5,0} w_k` for the Clifford vectors `w_0 = 1`, `w_k = 1 + i_k` (`k ≥ 1`);
  `O5k 0 = 𝒪_{5,0}`. All are maximal orders containing the Clifford order `ℤ[i₁,…,i₄]`, and
  any two are Clifford conjugate (`CliffConj`, conjugator `w_a⁻¹ w_b`, a product of two Clifford
  vectors).
* (in `Ex579/O5Vec.lean`) `Vec(O5k k) = span_ℤ{i₀,…,i₄, s_k}` with `s_k = (i₀+…^i_k…+i₄)/2`, and
  `Vec(𝒪_{5,!}) = span_ℤ{i₀,…,i₄}` (the cubic lattice). Proof: integral functionals
  `μ` (integer vectors found with exact arithmetic in Python), checked integral on a basis of
  each order by the kernel, restricted to `V` give the dual basis of the claimed lattice.
* (in `Ex579/O5Vec.lean`) The six orders are pairwise distinct (`s_k ∈ O5k k`, `s_k ∉ O5k l` for `l ≠ k`,
  `s_k ∉ 𝒪_{5,!}`), and each codeword `c_k = 1…0…1` (zero at `k`) has weight `4`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. The conjugators and the
functionals `μ` were found with exact rational arithmetic in Python; the kernel re-checks every
fact used. Statements and proofs are AI-generated; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex579.O5

open CliffCases Matrix
open CliffAuto.CasesO5.NotInvariant (A E vi O50 O50B O50D O50_inv O5b O5bB O5bD O5b_inv
  orders Λ₀ Λ₀_le maximal_O50 maximal_O5b vec_expand isVec_E isVec_sum vecSub vecSub_mem)

/-! ### Conjugation of orders in the model -/

theorem sandwich_apply (u' u x : A) : sandwich u' u x = u' * x * u := rfl

theorem mem_map_iff {u u' : A} (h1 : u * u' = 1) (h2 : u' * u = 1) (L : AddSubgroup A) (y : A) :
    y ∈ L.map (sandwich u' u) ↔ u * y * u' ∈ L := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [sandwich_apply, show u * (u' * x * u) * u' = (u * u') * x * (u * u') by noncomm_ring,
      h1, one_mul, mul_one]
    exact hx
  · intro hy
    refine ⟨u * y * u', hy, ?_⟩
    rw [sandwich_apply, show u' * (u * y * u') * u = (u' * u) * y * (u' * u) by noncomm_ring,
      h2, one_mul, mul_one]

theorem isOrder_map {u u' : A} (h1 : u * u' = 1) (h2 : u' * u = 1) {L : AddSubgroup A}
    (hL : IsOrder L) : IsOrder (L.map (sandwich u' u)) := by
  obtain ⟨n, w, hw⟩ := hL.fg
  refine ⟨⟨n, fun i => sandwich u' u (w i), ?_⟩, ?_, ?_⟩
  · rw [hw, AddMonoidHom.map_closure, ← Set.range_comp]; rfl
  · exact ⟨1, hL.one_mem, by rw [sandwich_apply, mul_one, h2]⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, hL.mul_mem _ _ ha hb, ?_⟩
    change u' * (a * b) * u = u' * a * u * (u' * b * u)
    rw [show u' * a * u * (u' * b * u) = u' * a * (u * u') * b * u by noncomm_ring, h1,
      mul_one, mul_assoc u' a b]

theorem map_map_sandwich (L : AddSubgroup A) (a a' b b' : A) :
    (L.map (sandwich a' a)).map (sandwich b' b) = L.map (sandwich (b' * a') (a * b)) := by
  rw [AddSubgroup.map_map]
  congr 1
  ext x
  change b' * (a' * x * a) * b = b' * a' * x * (a * b)
  noncomm_ring

theorem maximal_map {u u' : A} (h1 : u * u' = 1) (h2 : u' * u = 1) {L : AddSubgroup A}
    (hL : IsMaximalOrder L) : IsMaximalOrder (L.map (sandwich u' u)) := by
  refine ⟨isOrder_map h1 h2 hL.1, fun L' hL' hle => ?_⟩
  have hle' : L ≤ L'.map (sandwich u u') := by
    intro x hx
    rw [mem_map_iff h2 h1]
    apply hle
    rw [mem_map_iff h1 h2]
    rw [show u * (u' * x * u) * u' = (u * u') * x * (u * u') by noncomm_ring, h1, one_mul,
      mul_one]
    exact hx
  have heq := hL.2 _ (isOrder_map h2 h1 hL') hle'
  ext y
  rw [mem_map_iff h1 h2, ← heq, mem_map_iff h2 h1]
  rw [show u' * (u * y * u') * u = (u' * u) * y * (u' * u) by noncomm_ring, h2, one_mul, mul_one]

/-! ### The orders `𝒪_{5,k}` -/

/-- The conjugating Clifford vector `w_k`: `w_0 = 1`, `w_k = 1 + i_k`. -/
def wq (k : Fin 5) : A := if k = 0 then E 0 else E 0 + E k
/-- Its inverse `w_k⁻¹ = (1 - i_k)/2`. -/
def wq' (k : Fin 5) : A := if k = 0 then E 0 else (1/2 : ℚ) • (E 0 - E k)

theorem wq_inv : ∀ k, wq k * wq' k = 1 ∧ wq' k * wq k = 1 := by decide +kernel

theorem wq_vec (k : Fin 5) : Cl.IsVec (wq k) ∧ Cl.IsVec (wq' k) := by
  unfold wq wq'
  split_ifs
  · exact ⟨isVec_E 0, isVec_E 0⟩
  · refine ⟨(vecSub_mem _).1 (vecSub.add_mem (isVec_E 0) (isVec_E k)), (vecSub_mem _).1
      (vecSub.smul_mem _ (vecSub.sub_mem (isVec_E 0) (isVec_E k)))⟩

/-- `𝒪_{5,k} = w_k⁻¹ 𝒪_{5,0} w_k`. -/
def O5k (k : Fin 5) : AddSubgroup A := O50.map (sandwich (wq' k) (wq k))

theorem O5_zero : O5k 0 = O50 := by
  ext y
  rw [O5k, mem_map_iff (wq_inv 0).1 (wq_inv 0).2]
  have : wq 0 = 1 := by decide +kernel
  have h' : wq' 0 = 1 := by decide +kernel
  rw [this, h', one_mul, mul_one]

theorem mem_O5_iff (k : Fin 5) (y : A) : y ∈ O5k k ↔ latCheck O50D (wq k * y * wq' k) = true := by
  rw [O5k, mem_map_iff (wq_inv k).1 (wq_inv k).2, latCheck_iff O50B O50D O50_inv.1 O50_inv.2]; rfl

theorem O5_maximal (k : Fin 5) : IsMaximalOrder (O5k k) :=
  maximal_map (wq_inv k).1 (wq_inv k).2 maximal_O50

theorem Λ₀_rows0 : ∀ r : Fin (2 ^ 4),
    latCheck O50D (wq 0 * Cl.mk ((1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) r) * wq' 0) = true := by
  decide +kernel

theorem Λ₀_rows1 : ∀ r : Fin (2 ^ 4),
    latCheck O50D (wq 1 * Cl.mk ((1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) r) * wq' 1) = true := by
  decide +kernel

theorem Λ₀_rows2 : ∀ r : Fin (2 ^ 4),
    latCheck O50D (wq 2 * Cl.mk ((1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) r) * wq' 2) = true := by
  decide +kernel

theorem Λ₀_rows3 : ∀ r : Fin (2 ^ 4),
    latCheck O50D (wq 3 * Cl.mk ((1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) r) * wq' 3) = true := by
  decide +kernel

theorem Λ₀_rows4 : ∀ r : Fin (2 ^ 4),
    latCheck O50D (wq 4 * Cl.mk ((1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) r) * wq' 4) = true := by
  decide +kernel

theorem Λ₀_le_O5 (k : Fin 5) : Λ₀ ≤ O5k k := by
  refine lat_le_of_rows _ _ fun r => ?_
  rw [mem_O5_iff]
  fin_cases k
  · exact Λ₀_rows0 r
  · exact Λ₀_rows1 r
  · exact Λ₀_rows2 r
  · exact Λ₀_rows3 r
  · exact Λ₀_rows4 r

/-- Rows of `𝒪_{5,1}`: `w_1⁻¹ (row a of O50B) w_1`. -/
def B5_1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, 0, 1/4, 0, 1/4, 0, 1/4, 0, 1/4, 0, 3/4, 0, 1/4, 0, 3/4, 0;
    0, 1/4, 0, -1/4, 0, -1/4, 0, 1/4, 0, -1/4, 0, 3/4, 0, 1/4, 0, -3/4;
    0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 0, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 0, -1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 1/2, 0, 1/2, 0, -1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 0, 1/2, 0, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- Rows of `𝒪_{5,2}`: `w_2⁻¹ (row a of O50B) w_2`. -/
def B5_2 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, -1/4, 0, 0, 1/4, 1/4, 0, 0, 3/4, 1/4, 0, 0, 1/4, -3/4, 0, 0;
    0, 0, 1/4, 1/4, 0, 0, -1/4, 1/4, 0, 0, -1/4, 3/4, 0, 0, 3/4, 1/4;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2;
    0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 1/2, -1/2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 1/2, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 1/2, -1/2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]

/-- Rows of `𝒪_{5,3}`: `w_3⁻¹ (row a of O50B) w_3`. -/
def B5_3 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, -1/4, -1/4, 1/4, 0, 0, 0, 0, 1/4, 1/4, 3/4, 3/4, 0, 0, 0, 0;
    0, 0, 0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0, 0, 0, -1/4, 1/4, 3/4, -3/4;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2;
    0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0;
    0, 0, -1/2, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 1/2, -1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 1/2, 1/2, -1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- Rows of `𝒪_{5,4}`: `w_4⁻¹ (row a of O50B) w_4`. -/
def B5_4 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, -1/4, -3/4, 1/4, -1/4, 1/4, 1/4, -3/4, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1/4, 1/4, 1/4, 3/4, 1/4, 1/4, 3/4, 1/4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 0;
    0, 0, -1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1/2, 0, -1/2, 0, 1/2, -1/2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, -1/2, -1/2, 0, -1/2, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Rows of `𝒪_{5,k}`. -/
def B5 (k : Fin 5) : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ := ![O50B, B5_1, B5_2, B5_3, B5_4] k

theorem rows_eq0 : ∀ a, wq' 0 * Cl.mk (O50B a) * wq 0 = (Cl.mk (B5 0 a) : A) := by decide +kernel
theorem rows_eq1 : ∀ a, wq' 1 * Cl.mk (O50B a) * wq 1 = (Cl.mk (B5 1 a) : A) := by decide +kernel
theorem rows_eq2 : ∀ a, wq' 2 * Cl.mk (O50B a) * wq 2 = (Cl.mk (B5 2 a) : A) := by decide +kernel
theorem rows_eq3 : ∀ a, wq' 3 * Cl.mk (O50B a) * wq 3 = (Cl.mk (B5 3 a) : A) := by decide +kernel
theorem rows_eq4 : ∀ a, wq' 4 * Cl.mk (O50B a) * wq 4 = (Cl.mk (B5 4 a) : A) := by decide +kernel

theorem rows_eq (k : Fin 5) (a : Fin (2 ^ 4)) :
    wq' k * Cl.mk (O50B a) * wq k = (Cl.mk (B5 k a) : A) := by
  fin_cases k
  · exact rows_eq0 a
  · exact rows_eq1 a
  · exact rows_eq2 a
  · exact rows_eq3 a
  · exact rows_eq4 a

/-- `𝒪_{5,k}` is the lattice with basis `B5 k`. -/
theorem O5k_eq_lat (k : Fin 5) : O5k k = lat (B5 k) := by
  have h : (⇑(sandwich (wq' k) (wq k)) ∘ fun i => (Cl.mk (O50B i) : A)) =
      fun i => Cl.mk (B5 k i) := funext (rows_eq k)
  rw [O5k, O50, lat, lat, AddMonoidHom.map_closure, ← Set.range_comp, h]

/-! ### Clifford conjugacy in the model -/

/-- `x` is a product of Clifford vectors (an element of the Clifford monoid). -/
def IsVecProd (x : A) : Prop := ∃ l : List A, (∀ v ∈ l, Cl.IsVec v) ∧ x = l.prod

/-- `def:clifford-conjugacy` in the model: `x⁻¹ O x = O'` for an invertible product `x` of
Clifford vectors. -/
def CliffConj (O O' : AddSubgroup A) : Prop :=
  ∃ x x' : A, x * x' = 1 ∧ x' * x = 1 ∧ IsVecProd x ∧ O' = O.map (sandwich x' x)

theorem O5_cliffConj (a b : Fin 5) : CliffConj (O5k a) (O5k b) := by
  obtain ⟨ha1, ha2⟩ := wq_inv a
  obtain ⟨hb1, hb2⟩ := wq_inv b
  refine ⟨wq' a * wq b, wq' b * wq a, ?_, ?_, ⟨[wq' a, wq b], ?_, by simp⟩, ?_⟩
  · rw [show wq' a * wq b * (wq' b * wq a) = wq' a * (wq b * wq' b) * wq a by noncomm_ring, hb1,
      mul_one, ha2]
  · rw [show wq' b * wq a * (wq' a * wq b) = wq' b * (wq a * wq' a) * wq b by noncomm_ring, ha1,
      mul_one, hb2]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (wq_vec a).2
    · exact (wq_vec b).1
  · rw [O5k, O5k, map_map_sandwich]
    congr 2
    · rw [show wq' b * wq a * wq' a = wq' b * (wq a * wq' a) by noncomm_ring, ha1, mul_one]
    · rw [show wq a * (wq' a * wq b) = (wq a * wq' a) * wq b by noncomm_ring, ha1, one_mul]

end CliffAuto.CasesSmall.Ex579.O5
