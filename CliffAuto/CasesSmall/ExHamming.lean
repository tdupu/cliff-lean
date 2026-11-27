import CliffAuto.Orders.EuclideanOrders
import CliffAuto.Orders.Clifford

/-!
# The unlabelled `H(8,4)` example after `thm:clifford-euclidean-orders`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
example at L3304–3318 (STATUS row `L3494-example`), the third example after
`thm:clifford-euclidean-orders`, with the lead-in sentence at L3302:

> Let `H(8,4)` be the extended Hamming code. This code is a doubly even code `C = H(8,4)` of
> dimension `4` and length `8`. The associated lattice `Λ_C` is isometric to `√2 E₈`, so it has
> covering radius `√2` (the covering radius of `E₈` is `1`). Similarly, the lattice associated
> to the code of length `9`, obtained from `H(8,4)` by adding `0` to the end of every word, has
> covering radius `√3`. The direct sum of two copies of this code `H(8,4) ⊕ H(8,4)` has length
> `16` and radius `2`. […] There does not exist a doubly even code `C` such that `Λ_C` has
> covering radius less than `2` if `n > 16` as the vector `(1/2,…,1/2)` is at distance greater
> than `2` from all integral vectors. If we require the covering radius to be strictly less
> than `2`, then the bound is `n ≤ 15`, […].

Definitions used: `Λ_C = {x ∈ ℤⁿ : x mod 2 ∈ C}` (L605; `EuclideanOrders.LambdaC`, with
`n = k + 1`), the covering radius `ρ(Λ) = sup_{x ∈ ℝⁿ} min_{λ ∈ Λ} |x - λ|` (L3204;
`EuclideanOrders.rhoLambdaC`, valued in `ℝ≥0∞`), the Hamming weight
`CliffAuto.Orders.Clifford.weight`, and "doubly even" = every codeword has weight divisible by
`4` (`IsDoublyEven`, the convention of `OrderToCode.order_to_code`).

## Statement as formalized (main declaration `ex_hamming`)

1. `H8_finrank : finrank H8 = 4`, `H8_doublyEven : IsDoublyEven H8` (length `8` is the type
   `Fin 8 → ZMod 2`).
2. `rho_H8 : rhoLambdaC H8 = ofReal (√2)`; and `LambdaC_H8_isometric`: the integral map
   `P(x)_{2i} = x_{2i} + x_{2i+1}`, `P(x)_{2i+1} = x_{2i} - x_{2i+1}` satisfies
   `|P x|² = 2 |x|²` and maps `Λ_{H8}` onto `E8x2 = 2·E₈` (`E₈ = D₈ ∪ (D₈ + ½·𝟙)`, the even
   coordinate system); hence `P/√2` is an isometry `Λ_{H8} ≅ √2 E₈`.
3. `rho_H8pad : rhoLambdaC H8pad = ofReal (√3)`.
4. `rho_HH : rhoLambdaC HH = 2`.
5. `no_doublyEven_lt_two`: if `n > 16` then `¬ ρ(Λ_C) < 2` for every doubly even `C` (indeed
   `two_lt_rho`: `2 < ρ(Λ_C)` for every code `C`).
6. `le_fifteen_of_rho_lt_two`: if `ρ(Λ_C) < 2` then `n ≤ 15`.

## Divergences

* `H(8,4)` is taken to be the first-order Reed–Muller code `RM(1,3)`, spanned by
  `11111111, 00001111, 00110011, 01010101` (`g`). This is the `[8,4,4]` extended Hamming code
  up to a permutation of coordinates; the paper cites SPLAG for it and fixes no coordinates.
* "Isometric to `√2 E₈`" is formalized in integral coordinates as item 2 above (no `E₈`
  exists in Mathlib); the covering radius `√2` is proved directly (decoding `E₈ = D₈ ∪ (D₈+h)`
  as in SPLAG Ch. 20, transported along `P`, plus the deep hole `(½,…,½)`), not deduced from
  "`ρ(E₈) = 1`" as a cited fact.
* Items 5 and 6 do not use the doubly-even hypothesis: `ρ(Λ_C)² ≥ n/4` for every code `C`
  (`sqrt_quarter_le_rho`). At `n = 16` the distance from `(½,…,½)` to `ℤ¹⁶` is exactly `2`, so
  the paper's "`n ≤ 15`" in item 6 is exactly what the argument gives.
* Not formalized (non-mathematical or reports): "this order is almost a Clifford-Euclidean
  order since the bound is not strictly less than two" (also the order
  `ℤ[c·I/2 : c ∈ C]` is not constructed), "we know of no examples of such codes with `n > 9`",
  and the reference to Miller's database.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent in Claude Code) on 2026-11-11, working for Taylor Dupuy. The Lean statement is
an AI translation of the manuscript statement; the proof was produced by the agent and is
checked by Lean. No human has reviewed this file yet. Responsibility for the mathematics
remains with the human authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.ExHamming

open CliffAuto.Orders.EuclideanOrders (LambdaC rhoLambdaC)
open CliffAuto.Orders.Clifford (weight)
open Module

/-! ### Codes -/

/-- A binary code is doubly even if every codeword has weight divisible by `4`. -/
def IsDoublyEven {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2)) : Prop :=
  ∀ c ∈ C, 4 ∣ weight c

/-- Integer lifts of the generators `11111111, 00001111, 00110011, 01010101` of `RM(1,3)`. -/
def gZ : Fin 4 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1]]

/-- The generators of `H(8,4) = RM(1,3)` over `𝔽₂`. -/
def g : Fin 4 → Fin 8 → ZMod 2 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1, 0, 1]]

theorem gZ_cast (i : Fin 4) (j : Fin 8) : ((gZ i j : ℤ) : ZMod 2) = g i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The extended Hamming code `H(8,4)`. -/
def H8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) := Submodule.span (ZMod 2) (Set.range g)

theorem g_linearIndependent : LinearIndependent (ZMod 2) g := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h4 := congrFun h 4
  simp [Fin.sum_univ_four, g] at h0 h1 h2 h4
  have e3 : a 3 = 0 := by simpa [h0] using h1
  have e2 : a 2 = 0 := by simpa [h0] using h2
  have e1 : a 1 = 0 := by simpa [h0] using h4
  intro i
  fin_cases i
  exacts [h0, e1, e2, e3]

/-- Item 1: `H(8,4)` has dimension `4`. -/
theorem H8_finrank : finrank (ZMod 2) H8 = 4 := by
  rw [H8, finrank_span_eq_card g_linearIndependent]
  simp

/-- Item 1: `H(8,4)` is doubly even. -/
theorem H8_doublyEven : IsDoublyEven H8 := by
  intro c hc
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hc
  have key : ∀ a0 a1 a2 a3 : ZMod 2,
      4 ∣ weight (a0 • g 0 + a1 • g 1 + a2 • g 2 + a3 • g 3) := by decide
  simpa [Fin.sum_univ_four] using key (a 0) (a 1) (a 2) (a 3)

theorem mem_LambdaC_H8 (x : Fin 8 → ℤ) (a b c d : ℤ)
    (h : ∀ j, (2 : ℤ) ∣ x j - (a * gZ 0 j + b * gZ 1 j + c * gZ 2 j + d * gZ 3 j)) :
    x ∈ LambdaC H8 := by
  have e : (fun j => (x j : ZMod 2)) =
      (a : ZMod 2) • g 0 + (b : ZMod 2) • g 1 + (c : ZMod 2) • g 2 + (d : ZMod 2) • g 3 := by
    funext j
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (a * gZ 0 j + b * gZ 1 j + c * gZ 2 j + d * gZ 3 j) (x j) 2).2 (by exact_mod_cast h j)
    rw [← this]
    push_cast
    simp [gZ_cast]
  show (fun j => (x j : ZMod 2)) ∈ H8
  rw [e]
  have hg : ∀ i, g i ∈ H8 := fun i => Submodule.subset_span ⟨i, rfl⟩
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hg 0)) (Submodule.smul_mem _ _ (hg 1)))
    (Submodule.smul_mem _ _ (hg 2))) (Submodule.smul_mem _ _ (hg 3))

/-! ### `E₈` decoding (`D₈ ∪ (D₈ + h)`) -/

/-- One parity flip at coordinate `k`, towards `t k`. -/
theorem flip {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) (r : ι → ℤ) (k : ι) :
    ∃ d : ι → ℤ, (Even (∑ j, d j) ↔ ¬ Even (∑ j, r j)) ∧
      ∑ j, (t j - d j) ^ 2 = ∑ j, (t j - r j) ^ 2 - (t k - r k) ^ 2 + (1 - |t k - r k|) ^ 2 := by
  set σ : ℤ := if (r k : ℝ) ≤ t k then 1 else -1 with hσ
  refine ⟨fun j => r j + if j = k then σ else 0, ?_, ?_⟩
  · have : ∑ j, (r j + if j = k then σ else 0) = ∑ j, r j + σ := by
      simp [Finset.sum_add_distrib]
    rw [this]
    by_cases h : (r k : ℝ) ≤ t k <;> simp [σ, h, Int.even_add, parity_simps]
  · have hp : ∀ j, (t j - ((r j + if j = k then σ else 0 : ℤ) : ℝ)) ^ 2 =
        (t j - r j) ^ 2 + if j = k then (t k - r k - σ) ^ 2 - (t k - r k) ^ 2 else 0 := by
      intro j
      split_ifs with hj
      · subst hj; push_cast; ring
      · simp
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have : (t k - r k - σ) ^ 2 = (1 - |t k - r k|) ^ 2 := by
      by_cases h : (r k : ℝ) ≤ t k
      · rw [abs_of_nonneg (by linarith)]; simp [σ, h]; ring
      · rw [abs_of_neg (by linarith)]; simp [σ, h]; ring
    rw [this]; ring

/-- `D₈ ∪ (D₈ + h)` covers `ℝ⁸` with squared radius `1`. -/
theorem e8_key (t : Fin 8 → ℝ) :
    (∃ d : Fin 8 → ℤ, Even (∑ j, d j) ∧ ∑ j, (t j - d j) ^ 2 ≤ 1) ∨
    (∃ d : Fin 8 → ℤ, Even (∑ j, d j) ∧ ∑ j, (t j - 1 / 2 - d j) ^ 2 ≤ 1) := by
  set r : Fin 8 → ℤ := fun j => round (t j)
  set s : Fin 8 → ℤ := fun j => round (t j - 1 / 2)
  set a : Fin 8 → ℝ := fun j => |t j - r j|
  set b : Fin 8 → ℝ := fun j => |t j - 1 / 2 - s j|
  have ha : ∀ j, a j ≤ 1 / 2 := fun j => abs_sub_round (t j)
  have hb0 : ∀ j, 0 ≤ b j := fun j => abs_nonneg _
  have ha0 : ∀ j, 0 ≤ a j := fun j => abs_nonneg _
  have hab : ∀ j, b j ≤ 1 / 2 - a j := by
    intro j
    have h1 : -(1 / 2) ≤ t j - r j ∧ t j - r j ≤ 1 / 2 := abs_le.1 (abs_sub_round (t j))
    by_cases h : (r j : ℝ) ≤ t j
    · calc b j ≤ |t j - 1 / 2 - ((r j : ℤ) : ℝ)| := round_le _ _
        _ = 1 / 2 - a j := by
          simp only [a]
          rw [abs_of_nonpos (by linarith : t j - 1 / 2 - r j ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ t j - r j)]
          ring
    · calc b j ≤ |t j - 1 / 2 - ((r j - 1 : ℤ) : ℝ)| := round_le _ _
        _ = 1 / 2 - a j := by
          push_cast
          simp only [a]
          rw [abs_of_nonneg (by linarith : 0 ≤ t j - 1 / 2 - (r j - 1)),
            abs_of_neg (by linarith : t j - r j < 0)]
          ring
  have hA : ∀ j, (t j - r j) ^ 2 = a j ^ 2 := fun j => (sq_abs _).symm
  have hB : ∀ j, (t j - 1 / 2 - s j) ^ 2 = b j ^ 2 := fun j => (sq_abs _).symm
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  set A := ∑ j, (t j - r j) ^ 2
  set B := ∑ j, (t j - 1 / 2 - s j) ^ 2
  have hAB : A + B ≤ 2 := by
    simp only [A, B, hA, hB, ← Finset.sum_add_distrib]
    calc ∑ j, (a j ^ 2 + b j ^ 2) ≤ ∑ _j : Fin 8, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := ha j; have := ha0 j; have := hb0 j; have := hab j
          nlinarith
      _ = 2 := by norm_num
  have hS : ∑ j, a j + ∑ j, b j ≤ 4 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j, (a j + b j) ≤ ∑ _j : Fin 8, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun j _ => by linarith [hab j]
      _ = 4 := by norm_num
  have hA1 : A ≤ (∑ j, a j) / 2 := by
    simp only [A, hA, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => by nlinarith [ha j, ha0 j]
  have hB1 : B ≤ (∑ j, b j) / 2 := by
    simp only [B, hB, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hab j, ha0 j, hb0 j]
  have hA2 : A ≤ a k * ∑ j, a j := by
    simp only [A, hA, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hk j (Finset.mem_univ _), ha0 j]
  have hB2 : B ≤ b l * ∑ j, b j := by
    simp only [B, hB, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hl j (Finset.mem_univ _), hb0 j]
  obtain ⟨dr, hdr, hcr⟩ := flip t r k
  obtain ⟨ds, hds, hcs⟩ := flip (fun j => t j - 1 / 2) s l
  have hcr' : ∑ j, (t j - dr j) ^ 2 = A + 1 - 2 * a k := by
    rw [hcr, hA k]; ring
  have hcs' : ∑ j, (t j - 1 / 2 - ds j) ^ 2 = B + 1 - 2 * b l := by
    rw [hcs, hB l]; ring
  have hak := ha0 k
  have hbl := hb0 l
  by_cases er : Even (∑ j, r j) <;> by_cases es : Even (∑ j, s j)
  · by_cases h : A ≤ 1
    · exact Or.inl ⟨r, er, h⟩
    · exact Or.inr ⟨s, es, by linarith⟩
  · by_cases h : A ≤ 1
    · exact Or.inl ⟨r, er, h⟩
    · refine Or.inr ⟨ds, hds.2 es, ?_⟩
      rw [hcs']; nlinarith
  · by_cases h : B ≤ 1
    · exact Or.inr ⟨s, es, h⟩
    · refine Or.inl ⟨dr, hdr.2 er, ?_⟩
      rw [hcr']; nlinarith
  · by_cases h : ∑ j, a j ≤ 2
    · refine Or.inl ⟨dr, hdr.2 er, ?_⟩
      rw [hcr']; nlinarith
    · refine Or.inr ⟨ds, hds.2 es, ?_⟩
      rw [hcs']; nlinarith

/-- `2·E₈` in the even coordinate system: `E₈ = D₈ ∪ (D₈ + ½·𝟙)`, doubled to be integral
(all coordinates of the same parity, coordinate sum divisible by `4`). -/
def E8x2 : Set (Fin 8 → ℤ) := {z | (∀ j, z j % 2 = z 0 % 2) ∧ (∑ j, z j) % 4 = 0}

/-- The covering radius of `2·E₈` is `≤ 2` (i.e. that of `E₈` is `≤ 1`). -/
theorem e8x2_cover (w : Fin 8 → ℝ) : ∃ z ∈ E8x2, ∑ j, (w j - z j) ^ 2 ≤ 4 := by
  rcases e8_key (fun j => w j / 2) with ⟨d, ⟨m, hm⟩, hc⟩ | ⟨d, ⟨m, hm⟩, hc⟩
  · refine ⟨fun j => 2 * d j, ⟨fun j => show 2 * d j % 2 = 2 * d 0 % 2 by omega, ?_⟩, ?_⟩
    · rw [← Finset.mul_sum, hm]; omega
    · calc ∑ j, (w j - ((2 * d j : ℤ) : ℝ)) ^ 2 = 4 * ∑ j, (w j / 2 - d j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
        _ ≤ 4 := by linarith
  · refine ⟨fun j => 2 * d j + 1,
      ⟨fun j => show (2 * d j + 1) % 2 = (2 * d 0 + 1) % 2 by omega, ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm]; simp; omega
    · calc ∑ j, (w j - ((2 * d j + 1 : ℤ) : ℝ)) ^ 2 = 4 * ∑ j, (w j / 2 - 1 / 2 - d j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
        _ ≤ 4 := by linarith

/-- The pairing map `P(x)_{2i} = x_{2i} + x_{2i+1}`, `P(x)_{2i+1} = x_{2i} - x_{2i+1}`. -/
def P (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3, x 4 + x 5, x 4 - x 5, x 6 + x 7, x 6 - x 7]

/-- Inverse of `P` up to the factor `2`. -/
def Q (z : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, (z 2 + z 3) / 2, (z 2 - z 3) / 2, (z 4 + z 5) / 2,
    (z 4 - z 5) / 2, (z 6 + z 7) / 2, (z 6 - z 7) / 2]

theorem Q_spec {z : Fin 8 → ℤ} (hz : z ∈ E8x2) :
    z 0 = Q z 0 + Q z 1 ∧ z 1 = Q z 0 - Q z 1 ∧ z 2 = Q z 2 + Q z 3 ∧ z 3 = Q z 2 - Q z 3 ∧
    z 4 = Q z 4 + Q z 5 ∧ z 5 = Q z 4 - Q z 5 ∧ z 6 = Q z 6 + Q z 7 ∧ z 7 = Q z 6 - Q z 7 := by
  obtain ⟨hp, -⟩ := hz
  have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6
  have := hp 7
  simp only [Q, Matrix.cons_val]
  omega

theorem P_Q {z : Fin 8 → ℤ} (hz : z ∈ E8x2) : P (Q z) = z := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := Q_spec hz
  funext j; fin_cases j <;> simp [P] <;> omega

theorem mem_aux (x z : Fin 8 → ℤ) (e0 : z 0 = x 0 + x 1) (e1 : z 1 = x 0 - x 1)
    (e2 : z 2 = x 2 + x 3) (e3 : z 3 = x 2 - x 3) (e4 : z 4 = x 4 + x 5) (e5 : z 5 = x 4 - x 5)
    (e6 : z 6 = x 6 + x 7) (e7 : z 7 = x 6 - x 7) (hp : ∀ j, z j % 2 = z 0 % 2)
    (hs : (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7) % 4 = 0) : x ∈ LambdaC H8 := by
  have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6
  have := hp 7
  refine mem_LambdaC_H8 _ (x 0) (x 4 - x 0) (x 2 - x 0) (x 1 - x 0) ?_
  intro j
  fin_cases j <;> simp only [gZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] <;> omega

theorem Q_mem {z : Fin 8 → ℤ} (hz : z ∈ E8x2) : Q z ∈ LambdaC H8 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := Q_spec hz
  obtain ⟨hp, hs⟩ := hz
  simp only [Fin.sum_univ_eight] at hs
  exact mem_aux _ z e0 e1 e2 e3 e4 e5 e6 e7 hp hs

theorem P_mem {x : Fin 8 → ℤ} (hx : x ∈ LambdaC H8) : P x ∈ E8x2 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hx
  have hj : ∀ j, (2 : ℤ) ∣ x j - ((a 0).val * gZ 0 j + (a 1).val * gZ 1 j + (a 2).val * gZ 2 j
      + (a 3).val * gZ 3 j) := by
    intro j
    have := congrFun ha j
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    have key := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a 0).val * gZ 0 j + (a 1).val * gZ 1 j
      + (a 2).val * gZ 2 j + (a 3).val * gZ 3 j) (x j) 2).1 (by
        push_cast
        simp only [gZ_cast, ZMod.natCast_zmod_val]
        exact this)
    exact_mod_cast key
  have h0 := hj 0; have h1 := hj 1; have h2 := hj 2; have h3 := hj 3; have h4 := hj 4
  have h5 := hj 5; have h6 := hj 6; have h7 := hj 7
  simp [gZ] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [P] <;> omega
  · simp only [Fin.sum_univ_eight]; simp [P]; omega

/-- Item 2 (isometry): `|P x|² = 2|x|²` and `P(Λ_{H8}) = 2·E₈`, so `P/√2` is an isometry of
`ℝ⁸` carrying `Λ_{H8}` onto `√2 E₈`. -/
theorem LambdaC_H8_isometric :
    (∀ x : Fin 8 → ℤ, ∑ j, (P x j) ^ 2 = 2 * ∑ j, (x j) ^ 2) ∧ P '' LambdaC H8 = E8x2 := by
  refine ⟨fun x => ?_, ?_⟩
  · simp [Fin.sum_univ_eight, P]; ring
  · ext z
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ P_mem hx, fun hz => ⟨Q z, Q_mem hz, P_Q hz⟩⟩

/-- Every point of `ℝ⁸` is within squared distance `2` of `Λ_{H8}`. -/
theorem H8_cover (y : Fin 8 → ℝ) : ∃ x ∈ LambdaC H8, ∑ j, (y j - x j) ^ 2 ≤ 2 := by
  let w : Fin 8 → ℝ := ![y 0 + y 1, y 0 - y 1, y 2 + y 3, y 2 - y 3, y 4 + y 5, y 4 - y 5,
    y 6 + y 7, y 6 - y 7]
  obtain ⟨z, hz, hc⟩ := e8x2_cover w
  refine ⟨Q z, Q_mem hz, ?_⟩
  have e : ∀ j, (z j : ℝ) = (P (Q z) j : ℤ) := fun j => by rw [P_Q hz]
  simp only [Fin.sum_univ_eight, e] at hc
  simp only [Fin.sum_univ_eight]
  simp [w, P] at hc
  nlinarith [hc]

/-! ### Covering radii -/

theorem rho_eq {k : ℕ} (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) (R : ℝ)
    (y0 : Fin (k + 1) → ℝ)
    (hup : ∀ y : Fin (k + 1) → ℝ, ∃ x ∈ LambdaC C, ∑ j, (y j - ((x j : ℤ) : ℝ)) ^ 2 ≤ R)
    (hlow : ∀ x ∈ LambdaC C, R ≤ ∑ j, (y0 j - ((x j : ℤ) : ℝ)) ^ 2) :
    rhoLambdaC C = ENNReal.ofReal (Real.sqrt R) := by
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le y0 (le_iInf₂ fun x hx => ?_))
  · obtain ⟨x, hx, h⟩ := hup y
    exact (iInf₂_le x hx).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h))
  · exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hlow x hx))

theorem int_mul_pred_nonneg (m : ℤ) : (0 : ℝ) ≤ m * (m - 1) := by
  have : (0 : ℤ) ≤ m * (m - 1) := by rcases le_or_gt m 0 with h | h <;> nlinarith
  exact_mod_cast this

theorem quarter_le (m : ℤ) : (1 / 4 : ℝ) ≤ (1 / 2 - m) ^ 2 := by
  nlinarith [int_mul_pred_nonneg m]

/-- `(½,…,½)` has squared distance `≥ n/4` from every integral vector. -/
theorem quarter_le_sum {n : ℕ} (x : Fin n → ℤ) : (n : ℝ) / 4 ≤ ∑ j, (1 / 2 - ((x j : ℤ) : ℝ)) ^ 2 := by
  calc (n : ℝ) / 4 = ∑ _j : Fin n, (1 / 4 : ℝ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => quarter_le (x j)

/-- Item 2: `ρ(Λ_{H(8,4)}) = √2`. -/
theorem rho_H8 : rhoLambdaC H8 = ENNReal.ofReal (Real.sqrt 2) :=
  rho_eq H8 2 (fun _ => 1 / 2) H8_cover fun x _ => by
    have := quarter_le_sum x; norm_num at this ⊢; linarith

/-- Padding by a final `0`. -/
def padL : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 9 → ZMod 2) where
  toFun c := Fin.snoc (α := fun _ => ZMod 2) c 0
  map_add' c d := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.add_apply, Fin.snoc_last, add_zero]
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
  map_smul' a c := by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero, RingHom.id_apply]
    · simp only [Pi.smul_apply, Fin.snoc_castSucc, RingHom.id_apply]

/-- The length-9 code obtained from `H(8,4)` by adding `0` to the end of every word. -/
def H8pad : Submodule (ZMod 2) (Fin 9 → ZMod 2) := H8.map padL

theorem two_zmod : ((2 : ℤ) : ZMod 2) = 0 := rfl

/-- Item 3: `ρ(Λ_{H8pad}) = √3`. -/
theorem rho_H8pad : rhoLambdaC H8pad = ENNReal.ofReal (Real.sqrt 3) := by
  refine rho_eq H8pad 3 (Fin.snoc (α := fun _ => ℝ) (fun _ => 1 / 2) 1) (fun y => ?_)
    (fun x hx => ?_)
  · obtain ⟨x8, hx8, h8⟩ := H8_cover (fun i => y i.castSucc)
    set m : ℤ := 2 * round (y (Fin.last 8) / 2)
    refine ⟨Fin.snoc (α := fun _ => ℤ) x8 m, ⟨fun i => (x8 i : ZMod 2), hx8, ?_⟩, ?_⟩
    · ext j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [padL, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, m]
        rw [Int.cast_mul, two_zmod, zero_mul]
      · simp [padL]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hr := abs_sub_round (y (Fin.last 8) / 2)
      have : |y (Fin.last 8) - m| ≤ 1 := by
        have : y (Fin.last 8) - (m : ℝ) = 2 * (y (Fin.last 8) / 2 - round (y (Fin.last 8) / 2)) := by
          simp only [m]; push_cast; ring
        rw [this, abs_mul, abs_two]; linarith
      have : (y (Fin.last 8) - m) ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (y (Fin.last 8) - m), sq_abs (y (Fin.last 8) - m)]
      linarith
  · obtain ⟨c, -, he⟩ := hx
    have hl := congrFun he (Fin.last 8)
    simp [padL] at hl
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hl.symm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h8 : 2 ≤ ∑ i : Fin 8, (1 / 2 - ((x i.castSucc : ℤ) : ℝ)) ^ 2 := by
      have := quarter_le_sum (fun i : Fin 8 => x i.castSucc); norm_num at this; linarith
    have hx8 : (x (Fin.last 8) : ℝ) = 2 * m := by
      rw [show Fin.last 8 = 8 from rfl, hm]; push_cast; ring
    have hm' : (1 : ℝ) ≤ (1 - (x (Fin.last 8) : ℝ)) ^ 2 := by
      rw [hx8]; nlinarith [int_mul_pred_nonneg m]
    linarith

/-- Juxtaposition of two words of length `8`. -/
def appL : ((Fin 8 → ZMod 2) × (Fin 8 → ZMod 2)) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Fin.append_left, Fin.append_right]
  map_smul' a p := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Fin.append_left, Fin.append_right,
        RingHom.id_apply]

/-- The direct sum `H(8,4) ⊕ H(8,4)`, of length `16`. -/
def HH : Submodule (ZMod 2) (Fin 16 → ZMod 2) := (H8.prod H8).map appL

/-- Item 4: `ρ(Λ_{H(8,4) ⊕ H(8,4)}) = 2`. -/
theorem rho_HH : rhoLambdaC HH = 2 := by
  have h4 : ENNReal.ofReal (Real.sqrt 4) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp
  rw [← h4]
  refine rho_eq HH 4 (fun _ => 1 / 2) (fun y => ?_) (fun x _ => ?_)
  · obtain ⟨x1, hx1, h1⟩ := H8_cover (fun i => y (Fin.castAdd 8 i))
    obtain ⟨x2, hx2, h2⟩ := H8_cover (fun i => y (Fin.natAdd 8 i))
    refine ⟨Fin.append (m := 8) (n := 8) x1 x2, ⟨(fun i => (x1 i : ZMod 2), fun i => (x2 i : ZMod 2)),
      ⟨hx1, hx2⟩, ?_⟩, ?_⟩
    · ext j; refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) j <;>
        simp only [appL, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]
    · rw [Fin.sum_univ_add (a := 8) (b := 8)]
      simp only [Fin.append_left, Fin.append_right]
      linarith
  · have := quarter_le_sum x; norm_num at this ⊢; linarith

/-! ### Large `n` -/

/-- `ρ(Λ_C) ≥ √(n/4)` for every binary code `C` of length `n = k + 1`. -/
theorem sqrt_quarter_le_rho {k : ℕ} (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) :
    ENNReal.ofReal (Real.sqrt (((k + 1 : ℕ) : ℝ) / 4)) ≤ rhoLambdaC C :=
  le_iSup_of_le (fun _ => 1 / 2) (le_iInf₂ fun x _ =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (quarter_le_sum x)))

/-- For `n = k + 1 > 16`, `ρ(Λ_C) > 2` for every code `C`. -/
theorem two_lt_rho {k : ℕ} (hk : 16 < k + 1) (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) :
    2 < rhoLambdaC C := by
  refine lt_of_lt_of_le ?_ (sqrt_quarter_le_rho C)
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by positivity))]
  rw [Real.lt_sqrt (by norm_num)]
  have : (16 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  linarith

/-- Item 5: there is no doubly even code `C` of length `n > 16` with `ρ(Λ_C) < 2`. -/
theorem no_doublyEven_lt_two {k : ℕ} (hk : 16 < k + 1) :
    ¬ ∃ C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2), IsDoublyEven C ∧ rhoLambdaC C < 2 :=
  fun ⟨C, _, h⟩ => lt_asymm (two_lt_rho hk C) h

/-- Item 6: if `ρ(Λ_C) < 2` then `n ≤ 15`. -/
theorem le_fifteen_of_rho_lt_two {k : ℕ} (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2))
    (h : rhoLambdaC C < 2) : k + 1 ≤ 15 := by
  have h1 := lt_of_le_of_lt (sqrt_quarter_le_rho C) h
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
    Real.sqrt_lt' (by norm_num)] at h1
  have : ((k + 1 : ℕ) : ℝ) < 16 := by linarith
  have : k + 1 < 16 := by exact_mod_cast this
  omega

/-- The example at L3304–3318 (items 1–6 of the module docstring). -/
theorem ex_hamming :
    (finrank (ZMod 2) H8 = 4 ∧ IsDoublyEven H8) ∧
    ((∀ x : Fin 8 → ℤ, ∑ j, (P x j) ^ 2 = 2 * ∑ j, (x j) ^ 2) ∧ P '' LambdaC H8 = E8x2) ∧
    rhoLambdaC H8 = ENNReal.ofReal (Real.sqrt 2) ∧
    rhoLambdaC H8pad = ENNReal.ofReal (Real.sqrt 3) ∧
    rhoLambdaC HH = 2 ∧
    (∀ k : ℕ, 16 < k + 1 →
      ¬ ∃ C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2), IsDoublyEven C ∧ rhoLambdaC C < 2) ∧
    (∀ (k : ℕ) (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)), rhoLambdaC C < 2 → k + 1 ≤ 15) :=
  ⟨⟨H8_finrank, H8_doublyEven⟩, LambdaC_H8_isometric, rho_H8, rho_H8pad, rho_HH,
    fun _ hk => no_doublyEven_lt_two hk, fun _ C h => le_fifteen_of_rho_lt_two C h⟩

end CliffAuto.CasesSmall.ExHamming
