import CliffAuto.CasesSmall.Ex113.Maximal

/-!
# `ex:113`, part 4: the Clifford unit groups have order `24`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:113` (L561:
"`|A(-1,-1,-3)^×| = |B(-1,-1,-3)_i^×| = 24` for `i = 0,1,2`"). The groups are the Clifford
units `𝒪^× = U(𝒪) ∩ Clf^×` (`CliffAuto.Domains.cliffordUnits`, L4610).

## Proof

* For a Clifford unit `u` of `𝒪 ∈ {A, B₀}`, `N(u) = u ū` is a rational scalar; it lies in `𝒪`
  (`𝒪` is stable under `x ↦ x̄`) and `𝒪 ∩ ℚ = ℤ`, so `N(u) ∈ ℕ`; `N(u) N(u⁻¹) = 1` gives
  `N(u) = 1` (`Nq_unit`).
* `N(x)` is the positive definite form `∑ xᵢ² + 3 ∑ x_{4+i}²`. In `B₀` the coordinates pair up
  as `(xᵢ, x_{4+i}) = (aᵢ, bᵢ)/2` with `aᵢ ≡ bᵢ (mod 2)`, so `N = ∑ (aᵢ² + 3bᵢ²)/4` is a sum of
  four nonnegative integers and exactly one pair is `(±2, 0)` or `(±1, ±1)`: `24` elements
  (`enumB`). In `A` the coordinates are `nᵢ/2`, `∑_{i<4} nᵢ` even; `N = 1` forces
  `n₄ = … = n₇ = 0` and `∑_{i<4} nᵢ² = 4`: again `24` elements (`enumA`).
* Conversely the `24` listed elements are reached from the generators `i₁, i₂, ζ₀` (resp.
  `i₁, i₂, γ`), which are Clifford units (`i₁, i₂, ζ₀` are Clifford vectors and
  `γ = ½ (1 + i₁)(1 + i₂)`), by a breadth-first table checked by the kernel (`reachB`,
  `reachA`).
* `|B₁^×| = |B₂^×| = 24` follows from the Clifford conjugacy `B₀ ~ B₁ ~ B₂`
  (`CliffAuto/CasesSmall/Ex113/Conj.lean`).

The element lists, multiplication tables and breadth-first tables were computed in Python and
are re-checked by the kernel with integer arithmetic (coordinates scaled by `2`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The proofs and
tables are AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex113

open CliffCases Matrix CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps

/-! ### Scaled integer coordinates -/

/-- An element of the model with coordinates in `½ ℤ`, stored as twice its coordinates. -/
structure V8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq, Inhabited

/-- The element of `A` with coordinates `v / 2`. -/
def toA (v : V8) : A :=
  Cl.mk ![v.c0 / 2, v.c1 / 2, v.c2 / 2, v.c3 / 2, v.c4 / 2, v.c5 / 2, v.c6 / 2, v.c7 / 2]

/-- The product in raw coordinates: `toA x * toA y = ½ toA (qmul x y)`. -/
def qmul (x y : V8) : V8 where
  c0 := x.c0*y.c0 - x.c1*y.c1 - x.c2*y.c2 - x.c3*y.c3 - 3*x.c4*y.c4 - 3*x.c5*y.c5 - 3*x.c6*y.c6 + 3*x.c7*y.c7
  c1 := x.c0*y.c1 + x.c1*y.c0 + x.c2*y.c3 - x.c3*y.c2 + 3*x.c4*y.c5 - 3*x.c5*y.c4 - 3*x.c6*y.c7 - 3*x.c7*y.c6
  c2 := x.c0*y.c2 - x.c1*y.c3 + x.c2*y.c0 + x.c3*y.c1 + 3*x.c4*y.c6 + 3*x.c5*y.c7 - 3*x.c6*y.c4 + 3*x.c7*y.c5
  c3 := x.c0*y.c3 + x.c1*y.c2 - x.c2*y.c1 + x.c3*y.c0 - 3*x.c4*y.c7 + 3*x.c5*y.c6 - 3*x.c6*y.c5 - 3*x.c7*y.c4
  c4 := x.c0*y.c4 - x.c1*y.c5 - x.c2*y.c6 - x.c3*y.c7 + x.c4*y.c0 + x.c5*y.c1 + x.c6*y.c2 - x.c7*y.c3
  c5 := x.c0*y.c5 + x.c1*y.c4 + x.c2*y.c7 - x.c3*y.c6 - x.c4*y.c1 + x.c5*y.c0 + x.c6*y.c3 + x.c7*y.c2
  c6 := x.c0*y.c6 - x.c1*y.c7 + x.c2*y.c4 + x.c3*y.c5 - x.c4*y.c2 - x.c5*y.c3 + x.c6*y.c0 - x.c7*y.c1
  c7 := x.c0*y.c7 + x.c1*y.c6 - x.c2*y.c5 + x.c3*y.c4 + x.c4*y.c3 - x.c5*y.c2 + x.c6*y.c1 + x.c7*y.c0

/-- Scalar multiple in raw coordinates. -/
def V8.sc (c : ℤ) (x : V8) : V8 := ⟨c*x.c0, c*x.c1, c*x.c2, c*x.c3, c*x.c4, c*x.c5, c*x.c6, c*x.c7⟩

/-- The structure constants `e_a e_{a ⊕ k} = ctab a k · e_k`. -/
def ctab : Fin 8 → Fin 8 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![-1, 1, -1, 1, -1, 1, -1, 1],
  ![-1, 1, 1, -1, -1, 1, 1, -1], ![-1, -1, 1, 1, -1, -1, 1, 1], ![-3, 3, 3, -3, 1, -1, -1, 1],
  ![-3, -3, 3, 3, 1, 1, -1, -1], ![-3, -3, -3, -3, 1, 1, 1, 1], ![3, -3, 3, -3, -1, 1, -1, 1]]

def xtab : Fin 8 → Fin 8 → Fin 8 := ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6],
  ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3],
  ![5, 4, 7, 6, 1, 0, 3, 2], ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]]

theorem coef_tab : ∀ a k : Fin 8, (bladeCoef 3 G a.val (a ^^^ k).val : ℚ) = (ctab a k : ℚ) := by
  decide +kernel

theorem xor_tab : ∀ a k : Fin 8, (a ^^^ k : Fin (2 ^ 3)) = xtab a k := by decide +kernel

theorem mk_mul_apply (x y : Fin 8 → ℚ) (k : Fin 8) :
    Cl.coords ((Cl.mk x : A) * Cl.mk y) k = ∑ a : Fin 8, x a * y (xtab a k) * (ctab a k : ℚ) := by
  unfold Cl.coords
  rw [Cl.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coef_tab a k, xor_tab a k]
  rfl

theorem toA_mul (v w : V8) : toA v * toA w = (1/2 : ℚ) • toA (qmul v w) := by
  apply Cl.ext_coords
  intro k
  unfold toA
  rw [mk_mul_apply, Fin.sum_univ_eight]
  change _ = (1/2 : ℚ) * Cl.coords (Cl.mk _ : A) k
  fin_cases k <;> simp [Cl.mk, Cl.coords, ctab, xtab, qmul] <;> ring

theorem toA_sc2 (v : V8) : (1/2 : ℚ) • toA (V8.sc 2 v) = toA v := by
  apply Cl.ext_coords; intro k
  simp only [Cl.coords, Cl.smul_apply]
  fin_cases k <;> simp [toA, V8.sc, Cl.mk] <;> ring

theorem toA_inj {v w : V8} (h : toA v = toA w) : v = w := by
  have e : ∀ k, Cl.coords (toA v) k = Cl.coords (toA w) k := fun k => by rw [h]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := v
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := w
  have h0 := e 0; have h1 := e 1; have h2 := e 2; have h3 := e 3
  have h4 := e 4; have h5 := e 5; have h6 := e 6; have h7 := e 7
  simp [toA, Cl.mk, Cl.coords] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### The norm `N(x) = x x̄` -/

/-- The scalar coordinate of `y ȳ`. -/
theorem scalar_mul_conj (y : A) :
    Cl.coords (y * Cl.conj y) 0 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 +
      3 * (y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2) := by
  rw [conj_coords]
  conv_lhs => rw [show y = Cl.mk (Cl.coords y) from rfl]
  rw [mk_mul_apply, Fin.sum_univ_eight]
  simp [Cl.mk, Cl.coords, ctab, xtab]
  ring

/-- `N(x)`, the scalar coordinate of `x x̄`; it is `x x̄` for `x ∈ K^mon`. -/
noncomputable def Nq (x : K) : ℚ := Cl.coords (Φ x * Cl.conj (Φ x)) 0

theorem Nq_nonneg (x : K) : 0 ≤ Nq x := by
  rw [Nq, scalar_mul_conj]; positivity

theorem nrd_eq {x : K} (hx : x ∈ cliffordMonoid q113) :
    nrd q113 x = algebraMap ℚ K (Nq x) := by
  obtain ⟨r, hr⟩ := hx.1
  have h := congrArg Φ hr
  rw [nrd, map_mul, Φ_bar, Φ_smul_one] at h
  have h0 := congrArg (fun y => Cl.coords y 0) h
  simp only [coords_smul_one] at h0
  rw [hr, show Nq x = r from h0]

theorem Nq_mul {x y : K} (hx : x ∈ cliffordMonoid q113) (hy : y ∈ cliffordMonoid q113) :
    Nq (x * y) = Nq x * Nq y := by
  have hxy := nrd_eq ((cliffordMonoid q113).mul_mem hx hy)
  apply algebraMap_injK
  rw [← hxy, map_mul]
  calc nrd q113 (x * y) = x * nrd q113 y * bar q113 x := by
        rw [nrd, nrd, bar_mul]; noncomm_ring
    _ = algebraMap ℚ K (Nq y) * nrd q113 x := by
        rw [nrd_eq hy, ← Algebra.commutes, mul_assoc, nrd]
    _ = _ := by rw [nrd_eq hx, ← map_mul, ← map_mul, mul_comm]

theorem Nq_one : Nq 1 = 1 := by
  rw [Nq, map_one, conj_one, one_mul, one_lit]; rfl

/-! ### Stability under conjugation and integrality of scalars -/

theorem bar_mem_of_check (O : Subring K) (B D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)
    (hBD : B * D = 1) (hDB : D * B = 1) (hO : ∀ x, x ∈ O ↔ Φ x ∈ lat B)
    (hc : ((List.finRange 8).all fun i => latCheck D (Cl.conj (Cl.mk (B i) : A))) = true)
    {x : K} (hx : x ∈ O) : bar q113 x ∈ O := by
  rw [hO] at hx ⊢
  rw [Φ_bar]
  have hle : (lat B : AddSubgroup A) ≤ (lat B).comap conjL.toAddMonoidHom := by
    refine lat_le_of_rows _ _ fun i => ?_
    change Cl.conj (Cl.mk (B i)) ∈ lat B
    rw [← latCheck_iff B D hBD hDB]
    rw [List.all_eq_true] at hc
    exact hc i (List.mem_finRange i)
  exact hle hx

theorem B0K_bar {x : K} (hx : x ∈ B0K) : bar q113 x ∈ B0K :=
  bar_mem_of_check B0K B0B B0D B0_inv.1 B0_inv.2 mem_B0K (by decide +kernel) hx

theorem AK_bar {x : K} (hx : x ∈ AK) : bar q113 x ∈ AK :=
  bar_mem_of_check AK AAB AAD AA_inv.1 AA_inv.2 mem_AK (by decide +kernel) hx

theorem int_of_smul_one_B0 {r : ℚ} (h : r • (1 : A) ∈ lat B0B) : ∃ n : ℤ, r = n := by
  rw [← latCheck_iff B0B B0D B0_inv.1 B0_inv.2, latCheck, List.all_eq_true] at h
  have h4 := h 4 (List.mem_finRange 4)
  simp only [decide_eq_true_eq] at h4
  have e : vecMul (Cl.coords (r • (1 : A))) B0D 4 = -r := by
    rw [one_lit]
    simp only [vecMul, dotProduct, Cl.coords, Cl.smul_apply]
    simp [Fin.sum_univ_eight, B0D, Cl.mk]
  rw [e] at h4
  exact ⟨-(-r).num, by
    have := Rat.coe_int_num_of_den_eq_one h4
    push_cast; linarith⟩

theorem int_of_smul_one_AA {r : ℚ} (h : r • (1 : A) ∈ lat AAB) : ∃ n : ℤ, r = n := by
  rw [← latCheck_iff AAB AAD AA_inv.1 AA_inv.2, latCheck, List.all_eq_true] at h
  have h3 := h 3 (List.mem_finRange 3)
  simp only [decide_eq_true_eq] at h3
  have e : vecMul (Cl.coords (r • (1 : A))) AAD 3 = -r := by
    rw [one_lit]
    simp only [vecMul, dotProduct, Cl.coords, Cl.smul_apply]
    simp [Fin.sum_univ_eight, AAD, Cl.mk]
  rw [e] at h3
  exact ⟨-(-r).num, by
    have := Rat.coe_int_num_of_den_eq_one h3
    push_cast; linarith⟩

/-- For `x ∈ 𝒪 ∩ K^mon`, `N(x)` is a natural number. -/
theorem Nq_nat_of (O : Subring K) (B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)
    (hO : ∀ x, x ∈ O ↔ Φ x ∈ lat B) (hbar : ∀ {x}, x ∈ O → bar q113 x ∈ O)
    (hint : ∀ {r : ℚ}, r • (1 : A) ∈ lat B → ∃ n : ℤ, r = n)
    {x : K} (hx : x ∈ O) (hm : x ∈ cliffordMonoid q113) : ∃ n : ℕ, Nq x = n := by
  have h1 : nrd q113 x ∈ O := O.mul_mem hx (hbar hx)
  rw [nrd_eq hm, hO, Φ_smul_one] at h1
  obtain ⟨n, hn⟩ := hint h1
  have h0 : (0 : ℚ) ≤ n := hn ▸ Nq_nonneg x
  exact ⟨n.toNat, by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm⟩

/-- Clifford units of `𝒪` have norm `1`. -/
theorem Nq_unit_of (O : Subring K) (B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)
    (hO : ∀ x, x ∈ O ↔ Φ x ∈ lat B) (hbar : ∀ {x}, x ∈ O → bar q113 x ∈ O)
    (hint : ∀ {r : ℚ}, r • (1 : A) ∈ lat B → ∃ n : ℤ, r = n)
    {u : Kˣ} (hu : u ∈ CliffAuto.Domains.cliffordUnits q113 O) : Nq u = 1 := by
  have hi : u⁻¹ ∈ CliffAuto.Domains.cliffordUnits q113 O := inv_mem hu
  have hmu := CliffAuto.Domains.cliffordUnits_mem_monoid hu
  have hmi := CliffAuto.Domains.cliffordUnits_mem_monoid hi
  obtain ⟨n, hn⟩ := Nq_nat_of O B hO hbar hint hu.1 hmu
  obtain ⟨n', hn'⟩ := Nq_nat_of O B hO hbar hint hi.1 hmi
  have h := Nq_mul hmu hmi
  rw [Units.mul_inv, Nq_one, hn, hn'] at h
  have : n * n' = 1 := by exact_mod_cast h.symm
  rw [hn, Nat.eq_one_of_mul_eq_one_right this]; simp

/-! ### The lists of units, multiplication tables and breadth-first tables (from Python) -/

def XB : List V8 := [⟨-2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, 0, 0, 0, -1, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, -1, 0, 0, 0, -1, 0, 0⟩, ⟨0, -1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, -1, 0, 0, 0, -1, 0⟩, ⟨0, 0, -1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, -1, 0, 0, 0, -1⟩, ⟨0, 0, 0, -1, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0, -1⟩, ⟨0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, -1, 0⟩, ⟨0, 0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, -1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, -1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩]

def MTB : List (List ℕ) := [[23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0], [22, 2, 23, 18, 20, 4, 15, 17, 7, 13, 11, 14, 9, 12, 10, 16, 6, 8, 19, 3, 5, 0, 21, 1], [21, 23, 1, 19, 5, 20, 16, 8, 17, 12, 14, 10, 13, 9, 11, 6, 15, 7, 3, 18, 4, 22, 0, 2], [20, 19, 18, 0, 1, 2, 14, 13, 12, 6, 7, 8, 15, 16, 17, 11, 10, 9, 21, 22, 23, 5, 4, 3], [19, 5, 20, 2, 0, 22, 12, 14, 10, 7, 15, 6, 17, 8, 16, 13, 9, 11, 1, 23, 21, 3, 18, 4], [18, 20, 4, 1, 21, 0, 13, 11, 14, 8, 6, 16, 7, 17, 15, 9, 12, 10, 23, 2, 22, 19, 3, 5], [17, 16, 15, 9, 10, 11, 0, 1, 2, 20, 19, 18, 5, 4, 3, 21, 22, 23, 12, 13, 14, 8, 7, 6], [16, 8, 17, 11, 9, 13, 2, 0, 22, 19, 5, 20, 3, 18, 4, 1, 23, 21, 10, 14, 12, 6, 15, 7], [15, 17, 7, 10, 12, 9, 1, 21, 0, 18, 20, 4, 19, 3, 5, 23, 2, 22, 14, 11, 13, 16, 6, 8], [14, 13, 12, 17, 16, 15, 3, 4, 5, 0, 1, 2, 21, 22, 23, 18, 19, 20, 8, 7, 6, 11, 10, 9], [13, 11, 14, 15, 17, 7, 5, 3, 19, 1, 21, 0, 23, 2, 22, 4, 20, 18, 16, 6, 8, 9, 12, 10], [12, 14, 10, 16, 8, 17, 4, 18, 3, 2, 0, 22, 1, 23, 21, 20, 5, 19, 6, 15, 7, 13, 9, 11], [11, 9, 13, 7, 15, 6, 19, 5, 20, 21, 23, 1, 22, 0, 2, 3, 18, 4, 17, 8, 16, 10, 14, 12], [10, 12, 9, 8, 6, 16, 18, 20, 4, 22, 2, 23, 0, 21, 1, 19, 3, 5, 7, 17, 15, 14, 11, 13], [9, 10, 11, 6, 7, 8, 20, 19, 18, 23, 22, 21, 2, 1, 0, 5, 4, 3, 15, 16, 17, 12, 13, 14], [8, 6, 16, 13, 11, 14, 22, 2, 23, 5, 3, 19, 4, 20, 18, 0, 21, 1, 9, 12, 10, 7, 17, 15], [7, 15, 6, 12, 14, 10, 21, 23, 1, 4, 18, 3, 20, 5, 19, 22, 0, 2, 13, 9, 11, 17, 8, 16], [6, 7, 8, 14, 13, 12, 23, 22, 21, 3, 4, 5, 18, 19, 20, 2, 1, 0, 11, 10, 9, 15, 16, 17], [5, 3, 19, 22, 2, 23, 10, 12, 9, 15, 17, 7, 16, 6, 8, 14, 11, 13, 0, 21, 1, 4, 20, 18], [4, 18, 3, 21, 23, 1, 11, 9, 13, 16, 8, 17, 6, 15, 7, 10, 14, 12, 22, 0, 2, 20, 5, 19], [3, 4, 5, 23, 22, 21, 9, 10, 11, 17, 16, 15, 8, 7, 6, 12, 13, 14, 2, 1, 0, 18, 19, 20], [2, 0, 22, 4, 18, 3, 7, 15, 6, 11, 9, 13, 10, 14, 12, 17, 8, 16, 20, 5, 19, 1, 23, 21], [1, 21, 0, 5, 3, 19, 8, 6, 16, 10, 12, 9, 14, 11, 13, 7, 17, 15, 4, 20, 18, 23, 2, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

def tgB : List ℕ := [0, 2, 2, 0, 2, 0, 1, 2, 1, 1, 2, 1, 0, 2, 0, 2, 1, 1, 2, 0, 0, 2, 2, 0]
def tpB : List ℕ := [20, 0, 22, 0, 18, 2, 0, 15, 2, 20, 9, 18, 15, 14, 17, 17, 22, 23, 20, 22, 23, 1, 23, 23]
def tdB : List ℕ := [2, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 2, 2, 1, 2, 2, 1, 4, 1, 0]

def XA : List V8 := [⟨-2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩, ⟨-1, -1, -1, 1, 0, 0, 0, 0⟩, ⟨-1, -1, 1, -1, 0, 0, 0, 0⟩, ⟨-1, -1, 1, 1, 0, 0, 0, 0⟩, ⟨-1, 1, -1, -1, 0, 0, 0, 0⟩, ⟨-1, 1, -1, 1, 0, 0, 0, 0⟩, ⟨-1, 1, 1, -1, 0, 0, 0, 0⟩, ⟨-1, 1, 1, 1, 0, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨1, -1, -1, -1, 0, 0, 0, 0⟩, ⟨1, -1, -1, 1, 0, 0, 0, 0⟩, ⟨1, -1, 1, -1, 0, 0, 0, 0⟩, ⟨1, -1, 1, 1, 0, 0, 0, 0⟩, ⟨1, 1, -1, -1, 0, 0, 0, 0⟩, ⟨1, 1, -1, 1, 0, 0, 0, 0⟩, ⟨1, 1, 1, -1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩]

def MTA : List (List ℕ) := [[23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0], [22, 8, 13, 14, 21, 12, 18, 20, 23, 7, 4, 6, 17, 19, 16, 0, 3, 5, 11, 2, 9, 10, 15, 1], [21, 14, 7, 19, 11, 22, 13, 23, 17, 5, 8, 20, 3, 15, 18, 6, 0, 10, 1, 12, 4, 16, 9, 2], [20, 12, 22, 6, 14, 16, 23, 10, 19, 8, 18, 2, 21, 5, 15, 4, 13, 0, 7, 9, 17, 1, 11, 3], [19, 20, 14, 10, 5, 23, 21, 15, 11, 6, 22, 16, 7, 1, 17, 12, 8, 2, 0, 18, 13, 9, 3, 4], [18, 13, 17, 22, 23, 4, 9, 12, 16, 21, 3, 8, 15, 20, 2, 7, 11, 14, 19, 0, 1, 6, 10, 5], [17, 21, 11, 23, 15, 13, 3, 18, 9, 19, 7, 22, 1, 16, 4, 14, 5, 20, 10, 8, 0, 12, 2, 6], [16, 18, 23, 12, 20, 9, 15, 2, 10, 22, 17, 4, 19, 6, 1, 13, 21, 8, 14, 3, 11, 0, 5, 7], [15, 23, 19, 16, 10, 17, 11, 9, 1, 20, 21, 18, 5, 2, 3, 22, 14, 12, 6, 13, 7, 4, 0, 8], [14, 6, 8, 5, 7, 20, 22, 19, 21, 0, 12, 10, 13, 11, 23, 2, 4, 1, 3, 16, 18, 15, 17, 9], [13, 7, 3, 21, 17, 8, 4, 22, 18, 11, 0, 14, 9, 23, 12, 5, 1, 19, 15, 6, 2, 20, 16, 10], [12, 4, 18, 8, 22, 2, 16, 6, 20, 13, 9, 0, 23, 14, 10, 3, 17, 7, 21, 1, 15, 5, 19, 11], [11, 19, 5, 15, 1, 21, 7, 17, 3, 10, 14, 23, 0, 9, 13, 20, 6, 16, 2, 22, 8, 18, 4, 12], [10, 16, 20, 2, 6, 15, 19, 1, 5, 12, 23, 9, 14, 0, 11, 18, 22, 4, 8, 17, 21, 3, 7, 13], [9, 17, 15, 18, 16, 3, 1, 4, 2, 23, 11, 13, 10, 12, 0, 21, 19, 22, 20, 7, 5, 8, 6, 14], [8, 0, 4, 7, 13, 6, 12, 14, 22, 3, 2, 5, 18, 21, 20, 1, 9, 11, 17, 10, 16, 19, 23, 15], [7, 5, 0, 11, 3, 14, 8, 21, 13, 1, 6, 19, 4, 17, 22, 10, 2, 15, 9, 20, 12, 23, 18, 16], [6, 2, 12, 0, 8, 10, 20, 5, 14, 4, 16, 1, 22, 7, 19, 9, 18, 3, 13, 15, 23, 11, 21, 17], [5, 10, 6, 1, 0, 19, 14, 11, 7, 2, 20, 15, 8, 3, 21, 16, 12, 9, 4, 23, 22, 17, 13, 18], [4, 3, 9, 13, 18, 0, 2, 8, 12, 17, 1, 7, 16, 22, 6, 11, 15, 21, 23, 5, 10, 14, 20, 19], [3, 11, 1, 17, 9, 7, 0, 13, 4, 15, 5, 21, 2, 18, 8, 19, 10, 23, 16, 14, 6, 22, 12, 20], [2, 9, 16, 4, 12, 1, 10, 0, 6, 18, 15, 3, 20, 8, 5, 17, 23, 13, 22, 11, 19, 7, 14, 21], [1, 15, 10, 9, 2, 11, 5, 3, 0, 16, 19, 17, 6, 4, 7, 23, 20, 18, 12, 21, 14, 13, 8, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

def tgA : List ℕ := [0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 1, 1, 0, 1, 0, 2, 0, 2, 2, 1, 2, 2, 2, 0]
def tpA : List ℕ := [14, 0, 4, 7, 13, 6, 22, 14, 22, 0, 0, 14, 13, 23, 23, 1, 4, 11, 17, 6, 16, 19, 23, 23]
def tdA : List ℕ := [2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 2, 2, 1, 1, 4, 3, 3, 4, 3, 4, 4, 1, 0]

theorem XB_length : XB.length = 24 := by decide +kernel
theorem XA_length : XA.length = 24 := by decide +kernel
theorem XB_nodup : XB.Nodup := by decide +kernel
theorem XA_nodup : XA.Nodup := by decide +kernel

/-- The multiplication table `MT` is correct for the list `X`. -/
def MulOK (X : List V8) (MT : List (List ℕ)) : Prop :=
  ∀ i < 24, ∀ j < 24, (MT.getD i []).getD j 0 < 24 ∧
    qmul (X.getD i default) (X.getD j default) = V8.sc 2 (X.getD ((MT.getD i []).getD j 0) default)

instance (X : List V8) (MT : List (List ℕ)) : Decidable (MulOK X MT) := by
  unfold MulOK; infer_instance

theorem mulOK_B : MulOK XB MTB := by decide +kernel
theorem mulOK_A : MulOK XA MTA := by decide +kernel

theorem mt_mul {X : List V8} {MT : List (List ℕ)} (h : MulOK X MT) {i j : ℕ} (hi : i < 24)
    (hj : j < 24) : toA (X.getD i default) * toA (X.getD j default) =
      toA (X.getD ((MT.getD i []).getD j 0) default) := by
  rw [toA_mul, (h i hi j hj).2, toA_sc2]

/-! ### Enumeration -/

theorem key2 (a : ℤ) : ∃ b r, a = 2 * b + r ∧ (r = 0 ∨ r = 1) ∧ a ^ 2 = 4 * (b ^ 2 + b * r) + r := by
  have ha := (Int.mul_ediv_add_emod a 2).symm
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  generalize a / 2 = b at ha
  generalize a % 2 = r at ha hr
  refine ⟨b, r, ha, hr, ?_⟩
  subst ha
  rcases hr with rfl | rfl <;> ring

theorem pair_mod4 (x w t : ℤ) (h : w - x = 2 * t) : ∃ m : ℤ, x ^ 2 + 3 * w ^ 2 = 4 * m := by
  obtain ⟨b, r, e1, hr, q1⟩ := key2 x
  obtain ⟨b', r', e2, hr', q2⟩ := key2 w
  have hrr : r = r' := by omega
  subst hrr
  exact ⟨b ^ 2 + b * r + 3 * (b' ^ 2 + b' * r) + r, by rw [q1, q2]; ring⟩

theorem sq_zero_of {x : ℤ} (h : x ^ 2 ≤ 0) : x = 0 :=
  pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg x))

theorem pair0 (x w : ℤ) (h : x ^ 2 + 3 * w ^ 2 = 0) : x = 0 ∧ w = 0 :=
  ⟨sq_zero_of (by nlinarith [sq_nonneg w]), sq_zero_of (by nlinarith [sq_nonneg x])⟩

theorem pair4 (x w : ℤ) (h : x ^ 2 + 3 * w ^ 2 = 4) :
    (x = 2 ∧ w = 0) ∨ (x = -2 ∧ w = 0) ∨ (x = 1 ∧ w = 1) ∨ (x = 1 ∧ w = -1) ∨
      (x = -1 ∧ w = 1) ∨ (x = -1 ∧ w = -1) := by
  have h1 : x ≤ 2 := by nlinarith [sq_nonneg w, sq_nonneg (x + 2)]
  have h2 : -2 ≤ x := by nlinarith [sq_nonneg w, sq_nonneg (x - 2)]
  have h3 : w ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (w + 1)]
  have h4 : -1 ≤ w := by nlinarith [sq_nonneg x, sq_nonneg (w - 1)]
  interval_cases x <;> interval_cases w <;> simp_all

theorem enumB_int (x0 x1 x2 x3 w0 w1 w2 w3 t0 t1 t2 t3 : ℤ) (p0 : w0 - x0 = 2 * t0)
    (p1 : w1 - x1 = 2 * t1) (p2 : w2 - x2 = 2 * t2) (p3 : w3 - x3 = 2 * t3)
    (h : x0 ^ 2 + 3 * w0 ^ 2 + (x1 ^ 2 + 3 * w1 ^ 2) + (x2 ^ 2 + 3 * w2 ^ 2) +
      (x3 ^ 2 + 3 * w3 ^ 2) = 4) :
    (⟨x0, x1, x2, x3, w0, w1, w2, w3⟩ : V8) ∈ XB := by
  obtain ⟨m0, e0⟩ := pair_mod4 x0 w0 t0 p0
  obtain ⟨m1, e1⟩ := pair_mod4 x1 w1 t1 p1
  obtain ⟨m2, e2⟩ := pair_mod4 x2 w2 t2 p2
  obtain ⟨m3, e3⟩ := pair_mod4 x3 w3 t3 p3
  have n0 : 0 ≤ m0 := by nlinarith [sq_nonneg x0, sq_nonneg w0]
  have n1 : 0 ≤ m1 := by nlinarith [sq_nonneg x1, sq_nonneg w1]
  have n2 : 0 ≤ m2 := by nlinarith [sq_nonneg x2, sq_nonneg w2]
  have n3 : 0 ≤ m3 := by nlinarith [sq_nonneg x3, sq_nonneg w3]
  have hs : m0 + m1 + m2 + m3 = 1 := by linarith
  rcases (by omega : (m0 = 1 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 0) ∨ (m0 = 0 ∧ m1 = 1 ∧ m2 = 0 ∧ m3 = 0) ∨
      (m0 = 0 ∧ m1 = 0 ∧ m2 = 1 ∧ m3 = 0) ∨ (m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 1)) with
    ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;>
    subst a0 a1 a2 a3
  · obtain ⟨rfl, rfl⟩ := pair0 x1 w1 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x2 w2 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x3 w3 (by linarith)
    rcases pair4 x0 w0 (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · obtain ⟨rfl, rfl⟩ := pair0 x0 w0 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x2 w2 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x3 w3 (by linarith)
    rcases pair4 x1 w1 (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · obtain ⟨rfl, rfl⟩ := pair0 x0 w0 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x1 w1 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x3 w3 (by linarith)
    rcases pair4 x2 w2 (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · obtain ⟨rfl, rfl⟩ := pair0 x0 w0 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x1 w1 (by linarith)
    obtain ⟨rfl, rfl⟩ := pair0 x2 w2 (by linarith)
    rcases pair4 x3 w3 (by linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem sq4A_aux : ∀ a b c d : Fin 5,
    ((a : ℤ) - 2) ^ 2 + ((b : ℤ) - 2) ^ 2 + ((c : ℤ) - 2) ^ 2 + ((d : ℤ) - 2) ^ 2 = 4 →
    (⟨(a : ℤ) - 2, (b : ℤ) - 2, (c : ℤ) - 2, (d : ℤ) - 2, 0, 0, 0, 0⟩ : V8) ∈ XA := by
  decide +kernel

theorem sq4A (a b c d : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4) :
    (⟨a, b, c, d, 0, 0, 0, 0⟩ : V8) ∈ XA := by
  have ha : a + 2 < 5 ∧ 0 ≤ a + 2 := ⟨by nlinarith, by nlinarith⟩
  have hb : b + 2 < 5 ∧ 0 ≤ b + 2 := ⟨by nlinarith, by nlinarith⟩
  have hc : c + 2 < 5 ∧ 0 ≤ c + 2 := ⟨by nlinarith, by nlinarith⟩
  have hd : d + 2 < 5 ∧ 0 ≤ d + 2 := ⟨by nlinarith, by nlinarith⟩
  have := sq4A_aux ⟨(a + 2).toNat, by omega⟩ ⟨(b + 2).toNat, by omega⟩ ⟨(c + 2).toNat, by omega⟩
    ⟨(d + 2).toNat, by omega⟩
  simp only [Fin.val_mk, Int.toNat_of_nonneg ha.2, Int.toNat_of_nonneg hb.2,
    Int.toNat_of_nonneg hc.2, Int.toNat_of_nonneg hd.2, add_sub_cancel_right] at this
  exact this h

theorem enumA_int (n0 n1 n2 n3 n4 n5 n6 n7 t : ℤ) (hp : n0 + n1 + n2 + n3 = 2 * t)
    (h : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2) = 4) :
    (⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ : V8) ∈ XA := by
  have hS : n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
  by_cases hS0 : n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 = 0
  · have z4 := sq_zero_of (x := n4) (by nlinarith [sq_nonneg n5, sq_nonneg n6, sq_nonneg n7])
    have z5 := sq_zero_of (x := n5) (by nlinarith [sq_nonneg n4, sq_nonneg n6, sq_nonneg n7])
    have z6 := sq_zero_of (x := n6) (by nlinarith [sq_nonneg n4, sq_nonneg n5, sq_nonneg n7])
    have z7 := sq_zero_of (x := n7) (by nlinarith [sq_nonneg n4, sq_nonneg n5, sq_nonneg n6])
    subst z4 z5 z6 z7
    exact sq4A n0 n1 n2 n3 (by linarith)
  · exfalso
    have hpos : 0 ≤ n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 := by positivity
    have h1 : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1 := by
      have : n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 = 1 := by omega
      linarith
    obtain ⟨b0, r0, e0, hr0, q0⟩ := key2 n0
    obtain ⟨b1, r1, e1, hr1, q1⟩ := key2 n1
    obtain ⟨b2, r2, e2, hr2, q2⟩ := key2 n2
    obtain ⟨b3, r3, e3, hr3, q3⟩ := key2 n3
    rw [q0, q1, q2, q3] at h1
    generalize b0 ^ 2 + b0 * r0 = U0 at h1
    generalize b1 ^ 2 + b1 * r1 = U1 at h1
    generalize b2 ^ 2 + b2 * r2 = U2 at h1
    generalize b3 ^ 2 + b3 * r3 = U3 at h1
    omega

/-- Elements of norm `1` of `B(-1,-1,-3)₀`. -/
theorem enumB {y : A} (hy : y ∈ lat B0B) (hN : Cl.coords (y * Cl.conj y) 0 = 1) :
    ∃ v ∈ XB, y = toA v := by
  obtain ⟨z, hz⟩ := (mem_lat_iff_exists B0B y).1 hy
  have hc : ∀ k : Fin 8, y k = vecMul (fun i => (z i : ℚ)) B0B k := fun k => by rw [hz]; rfl
  have c0 : y 0 = z 0 / 2 := by have := hc 0; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c1 : y 1 = z 1 / 2 := by have := hc 1; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c2 : y 2 = z 2 / 2 := by have := hc 2; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c3 : y 3 = z 3 / 2 := by have := hc 3; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c4 : y 4 = z 0 / 2 + z 4 := by have := hc 4; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c5 : y 5 = z 1 / 2 + z 5 := by have := hc 5; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c6 : y 6 = z 2 / 2 + z 6 := by have := hc 6; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  have c7 : y 7 = z 3 / 2 + z 7 := by have := hc 7; simp [vecMul, dotProduct, Fin.sum_univ_eight, B0B] at this; linarith
  rw [scalar_mul_conj, c0, c1, c2, c3, c4, c5, c6, c7] at hN
  refine ⟨⟨z 0, z 1, z 2, z 3, z 0 + 2 * z 4, z 1 + 2 * z 5, z 2 + 2 * z 6, z 3 + 2 * z 7⟩,
    enumB_int _ _ _ _ _ _ _ _ (z 4) (z 5) (z 6) (z 7) (by ring) (by ring) (by ring) (by ring) ?_, ?_⟩
  · have : ((z 0 ^ 2 + 3 * (z 0 + 2 * z 4) ^ 2 + (z 1 ^ 2 + 3 * (z 1 + 2 * z 5) ^ 2) +
        (z 2 ^ 2 + 3 * (z 2 + 2 * z 6) ^ 2) + (z 3 ^ 2 + 3 * (z 3 + 2 * z 7) ^ 2) : ℤ) : ℚ) = 4 := by
      push_cast; linear_combination 4 * hN
    exact_mod_cast this
  · apply Cl.ext_coords; intro k
    fin_cases k <;> simp only [toA, Cl.coords, Cl.mk] <;>
      simp [c0, c1, c2, c3, c4, c5, c6, c7] <;> ring

/-- Elements of norm `1` of `A(-1,-1,-3)`. -/
theorem enumA {y : A} (hy : y ∈ lat AAB) (hN : Cl.coords (y * Cl.conj y) 0 = 1) :
    ∃ v ∈ XA, y = toA v := by
  obtain ⟨z, hz⟩ := (mem_lat_iff_exists AAB y).1 hy
  have hc : ∀ k : Fin 8, y k = vecMul (fun i => (z i : ℚ)) AAB k := fun k => by rw [hz]; rfl
  have c0 : y 0 = z 0 / 2 := by have := hc 0; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c1 : y 1 = z 1 / 2 := by have := hc 1; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c2 : y 2 = z 2 / 2 := by have := hc 2; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c3 : y 3 = (z 0 + z 1 + z 2 + 2 * z 3) / 2 := by have := hc 3; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c4 : y 4 = z 4 / 2 := by have := hc 4; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c5 : y 5 = (z 0 + z 1 + z 4 + 2 * z 5) / 2 := by have := hc 5; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c6 : y 6 = (z 0 + z 2 + z 4 + 2 * z 6) / 2 := by have := hc 6; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  have c7 : y 7 = (z 1 + z 2 + z 4 + 2 * z 7) / 2 := by have := hc 7; simp [vecMul, dotProduct, Fin.sum_univ_eight, AAB] at this; linarith
  rw [scalar_mul_conj, c0, c1, c2, c3, c4, c5, c6, c7] at hN
  refine ⟨⟨z 0, z 1, z 2, z 0 + z 1 + z 2 + 2 * z 3, z 4, z 0 + z 1 + z 4 + 2 * z 5,
    z 0 + z 2 + z 4 + 2 * z 6, z 1 + z 2 + z 4 + 2 * z 7⟩,
    enumA_int _ _ _ _ _ _ _ _ (z 0 + z 1 + z 2 + z 3) (by ring) ?_, ?_⟩
  · have : ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + (z 0 + z 1 + z 2 + 2 * z 3) ^ 2 +
        3 * (z 4 ^ 2 + (z 0 + z 1 + z 4 + 2 * z 5) ^ 2 + (z 0 + z 2 + z 4 + 2 * z 6) ^ 2 +
          (z 1 + z 2 + z 4 + 2 * z 7) ^ 2) : ℤ) : ℚ) = 4 := by
      push_cast; linear_combination 4 * hN
    exact_mod_cast this
  · apply Cl.ext_coords; intro k
    fin_cases k <;> simp only [toA, Cl.coords, Cl.mk] <;>
      simp [c0, c1, c2, c3, c4, c5, c6, c7]

/-! ### The groups of Clifford units -/

/-- `B(-1,-1,-3)₀^× = U(B₀) ∩ Clf^×` (`defn:CliffordGroup`, L4610), a subgroup of `K^×`. -/
noncomputable abbrev UB0 : Subgroup Kˣ := CliffAuto.Domains.cliffordUnits q113 B0K
/-- `B(-1,-1,-3)₁^×`. -/
noncomputable abbrev UB1 : Subgroup Kˣ := CliffAuto.Domains.cliffordUnits q113 B1K
/-- `B(-1,-1,-3)₂^×`. -/
noncomputable abbrev UB2 : Subgroup Kˣ := CliffAuto.Domains.cliffordUnits q113 B2K
/-- `A(-1,-1,-3)^×`. -/
noncomputable abbrev UA : Subgroup Kˣ := CliffAuto.Domains.cliffordUnits q113 AK

theorem enum_UB0 {u : Kˣ} (hu : u ∈ UB0) : ∃ v ∈ XB, Φ (u : K) = toA v := by
  have hN := Nq_unit_of B0K B0B mem_B0K B0K_bar int_of_smul_one_B0 hu
  exact enumB ((mem_B0K _).1 hu.1) hN

theorem enum_UA {u : Kˣ} (hu : u ∈ UA) : ∃ v ∈ XA, Φ (u : K) = toA v := by
  have hN := Nq_unit_of AK AAB mem_AK AK_bar int_of_smul_one_AA hu
  exact enumA ((mem_AK _).1 hu.1) hN

/-! ### Generators -/

/-- A Clifford-monoid element `g` with `g ḡ = ḡ g = 1` of an order stable under `x ↦ x̄`
is a Clifford unit. -/
noncomputable def unitOf (g : K) (h1 : g * bar q113 g = 1) (h2 : bar q113 g * g = 1) : Kˣ :=
  ⟨g, bar q113 g, h1, h2⟩

theorem unitOf_mem (O : Subring K) (hbar : ∀ {x}, x ∈ O → bar q113 x ∈ O) {g : K}
    (h1 : g * bar q113 g = 1) (h2 : bar q113 g * g = 1) (hg : g ∈ O)
    (hm : g ∈ cliffordMonoid q113) : unitOf g h1 h2 ∈ CliffAuto.Domains.cliffordUnits q113 O :=
  ⟨hg, hbar hg, hm, (unitOf g h1 h2).isUnit⟩

theorem mul_bar_of {g : K} {v : A} (hv : Φ g = v) (h : v * Cl.conj v = 1 ∧ Cl.conj v * v = 1) :
    g * bar q113 g = 1 ∧ bar q113 g * g = 1 := by
  constructor <;> apply Φ.injective <;> rw [map_mul, Φ_bar, hv, map_one]
  exacts [h.1, h.2]

theorem e_mem_Vec (j : Fin 3) : e j ∈ Vec q113 := clfι_mem_Vec _ _

theorem ζ0K_mem_Vec : ζ0K ∈ Vec q113 :=
  Submodule.smul_mem _ _ (add_mem (one_mem_Vec _) (e_mem_Vec 2))

theorem γK_mon : γK ∈ cliffordMonoid q113 := by
  have h : γK = algebraMap ℚ K (1/2) * ((1 + e 0) * (1 + e 1)) := by
    rw [γK, Algebra.smul_def]; congr 1; noncomm_ring
  rw [h]
  exact (cliffordMonoid _).mul_mem (vec_mem_monoid _ (algebraMap_mem_Vec _ _))
    ((cliffordMonoid _).mul_mem (vec_mem_monoid _ (add_mem (one_mem_Vec _) (e_mem_Vec 0)))
      (vec_mem_monoid _ (add_mem (one_mem_Vec _) (e_mem_Vec 1))))

theorem i1_eq : i1 = toA ⟨0, 2, 0, 0, 0, 0, 0, 0⟩ := by decide +kernel
theorem i2_eq : i2 = toA ⟨0, 0, 2, 0, 0, 0, 0, 0⟩ := by decide +kernel
theorem ζ0_eq : ζ0 = toA ⟨1, 0, 0, 0, 1, 0, 0, 0⟩ := by decide +kernel
theorem γA_eq : γA = toA ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ := by decide +kernel

/-- The unit `i₁`. -/
noncomputable def uI1 : Kˣ := unitOf (e 0) (mul_bar_of Φ_e0 (by decide +kernel)).1 (mul_bar_of Φ_e0 (by decide +kernel)).2
/-- The unit `i₂`. -/
noncomputable def uI2 : Kˣ := unitOf (e 1) (mul_bar_of Φ_e1 (by decide +kernel)).1 (mul_bar_of Φ_e1 (by decide +kernel)).2
/-- The unit `ζ₀`. -/
noncomputable def uZ0 : Kˣ := unitOf ζ0K (mul_bar_of Φ_ζ0K (by decide +kernel)).1 (mul_bar_of Φ_ζ0K (by decide +kernel)).2
/-- The unit `γ`. -/
noncomputable def uγ : Kˣ := unitOf γK (mul_bar_of Φ_γK (by decide +kernel)).1 (mul_bar_of Φ_γK (by decide +kernel)).2

theorem e_mem_B0K (j : Fin 3) : e j ∈ B0K := e_mem_closure _ j
theorem e_mem_AK (j : Fin 3) : e j ∈ AK := e_mem_closure _ j
theorem ζ0K_mem : ζ0K ∈ B0K := Subring.subset_closure (Or.inr ⟨0, rfl⟩)
theorem γK_mem : γK ∈ AK := Subring.subset_closure (Or.inr ⟨2, rfl⟩)

/-- The generators of `B₀^×`: `i₁, i₂, ζ₀`. -/
noncomputable def gensB (g : ℕ) : Kˣ := [uI1, uI2, uZ0].getD g 1
/-- The generators of `A^×`: `i₁, i₂, γ`. -/
noncomputable def gensA (g : ℕ) : Kˣ := [uI1, uI2, uγ].getD g 1

theorem gensB_spec : ∀ g < 3, gensB g ∈ UB0 ∧ [20, 17, 22].getD g 0 < 24 ∧
    Φ (gensB g : K) = toA (XB.getD ([20, 17, 22].getD g 0) default) := by
  intro g hg
  interval_cases g
  · refine ⟨unitOf_mem B0K B0K_bar _ _ (e_mem_B0K 0) (vec_mem_monoid _ (e_mem_Vec 0)), by decide, ?_⟩
    change Φ (e 0) = _; rw [Φ_e0]; decide +kernel
  · refine ⟨unitOf_mem B0K B0K_bar _ _ (e_mem_B0K 1) (vec_mem_monoid _ (e_mem_Vec 1)), by decide, ?_⟩
    change Φ (e 1) = _; rw [Φ_e1]; decide +kernel
  · refine ⟨unitOf_mem B0K B0K_bar _ _ ζ0K_mem (vec_mem_monoid _ ζ0K_mem_Vec), by decide, ?_⟩
    change Φ ζ0K = _; rw [Φ_ζ0K]; decide +kernel

theorem gensA_spec : ∀ g < 3, gensA g ∈ UA ∧ [14, 13, 22].getD g 0 < 24 ∧
    Φ (gensA g : K) = toA (XA.getD ([14, 13, 22].getD g 0) default) := by
  intro g hg
  interval_cases g
  · refine ⟨unitOf_mem AK AK_bar _ _ (e_mem_AK 0) (vec_mem_monoid _ (e_mem_Vec 0)), by decide, ?_⟩
    change Φ (e 0) = _; rw [Φ_e0]; decide +kernel
  · refine ⟨unitOf_mem AK AK_bar _ _ (e_mem_AK 1) (vec_mem_monoid _ (e_mem_Vec 1)), by decide, ?_⟩
    change Φ (e 1) = _; rw [Φ_e1]; decide +kernel
  · refine ⟨unitOf_mem AK AK_bar _ _ γK_mem γK_mon, by decide, ?_⟩
    change Φ γK = _; rw [Φ_γK]; decide +kernel

/-! ### Breadth-first generation and the cardinalities -/

theorem bfs_reach (S : Subgroup Kˣ) (X : List V8) (MT : List (List ℕ)) (hMT : MulOK X MT)
    (gens : ℕ → Kˣ) (gi : List ℕ) (ng : ℕ)
    (hg : ∀ g < ng, gens g ∈ S ∧ gi.getD g 0 < 24 ∧
      Φ (gens g : K) = toA (X.getD (gi.getD g 0) default))
    (one : ℕ) (hone : toA (X.getD one default) = 1) (tg tp td : List ℕ)
    (hchk : ∀ k < 24, k ≠ one → tg.getD k 0 < ng ∧ tp.getD k 0 < 24 ∧
      td.getD (tp.getD k 0) 0 < td.getD k 0 ∧
      (MT.getD (gi.getD (tg.getD k 0) 0) []).getD (tp.getD k 0) 0 = k) :
    ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default) := by
  intro k
  induction h : td.getD k 0 using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    intro hk
    by_cases hs : k = one
    · subst hs; exact ⟨1, S.one_mem, by rw [Units.val_one, map_one, hone]⟩
    obtain ⟨h1, h2, h3, h4⟩ := hchk k hk hs
    obtain ⟨u, hu, hΦ⟩ := ih _ (h ▸ h3) _ rfl h2
    obtain ⟨hgS, hgi, hgΦ⟩ := hg _ h1
    refine ⟨gens (tg.getD k 0) * u, S.mul_mem hgS hu, ?_⟩
    rw [Units.val_mul, map_mul, hgΦ, hΦ, mt_mul hMT hgi h2, h4]

theorem chkB : ∀ k < 24, k ≠ 23 → tgB.getD k 0 < 3 ∧ tpB.getD k 0 < 24 ∧
    tdB.getD (tpB.getD k 0) 0 < tdB.getD k 0 ∧
    (MTB.getD ([20, 17, 22].getD (tgB.getD k 0) 0) []).getD (tpB.getD k 0) 0 = k := by
  decide +kernel

theorem chkA : ∀ k < 24, k ≠ 23 → tgA.getD k 0 < 3 ∧ tpA.getD k 0 < 24 ∧
    tdA.getD (tpA.getD k 0) 0 < tdA.getD k 0 ∧
    (MTA.getD ([14, 13, 22].getD (tgA.getD k 0) 0) []).getD (tpA.getD k 0) 0 = k := by
  decide +kernel

theorem oneB : toA (XB.getD 23 default) = 1 := by decide +kernel
theorem oneA : toA (XA.getD 23 default) = 1 := by decide +kernel

theorem reachB : ∀ k < 24, ∃ u ∈ UB0, Φ (u : K) = toA (XB.getD k default) :=
  bfs_reach UB0 XB MTB mulOK_B gensB [20, 17, 22] 3 gensB_spec 23 oneB tgB tpB tdB chkB

theorem reachA : ∀ k < 24, ∃ u ∈ UA, Φ (u : K) = toA (XA.getD k default) :=
  bfs_reach UA XA MTA mulOK_A gensA [14, 13, 22] 3 gensA_spec 23 oneA tgA tpA tdA chkA

theorem units_ext {u v : Kˣ} (h : Φ (u : K) = Φ (v : K)) : u = v :=
  Units.ext (Φ.injective h)

theorem getD_mem {X : List V8} (hlen : X.length = 24) {k : ℕ} (hk : k < 24) :
    X.getD k default ∈ X := by
  rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

/-- A subgroup whose elements are exactly the `Φ⁻¹(toA v)`, `v` in a duplicate-free list of
length `24`, has `24` elements. -/
theorem card_eq_24 (S : Subgroup Kˣ) (X : List V8) (hlen : X.length = 24) (hnd : X.Nodup)
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default))
    (enum : ∀ u ∈ S, ∃ v ∈ X, Φ (u : K) = toA v) : Nat.card S = 24 := by
  have hf : ∀ k : Fin 24, ∃ u : S, Φ ((u : Kˣ) : K) = toA (X.getD k default) := fun k => by
    obtain ⟨u, hu, h⟩ := reach k k.2
    exact ⟨⟨u, hu⟩, h⟩
  choose f hfΦ using hf
  have hb : Function.Bijective f := by
    constructor
    · intro k k' h
      have := congrArg (fun u : S => Φ ((u : Kˣ) : K)) h
      simp only [hfΦ] at this
      have e := toA_inj this
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.2),
        List.getD_eq_getElem _ _ (by rw [hlen]; exact k'.2)] at e
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 e)
    · intro u
      obtain ⟨v, hv, hΦ⟩ := enum u u.2
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
      refine ⟨⟨i, by rw [← hlen]; exact hi⟩, Subtype.ext (units_ext ?_)⟩
      rw [hfΦ, hΦ]
      simp only [List.getD_eq_getElem _ _ hi, e]
  rw [← Nat.card_eq_of_bijective f hb, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **`|B(-1,-1,-3)₀^×| = 24`** (`ex:113`, L561). -/
theorem card_UB0 : Nat.card UB0 = 24 :=
  card_eq_24 UB0 XB XB_length XB_nodup reachB fun _ hu => enum_UB0 hu

/-- **`|A(-1,-1,-3)^×| = 24`** (`ex:113`, L561). -/
theorem card_UA : Nat.card UA = 24 :=
  card_eq_24 UA XA XA_length XA_nodup reachA fun _ hu => enum_UA hu

end CliffAuto.CasesSmall.Ex113
