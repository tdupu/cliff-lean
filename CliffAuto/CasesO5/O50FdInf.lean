import CliffAuto.CasesO5.FdInfOddball
import CliffAuto.CasesO4.O4FCor
import CliffAuto.CasesO5.NotInvariant

/-!
# The `𝒪_{5,0}` proposition at L7596: the fundamental domain of `Γ_∞`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
proposition at L7596–7598 (STATUS row "L7786-proposition"), §`sec:c5-reasonable`, proof
L7600–7602:

> A fundamental domain for the action of `Γ_∞` on `Vec(ℂ₅)` is
> `{(x₀,…,x₄): 0 ≤ x₀ ≤ 1/2, (x₁,x₂,x₃,x₄) ∈ F}`, where `F` is the domain of
> Corollary `cor:O4-F` in the coordinates `(a,b,c,d) = (x₁,x₂,x₃,x₄)`.

Main declarations: `gammaInf` (`Γ_∞` for `𝒪_{5,0}`), `Dopen` / `Dclosed` (the open domain and
the printed closed set), `prop_L7596` (the proposition). Supporting: `O50`, `unit_norm50`,
`iso50`, `piM_split`, `even_of_fix`, `phi`, `iota`, `phi_mul`, `phi_mem`, `mem_of_phi`,
`actM_phi`, `phi_CU`, `even_CU`, `e1_CU`, `tiling`, `disjoint`, `closure_Dopen`.

## Model and conventions

* `(-1,-1,-1,-1 / ℚ)` is the blade model `CliffCases.Cl 4 (fun _ => -1)` of
  `CasesO5/FdInfOddball.lean` (the paper's `Clf(W,q)`, `v² = -q(v)`, is Mathlib's
  `CliffordAlgebra (-q)`; the model is its structure-constant version). `x*` is `Cl.rev`, `x'`
  is `Cl.par`, `x̄` is `Cl.conj`. `𝒪_{5,0}` is `NotInvariant.O50` (`CasesO5/NotInvariant.lean`,
  where it is the maximal order containing `∑ i_j/2`); `𝒪_{5,0}^×` is `cliffordUnits O50`
  (`defn:CliffordGroup`).
* `Γ_∞` (`gammaInf`) is encoded exactly as in `FdInfOddball.gammaInf` and `O4FCor.gammaInf`:
  the matrices `τ_w π_u = (u, w u'; 0, u')`, `u ∈ 𝒪_{5,0}^×`, `w ∈ Vec(𝒪_{5,0})`
  (`lem:stabilizer-of-infinity`), acting on `V₅ ⊗ ℝ = ℝ⁵` (coordinates `(x₀,…,x₄)` on
  `1, i₁, …, i₄`) by `FdInfOddball.act`, `x ↦ a x a* + b a*`, which for `τ_w π_u` is
  `x ↦ u x u* + w` (`act_tau_piU50`). The identity of `PSL₂` is `γ = ±1` (`M2.IsPMOne`).
* `F` is `CasesO4.O4FCor.F` (coordinates `(a,b,c,d)` on `1, i₁, i₂, i₃` of `V₄`). The
  identification `(a,b,c,d) = (x₁,x₂,x₃,x₄)` is `Fin.tail`. It is realized algebraically by
  the embedding `φ : (-1,-1,-1 / ℚ) → (-1,-1,-1,-1 / ℚ)`, `i_k ↦ i₁ i_{k+1}`, and
  `ι(x) = φ(x) i₁` (`1 ↦ i₁`, `i_k ↦ i_{k+1}`): `φ(u) ι(x) φ(u)* = ι(u x u*)`, so `φ(u)` acts by
  `diag(1, π_u)` (`actM_phi`). This is the identification under which the printed
  coordinates `(a,b,c,d) = (x₁,…,x₄)` are correct; no relabelling of `F` is needed.

## Formal reading and divergences

* **Open vs closed domain** (as in `cor_O4_F`): "`D̄` is a fundamental domain" is read as:
  `D = {0 < x₀ < 1/2, (x₁,…,x₄) ∈ F°}` is an open fundamental domain
  (`IsOpenFundamentalDomain`, `defn:fundamentalDomain`) with `E = V₅ ⊗ ℝ`, and
  `closure D` is the printed set `{0 ≤ x₀ ≤ 1/2, (x₁,…,x₄) ∈ F}` (`closure_Dopen`). The
  standing assumptions of `defn:fundamentalDomain` ("`E` contractible, discrete orbits") are
  not part of `IsOpenFundamentalDomain` and are not proved.
* `Vec(ℂ₅)` is read as `V₅ ⊗ ℝ = ℝ⁵`; `Γ_∞` is taken in the `τ_w π_u` form and acts by the
  formula `a x a* + b a*` (valid on `Γ_∞`), as in `FdInfOddball` and `O4FCor`.
* **Proof route.** The printed proof says the units act by `(x₀, y) ↦ (det(B) x₀, B y)`, `B` in
  a group of order `576` whose `det = 1` part is the image of `𝒪₄^×`. The group orders `1152`
  and `576` and the determinant formula are not formalized. What is proved and used:
  every `u ∈ 𝒪_{5,0}^×` acts by `diag(±1, B)` (`piM_split`: the columns are orthonormal, the
  `1`-coordinates of `Vec(𝒪_{5,0})` are integers, and `π_u((i₁+⋯+i₄)/2) ∈ Vec(𝒪_{5,0})`); a
  unit with `x₀`-coefficient `+1` is even (`even_of_fix`), hence `u = φ(u')` with
  `u' ∈ 𝒪₄^×` and `B = π_{u'}` (`even_CU`, `φ(𝒪₄) = 𝒪_{5,0} ∩ even`); conversely `φ(𝒪₄^×)`
  and `i₁` (coefficient `-1`) lie in `𝒪_{5,0}^×` (`phi_CU`, `e1_CU`); and
  `Vec(𝒪_{5,0}) = ℤ ⊕ ι(Vec(𝒪₄))` is used in the two directions needed. Tiling: translate
  `x₀` into `n + [0, 1/2]`, or apply `i₁` first; then `cor:O4-F` (tiling part) on `y`.
  Disjointness: the `x₀`-coordinate forces coefficient `+1` and `w₀ = 0`; then the
  disjointness part of `cor_O4_F` for `τ_{w'} π_{u'}` gives `u' = ±1`, `w' = 0`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated; the map `φ` and the lattice identities
(`O4D` is the `pos × pos` minor of `O50D`; column `15` of `O50D` reads off `x₀` on vectors)
were found by the agent with exact rational arithmetic in Python and are re-checked by the
Lean kernel (`decide +kernel`, only on blade-level and coordinate data). The fidelity of the
statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.CasesO5.O50FdInf

open CliffCases Matrix
open CliffAuto.CasesO5.FdInfOddball

/-- `(-1,-1,-1 / ℚ)`, the algebra of `𝒪₄` (`CasesLarge/C111.lean`). -/
abbrev A4 := CliffCases.C111.A

/-! ### The order `𝒪_{5,0}` (from `CasesO5/NotInvariant.lean`) -/

/-- `𝒪_{5,0}`: the lattice `NotInvariant.O50` (maximal order containing `∑ i_j/2`). -/
abbrev O50 : AddSubgroup A := CliffAuto.CasesO5.NotInvariant.O50

/-- The inverse basis matrix of `𝒪_{5,0}`. -/
abbrev O50D := CliffAuto.CasesO5.NotInvariant.O50D

theorem mem_O50_iff (x : A) : x ∈ O50 ↔ latCheck O50D x = true :=
  (latCheck_iff _ _ CliffAuto.CasesO5.NotInvariant.O50_inv.1
    CliffAuto.CasesO5.NotInvariant.O50_inv.2 x).symm

theorem O50_isOrder : IsOrder O50 := CliffAuto.CasesO5.NotInvariant.orders.1

theorem mul_mem50 {x y : A} (hx : x ∈ O50) (hy : y ∈ O50) : x * y ∈ O50 :=
  O50_isOrder.mul_mem x y hx hy

theorem rev_mem50 {x : A} (hx : x ∈ O50) : Cl.rev x ∈ O50 := by
  have : O50 ≤ O50.comap revHom := lat_le_of_rows CliffAuto.CasesO5.NotInvariant.O50B _ fun i => by
    change Cl.rev _ ∈ O50
    rw [mem_O50_iff]; revert i; decide +kernel
  exact this hx

theorem conj_mem50 {x : A} (hx : x ∈ O50) : Cl.conj x ∈ O50 := by
  have : O50 ≤ O50.comap conjHom := lat_le_of_rows CliffAuto.CasesO5.NotInvariant.O50B _ fun i => by
    change Cl.conj _ ∈ O50
    rw [mem_O50_iff]; revert i; decide +kernel
  exact this hx

theorem blade_mem50 (c : Fin 5) : (Cl.blade (bV c).val : A) ∈ O50 := by
  rw [mem_O50_iff]; revert c; decide +kernel

/-- `(i₁ + i₂ + i₃ + i₄)/2 ∈ 𝒪_{5,0}`. -/
theorem half_mem50 : toV ![0, 1/2, 1/2, 1/2, 1/2] ∈ O50 := by
  rw [mem_O50_iff]; decide +kernel

theorem vecMul_toV_15 (w : Fin 5 → ℚ) : vecMul (Cl.coords (toV w)) O50D 15 = - w 0 := by
  have h : O50D 0 15 = -1 ∧ O50D 1 15 = 0 ∧ O50D 2 15 = 0 ∧ O50D 4 15 = 0 ∧ O50D 8 15 = 0 := by
    decide +kernel
  simp [vecMul, dotProduct, Fin.sum_univ_succ, toV, Cl.coords, Cl.mk, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2]

/-- A Clifford vector of `𝒪_{5,0}` has integer `1`-coordinate (`Vec(𝒪_{5,0}) ⊆ ℤ ⊕ ℚ⁴`). -/
theorem vec_scalar_int {x : A} (hv : Cl.IsVec x) (hx : x ∈ O50) : ∃ n : ℤ, x 0 = n := by
  rw [mem_O50_iff, latCheck, List.all_eq_true] at hx
  have h : (vecMul (Cl.coords x) O50D 15).den = 1 := by
    simpa using hx 15 (List.mem_finRange _)
  rw [← toV_ofV hv, vecMul_toV_15] at h
  obtain ⟨n, hn⟩ := int_of_den h
  exact ⟨-n, by rw [Int.cast_neg, ← hn, neg_neg]; rfl⟩

/-- `𝒪_{5,0} ∩ ℚ = ℤ`. -/
theorem scalar_int50 {q : ℚ} (h : q • (1 : A) ∈ O50) : ∃ n : ℤ, q = n := by
  have hv : Cl.IsVec (q • (1 : A)) := by
    intro k hk
    have hk0 : k.val ≠ 0 := fun h0 => absurd (h0 ▸ hk) (by decide)
    simp [Cl.smul_apply, one_apply, hk0]
  obtain ⟨n, hn⟩ := vec_scalar_int hv h
  exact ⟨n, by rw [← hn, smul_one_zero]⟩

/-! ### Clifford units of `𝒪_{5,0}` -/

theorem unit_norm50 {u : A} (hu : u ∈ cliffordUnits O50) :
    u * Cl.conj u = 1 ∧ Cl.conj u * u = 1 := by
  obtain ⟨⟨huO, y, hyO, huy, hyu⟩, ⟨q, hq⟩, -⟩ := hu
  have hcu : Cl.conj u = q • y := by
    calc Cl.conj u = y * u * Cl.conj u := by rw [hyu, Cl.one_mul]
      _ = y * (q • 1) := by rw [← mul_assoc', hq]
      _ = q • y := by rw [Cl.mul_smul, Cl.mul_one]
  have hq' : Cl.conj u * u = q • 1 := by rw [hcu, Cl.smul_mul, hyu]
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : Cl.conj u = 0 := by rw [hcu, zero_smul]
    have hu0 : u = 0 := by rw [← conj_conj u, this]; funext k; simp [conj_apply]
    rw [hu0, Cl.zero_mul] at huy
    have := congrFun huy 0
    simp [one_apply] at this
  obtain ⟨n, hn⟩ := scalar_int50 (q := q) (hq ▸ mul_mem50 huO (conj_mem50 huO))
  have hy : y = q⁻¹ • Cl.conj u := by rw [hcu, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hyy : y * Cl.conj y = q⁻¹ • (1 : A) := by
    rw [hy, conj_smul, conj_conj, Cl.smul_mul, Cl.mul_smul, hq', smul_smul, smul_smul]
    congr 1; field_simp
  obtain ⟨n', hn'⟩ := scalar_int50 (q := q⁻¹) (hyy ▸ mul_mem50 hyO (conj_mem50 hyO))
  have hpos : 0 < q := by
    have h := mul_conj_zero u
    rw [hq, smul_one_zero] at h
    rw [h]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm ?_)
    rw [← h]; exact hq0
  have hq1 : q = 1 := by
    have h1 : (n : ℚ) * n' = 1 := by rw [← hn, ← hn', mul_inv_cancel₀ hq0]
    have h2 : n * n' = 1 := by exact_mod_cast h1
    have h3 : 0 < n := by exact_mod_cast hn ▸ hpos
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
    · rw [hn, h]; simp
    · omega
  rw [hq1, one_smul] at hq hq'
  exact ⟨hq, hq'⟩

theorem rev_par50 {u : A} (hu : u ∈ cliffordUnits O50) : Cl.rev u * Cl.par u = 1 := by
  have := congrArg Cl.rev (unit_norm50 hu).2
  rwa [rev_mul, rev_conj, rev_one] at this

theorem par_rev50 {u : A} (hu : u ∈ cliffordUnits O50) : Cl.par u * Cl.rev u = 1 := by
  have := congrArg Cl.rev (unit_norm50 hu).1
  rwa [rev_mul, rev_conj, rev_one] at this

/-- `|u x u*| = |x|` on `V`. -/
theorem iso50 {u : A} (hu : u ∈ cliffordUnits O50) (w : Fin 5 → ℚ) :
    ∑ r, (piM u *ᵥ w) r ^ 2 = ∑ c, w c ^ 2 := by
  have hV : VPres u := hu.2.2
  have h1 := toV_norm (piM u *ᵥ w)
  rw [← sandwich_toV hV] at h1
  have h2 : u * toV w * Cl.rev u * Cl.conj (u * toV w * Cl.rev u) = (∑ c, w c ^ 2) • (1 : A) := by
    rw [conj_mul, conj_mul, conj_rev]
    calc u * toV w * Cl.rev u * (Cl.par u * (Cl.conj (toV w) * Cl.conj u))
        = u * toV w * (Cl.rev u * Cl.par u) * (Cl.conj (toV w) * Cl.conj u) := by
          simp only [mul_assoc']
      _ = u * (toV w * Cl.conj (toV w)) * Cl.conj u := by
          rw [rev_par50 hu, Cl.mul_one]; simp only [mul_assoc']
      _ = _ := by rw [toV_norm, Cl.mul_smul, Cl.mul_one, Cl.smul_mul, (unit_norm50 hu).1]
  rw [h1] at h2
  have := congrFun h2 0
  rwa [smul_one_zero, smul_one_zero] at this


/-! ### The embedding `φ : (-1,-1,-1 / ℚ) → (-1,-1,-1,-1 / ℚ)`, `i_k ↦ i₁ i_{k+1}` -/

theorem rs4_if : ∀ k : Fin (2 ^ 3),
    (if (grade 3 k.val * (grade 3 k.val - 1) / 2) % 2 = 0 then (1 : ℚ) else -1) =
      ![1, 1, 1, -1, 1, -1, -1, -1] k := by
  decide +kernel

theorem ps4_if : ∀ k : Fin (2 ^ 3),
    (if grade 3 k.val % 2 = 0 then (1 : ℚ) else -1) = ![1, -1, -1, 1, -1, 1, 1, -1] k := by
  decide +kernel

theorem rev4_apply (x : A4) (k : Fin (2 ^ 3)) :
    Cl.rev x k = ![1, 1, 1, -1, 1, -1, -1, -1] k * x k := by
  rw [← rs4_if]; unfold Cl.rev; split_ifs <;> ring

theorem par4_apply (x : A4) (k : Fin (2 ^ 3)) :
    Cl.par x k = ![1, -1, -1, 1, -1, 1, 1, -1] k * x k := by
  rw [← ps4_if]; unfold Cl.par; split_ifs <;> ring

/-- In `(-1,-1,-1 / ℚ)`: `(x̄)' = x*`. -/
theorem par_conj4 (x : A4) : Cl.par (Cl.conj x) = Cl.rev x := by
  funext k; simp only [Cl.conj, rev4_apply, par4_apply]; fin_cases k <;> simp

/-- `φ`: the blade `i_S` of `(-1,-1,-1 / ℚ)` goes to the blade `φ(i_S)` of `(-1,-1,-1,-1 / ℚ)`
with `φ(i_k) = i₁ i_{k+1}` (all signs are `+1`; bitmasks `0,1,…,7 ↦ 0,3,5,6,9,10,12,15`). -/
def phi (x : A4) : A := Cl.mk ![x 0, 0, 0, x 1, 0, x 2, x 3, 0, 0, x 4, x 5, 0, x 6, 0, 0, x 7]

/-- The inverse of `φ` on the even part. -/
def phinv (y : A) : A4 := Cl.mk ![y 0, y 3, y 5, y 6, y 9, y 10, y 12, y 15]

/-- `ι(x) = φ(x) i₁` (`iota_eq`). -/
def iota (x : A4) : A := Cl.mk ![0, x 0, x 1, 0, x 2, 0, 0, x 3, x 4, 0, 0, x 5, 0, x 6, x 7, 0]

theorem phi_add (x y : A4) : phi (x + y) = phi x + phi y := by
  funext k; rw [Cl.add_apply]; fin_cases k <;> simp [phi, Cl.mk]

theorem phi_smul (c : ℚ) (x : A4) : phi (c • x) = c • phi x := by
  funext k; rw [Cl.smul_apply]; fin_cases k <;> simp [phi, Cl.mk]

theorem iota_add (x y : A4) : iota (x + y) = iota x + iota y := by
  funext k; rw [Cl.add_apply]; fin_cases k <;> simp [iota, Cl.mk]

theorem iota_smul (c : ℚ) (x : A4) : iota (c • x) = c • iota x := by
  funext k; rw [Cl.smul_apply]; fin_cases k <;> simp [iota, Cl.mk]

theorem par4_add (x y : A4) : Cl.par (x + y) = Cl.par x + Cl.par y := by
  funext k; simp only [par4_apply, Cl.add_apply]; ring

theorem par4_smul (c : ℚ) (x : A4) : Cl.par (c • x) = c • Cl.par x := by
  funext k; simp only [par4_apply, Cl.smul_apply]; ring

/-- `φ` as a `ℚ`-linear map. -/
def phiL : A4 →ₗ[ℚ] A := ⟨⟨phi, phi_add⟩, phi_smul⟩

/-- `ι` as a `ℚ`-linear map. -/
def iotaL : A4 →ₗ[ℚ] A := ⟨⟨iota, iota_add⟩, iota_smul⟩

/-- `x ↦ x'` on `(-1,-1,-1 / ℚ)` as a `ℚ`-linear map. -/
def par4L : A4 →ₗ[ℚ] A4 := ⟨⟨Cl.par, par4_add⟩, par4_smul⟩

/-- Left multiplication as a `ℚ`-linear map. -/
def lmulL {m : ℕ} {g : Fin m → ℤ} (a : Cl m g) : Cl m g →ₗ[ℚ] Cl m g :=
  ⟨⟨fun x => a * x, Cl.mul_add a⟩, fun c x => Cl.mul_smul c a x⟩

/-- Right multiplication as a `ℚ`-linear map. -/
def rmulL {m : ℕ} {g : Fin m → ℤ} (b : Cl m g) : Cl m g →ₗ[ℚ] Cl m g :=
  ⟨⟨fun x => x * b, fun x y => Cl.add_mul x y b⟩, fun c x => Cl.smul_mul c x b⟩

/-- Two `ℚ`-linear maps on `(-1,-1,-1 / ℚ)` agreeing on the blades agree. -/
theorem ext_blades {M : Type*} [AddCommGroup M] [Module ℚ M] (f g : A4 →ₗ[ℚ] M)
    (h : ∀ a : Fin (2 ^ 3), f (Cl.blade a.val) = g (Cl.blade a.val)) (x : A4) : f x = g x := by
  rw [Cl.eq_sum_blade x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul, h]

/-- Bitmask of `φ(i_S)`. -/
def pos : Fin (2 ^ 3) → Fin (2 ^ 4) := ![0, 3, 5, 6, 9, 10, 12, 15]

theorem phi_blade : ∀ a : Fin (2 ^ 3), phi (Cl.blade a.val) = Cl.blade (pos a).val := by
  decide +kernel

theorem iota_blade : ∀ a : Fin (2 ^ 3), iota (Cl.blade a.val) = Cl.blade (pos a ^^^ 1).val := by
  decide +kernel

theorem par4_blade : ∀ a : Fin (2 ^ 3),
    Cl.par (Cl.blade a.val : A4) = (![1, -1, -1, 1, -1, 1, 1, -1] a : ℚ) • Cl.blade a.val := by
  decide +kernel

/-- The structure constants match: `φ` is multiplicative on blades. -/
theorem coef_pos : ∀ a b : Fin (2 ^ 3), bladeCoef 3 C111.G a.val b.val =
    bladeCoef 4 G (pos a).val (pos b).val ∧ pos (a ^^^ b) = pos a ^^^ pos b := by
  decide +kernel

theorem coef_e1 : ∀ a : Fin (2 ^ 3), bladeCoef 4 G (pos a).val (1 : Fin (2 ^ 4)).val = 1 ∧
    bladeCoef 4 G (1 : Fin (2 ^ 4)).val (pos a).val = (![1, -1, -1, 1, -1, 1, 1, -1] a : ℚ) ∧
    (1 : Fin (2 ^ 4)) ^^^ pos a = pos a ^^^ 1 := by
  decide +kernel

theorem phi_blades (a b : Fin (2 ^ 3)) :
    phi (Cl.blade a.val * Cl.blade b.val) = phi (Cl.blade a.val) * phi (Cl.blade b.val) := by
  rw [blade_mul_blade, phi_smul, phi_blade, phi_blade, phi_blade, blade_mul_blade,
    (coef_pos a b).1, (coef_pos a b).2]

/-- `φ` is multiplicative. -/
theorem phi_mul (x y : A4) : phi (x * y) = phi x * phi y := by
  have h1 : ∀ a : Fin (2 ^ 3), ∀ y : A4,
      phi (Cl.blade a.val * y) = phi (Cl.blade a.val) * phi y := fun a y =>
    ext_blades (phiL.comp (lmulL (Cl.blade a.val))) ((lmulL (phi (Cl.blade a.val))).comp phiL)
      (fun b => phi_blades a b) y
  exact ext_blades (phiL.comp (rmulL y)) ((rmulL (phi y)).comp phiL) (fun a => h1 a y) x

theorem phi_one : phi 1 = 1 := by funext k; fin_cases k <;> rfl

theorem phinv_phi (x : A4) : phinv (phi x) = x := by funext k; fin_cases k <;> rfl

theorem phi_injective : Function.Injective phi := fun x y h => by
  rw [← phinv_phi x, h, phinv_phi]

theorem phi_phinv {y : A} (h : Cl.par y = y) : phi (phinv y) = y := by
  funext k
  have := congrFun h k
  rw [par_apply] at this
  fin_cases k <;> simp [phi, phinv, Cl.mk, ps] at this ⊢ <;> linarith

theorem par_phi (x : A4) : Cl.par (phi x) = phi x := by
  funext k; rw [par_apply]; fin_cases k <;> simp [phi, Cl.mk, ps]

theorem rev_phi (x : A4) : Cl.rev (phi x) = phi (Cl.conj x) := by
  funext k
  rw [rev_apply]
  fin_cases k <;> simp [phi, Cl.mk, rs, Cl.conj, rev4_apply, par4_apply]

theorem conj_phi (x : A4) : Cl.conj (phi x) = phi (Cl.conj x) := by
  unfold Cl.conj; rw [par_phi]; exact rev_phi x

theorem iota_blades (a : Fin (2 ^ 3)) :
    phi (Cl.blade a.val) * Cl.blade 1 = iota (Cl.blade a.val) := by
  rw [phi_blade, iota_blade]
  refine (blade_mul_blade (m := 4) (g := G) (pos a) 1).trans ?_
  rw [(coef_e1 a).1, one_smul]

/-- `ι(x) = φ(x) i₁`. -/
theorem iota_eq (x : A4) : phi x * Cl.blade 1 = iota x :=
  ext_blades ((rmulL (Cl.blade 1)).comp phiL) iotaL iota_blades x

theorem e1_blades (a : Fin (2 ^ 3)) :
    Cl.blade 1 * phi (Cl.blade a.val) = iota (Cl.par (Cl.blade a.val)) := by
  rw [phi_blade, par4_blade, iota_smul, iota_blade]
  refine (blade_mul_blade (m := 4) (g := G) 1 (pos a)).trans ?_
  rw [(coef_e1 a).2.1, (coef_e1 a).2.2]

/-- `i₁ φ(x) = φ(x') i₁`. -/
theorem e1_phi (x : A4) : Cl.blade 1 * phi x = phi (Cl.par x) * Cl.blade 1 := by
  rw [iota_eq]
  exact ext_blades ((lmulL (Cl.blade 1)).comp phiL) (iotaL.comp par4L) e1_blades x


/-! ### `φ(𝒪₄) = 𝒪_{5,0} ∩ (even part)` -/

theorem phi_mem {x : A4} (hx : x ∈ C111.O4) : phi x ∈ O50 := by
  have : C111.O4 ≤ O50.comap phiL.toAddMonoidHom := lat_le_of_rows C111.O4B _ fun i => by
    change phi _ ∈ O50
    rw [mem_O50_iff]; revert i; decide +kernel
  exact this hx

/-- The coordinates of `φ(x)` in the basis of `𝒪_{5,0}` at the positions `pos j` are the
coordinates of `x` in the basis of `𝒪₄` (`O4D` is the `pos × pos` minor of `O50D`). -/
theorem vecMul_phi (x : A4) (j : Fin (2 ^ 3)) :
    vecMul (Cl.coords (phi x)) O50D (pos j) = vecMul (Cl.coords x) C111.O4D j := by
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_succ, phi, Cl.coords, Cl.mk, pos,
    CliffAuto.CasesO5.NotInvariant.O50D, C111.O4D]

theorem mem_of_phi {x : A4} (h : phi x ∈ O50) : x ∈ C111.O4 := by
  rw [C111.mem_O4_iff, latCheck, List.all_eq_true]
  rw [mem_O50_iff, latCheck, List.all_eq_true] at h
  intro j _
  have := h (pos j) (List.mem_finRange _)
  simp only [decide_eq_true_eq] at this ⊢
  rwa [vecMul_phi] at this

/-! ### `x ↦ φ(u) x φ(u)*` on `V₅ = ℚ ⊕ ι(V₄)` -/

theorem bV_succ_eq : ∀ j : Fin 4,
    (Cl.blade (bV j.succ).val : A) = iota (Cl.blade (![0, 1, 2, 4] j)) := by
  decide +kernel

/-- `φ(u) ι(e_j) φ(u)* = ι(u e_j u*)` for the basis `e_j ∈ {1, i₁, i₂, i₃}` of `V₄`. -/
theorem sandwich_phi_succ (u : A4) (j : Fin 4) :
    phi u * Cl.blade (bV j.succ).val * Cl.rev (phi u) =
      iota (u * Cl.blade (![0, 1, 2, 4] j) * Cl.rev u) := by
  rw [bV_succ_eq, ← iota_eq, ← iota_eq, rev_phi]
  calc phi u * (phi (Cl.blade (![0, 1, 2, 4] j)) * Cl.blade 1) * phi (Cl.conj u)
      = phi u * phi (Cl.blade (![0, 1, 2, 4] j)) * (Cl.blade 1 * phi (Cl.conj u)) := by
        simp only [mul_assoc']
    _ = _ := by rw [e1_phi, par_conj4, phi_mul, phi_mul]; simp only [mul_assoc']

theorem sandwich_phi_zero (u : A4) :
    phi u * Cl.blade (bV 0).val * Cl.rev (phi u) = phi (u * Cl.conj u) := by
  rw [show (Cl.blade (bV 0).val : A) = 1 from rfl, Cl.mul_one, rev_phi, phi_mul]

theorem piM_phi_col0 (u : A4) (r : Fin 5) : piM (phi u) r 0 = phi (u * Cl.conj u) (bV r) := by
  unfold piM; rw [sandwich_phi_zero]

theorem piM_phi_succ (u : A4) (r : Fin 5) (j : Fin 4) :
    piM (phi u) r j.succ = iota (u * Cl.blade (![0, 1, 2, 4] j) * Cl.rev u) (bV r) := by
  unfold piM; rw [sandwich_phi_succ]

theorem iota_bV_zero (z : A4) : iota z (bV 0) = 0 := rfl

theorem iota_bV_succ (z : A4) (i : Fin 4) :
    iota z (bV i.succ) = Cl.coords z (![0, 1, 2, 4] i) := by
  fin_cases i <;> rfl

theorem phi_one_bV (r : Fin 5) : phi 1 (bV r) = if r = 0 then 1 else 0 := by
  fin_cases r <;> rfl

/-- **`x ↦ φ(u) x φ(u)*` is `diag(1, π_u)`** on `V₅ ⊗ ℝ = ℝ × ℝ⁴`, `(x₁, …, x₄) = (a, b, c, d)`. -/
theorem actM_phi {u : A4} (hq : u * Cl.conj u = 1) (z : Fin 5 → ℝ) :
    actM (phi u) z = Fin.cons (z 0) (CliffAuto.CasesO4.O4FCor.piR u *ᵥ Fin.tail z) := by
  funext r
  refine Fin.cases ?_ (fun i => ?_) r
  · simp only [actM]
    rw [Fin.sum_univ_succ]
    simp only [piM_phi_col0, piM_phi_succ, hq, phi_one_bV, iota_bV_zero]
    simp
  · simp only [actM]
    rw [Fin.sum_univ_succ]
    simp only [piM_phi_col0, piM_phi_succ, hq, phi_one_bV, iota_bV_succ]
    simp [mulVec, dotProduct, CliffAuto.CasesO4.O4FCor.piR, C111.piMat, Fin.tail]

theorem isVec_blade4 : ∀ j : Fin 4, Cl.IsVec (Cl.blade (![0, 1, 2, 4] j) : A4) := by
  decide +kernel

theorem iota_isVec {z : A4} (hz : Cl.IsVec z) : Cl.IsVec (iota z) := by
  obtain ⟨h3, h5, h6, h7⟩ := (CliffAuto.CasesO4.O4FCor.isVec_iff z).1 hz
  intro k hk
  fin_cases k <;> first | exact absurd hk (by decide) | rfl | exact h3 | exact h5 | exact h6 |
    exact h7

theorem isVec_of_iota {z : A4} (h : Cl.IsVec (iota z)) : Cl.IsVec z :=
  (CliffAuto.CasesO4.O4FCor.isVec_iff z).2
    ⟨h 7 (by decide), h 11 (by decide), h 13 (by decide), h 14 (by decide)⟩

theorem isVec_smul_one (q : ℚ) : Cl.IsVec (q • (1 : A)) := by
  intro k hk
  have hk0 : k.val ≠ 0 := fun h0 => absurd (h0 ▸ hk) (by decide)
  simp [Cl.smul_apply, one_apply, hk0]

theorem vpres_phi {u : A4} {q : ℚ} (hq : u * Cl.conj u = q • 1)
    (hV : ∀ v : A4, Cl.IsVec v → Cl.IsVec (u * v * Cl.rev u)) : VPres (phi u) := by
  refine vpres_of_blades fun c => ?_
  refine Fin.cases ?_ (fun j => ?_) c
  · rw [sandwich_phi_zero, hq, phi_smul, phi_one]; exact isVec_smul_one q
  · rw [sandwich_phi_succ]; exact iota_isVec (hV _ (isVec_blade4 j))

/-- `φ` maps Clifford units of `𝒪₄` to Clifford units of `𝒪_{5,0}`. -/
theorem phi_CU {u : A4} (hu : u ∈ cliffordUnits C111.O4) :
    phi u ∈ cliffordUnits O50 ∧ u * Cl.conj u = 1 := by
  obtain ⟨⟨huO, y, hyO, huy, hyu⟩, ⟨q, hq⟩, hV⟩ := hu
  have hCU : phi u ∈ cliffordUnits O50 :=
    ⟨⟨phi_mem huO, phi y, phi_mem hyO, by rw [← phi_mul, huy, phi_one],
      by rw [← phi_mul, hyu, phi_one]⟩,
      ⟨q, by rw [conj_phi, ← phi_mul, hq, phi_smul, phi_one]⟩, vpres_phi hq hV⟩
  refine ⟨hCU, phi_injective ?_⟩
  rw [phi_mul, ← conj_phi, (unit_norm50 hCU).1, phi_one]

/-- An even Clifford unit of `𝒪_{5,0}` is `φ` of a Clifford unit of `𝒪₄`. -/
theorem even_CU {u : A} (hu : u ∈ cliffordUnits O50) (hp : Cl.par u = u) :
    phinv u ∈ cliffordUnits C111.O4 ∧ phi (phinv u) = u := by
  have hφ : phi (phinv u) = u := phi_phinv hp
  obtain ⟨h1, h2⟩ := unit_norm50 hu
  have hc : phi (Cl.conj (phinv u)) = Cl.conj u := by rw [← conj_phi, hφ]
  have hr : phi (Cl.conj (phinv u)) = Cl.rev u := by rw [← rev_phi, hφ]
  have e1 : phinv u * Cl.conj (phinv u) = 1 :=
    phi_injective (by rw [phi_mul, hφ, hc, h1, phi_one])
  have e2 : Cl.conj (phinv u) * phinv u = 1 :=
    phi_injective (by rw [phi_mul, hφ, hc, h2, phi_one])
  refine ⟨⟨⟨mem_of_phi (hφ ▸ hu.1.1), Cl.conj (phinv u), mem_of_phi (hc ▸ conj_mem50 hu.1.1),
    e1, e2⟩, ⟨1, by rw [e1, one_smul]⟩, fun v hv => isVec_of_iota ?_⟩, hφ⟩
  rw [← iota_eq, phi_mul, phi_mul, ← par_conj4, hφ]
  have key : u * phi v * phi (Cl.par (Cl.conj (phinv u))) * Cl.blade 1 =
      u * iota v * Cl.rev u := by
    calc u * phi v * phi (Cl.par (Cl.conj (phinv u))) * Cl.blade 1
        = u * phi v * (phi (Cl.par (Cl.conj (phinv u))) * Cl.blade 1) := by rw [mul_assoc']
      _ = u * phi v * (Cl.blade 1 * Cl.rev u) := by rw [← e1_phi, hr]
      _ = u * (phi v * Cl.blade 1) * Cl.rev u := by simp only [mul_assoc']
      _ = u * iota v * Cl.rev u := by rw [iota_eq]
  rw [key]
  exact hu.2.2 _ (iota_isVec hv)


/-! ### Clifford units of `𝒪_{5,0}` preserve the splitting `V = ℚ·1 ⊕ span(i₁, …, i₄)` -/

theorem col_norm {u : A} (hu : u ∈ cliffordUnits O50) (c : Fin 5) :
    ∑ r, piM u r c ^ 2 = 1 := by
  have := iso50 hu (Pi.single c 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

theorem col_orth {u : A} (hu : u ∈ cliffordUnits O50) {c c' : Fin 5} (hne : c ≠ c') :
    ∑ r, piM u r c * piM u r c' = 0 := by
  have h := iso50 hu (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ))
  have hrhs : ∑ k, (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ) : Fin 5 → ℚ) k ^ 2 = 2 := by
    rw [Finset.sum_eq_add_of_mem c c' (Finset.mem_univ _) (Finset.mem_univ _) hne]
    · simp [hne, Ne.symm hne]; norm_num
    · intro k _ hk; simp [hk.1, hk.2]
  have hv : ∀ r, (piM u *ᵥ (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ))) r =
      piM u r c + piM u r c' := by
    intro r; simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_add]
  simp only [hv, hrhs] at h
  have e : ∑ r, (piM u r c + piM u r c') ^ 2 = ∑ r, piM u r c ^ 2 +
      2 * ∑ r, piM u r c * piM u r c' + ∑ r, piM u r c' ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [e, col_norm hu, col_norm hu] at h
  linarith

theorem piM_orth {u : A} (hu : u ∈ cliffordUnits O50) : (piM u)ᵀ * piM u = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  split_ifs with h
  · subst h; simpa [sq] using col_norm hu c
  · exact col_orth hu h

theorem row0_norm {u : A} (hu : u ∈ cliffordUnits O50) : ∑ c, piM u 0 c ^ 2 = 1 := by
  have h : piM u * (piM u)ᵀ = 1 := mul_eq_one_comm.mp (piM_orth hu)
  have h2 : (piM u * (piM u)ᵀ) 0 0 = (1 : Matrix (Fin 5) (Fin 5) ℚ) 0 0 := by rw [h]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  simpa [sq] using h2

theorem row0_int {u : A} (hu : u ∈ cliffordUnits O50) (c : Fin 5) : ∃ n : ℤ, piM u 0 c = n :=
  vec_scalar_int (hu.2.2 _ (isVec_blade c))
    (mul_mem50 (mul_mem50 hu.1.1 (blade_mem50 c)) (rev_mem50 hu.1.1))

theorem half_int {u : A} (hu : u ∈ cliffordUnits O50) :
    ∃ n : ℤ, (piM u 0 1 + piM u 0 2 + piM u 0 3 + piM u 0 4) / 2 = n := by
  have hm : u * toV ![0, 1/2, 1/2, 1/2, 1/2] * Cl.rev u ∈ O50 :=
    mul_mem50 (mul_mem50 hu.1.1 half_mem50) (rev_mem50 hu.1.1)
  rw [sandwich_toV hu.2.2] at hm
  obtain ⟨n, hn⟩ := vec_scalar_int (isVec_toV _) hm
  refine ⟨n, ?_⟩
  rw [← hn]
  change _ = (piM u *ᵥ ![0, 1/2, 1/2, 1/2, 1/2]) 0
  simp [mulVec, dotProduct, Fin.sum_univ_five]
  ring

/-- Every Clifford unit of `𝒪_{5,0}` acts on `V` by `diag(±1, B)`. -/
theorem piM_split {u : A} (hu : u ∈ cliffordUnits O50) :
    (piM u 0 0 = 1 ∨ piM u 0 0 = -1) ∧ (∀ r, r ≠ 0 → piM u r 0 = 0) ∧
      (∀ c, c ≠ 0 → piM u 0 c = 0) := by
  obtain ⟨t, ht, hrest⟩ :=
    unit_vec5 (fun c => piM u 0 c) (fun c => row0_int hu c) (row0_norm hu)
  have ht0 : t = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := half_int hu
    have hs : piM u 0 1 + piM u 0 2 + piM u 0 3 + piM u 0 4 = 1 ∨
        piM u 0 1 + piM u 0 2 + piM u 0 3 + piM u 0 4 = -1 := by
      fin_cases t
      · exact absurd rfl hne
      · rw [hrest 2 (by decide), hrest 3 (by decide), hrest 4 (by decide)]; simpa using ht
      · rw [hrest 1 (by decide), hrest 3 (by decide), hrest 4 (by decide)]; simpa using ht
      · rw [hrest 1 (by decide), hrest 2 (by decide), hrest 4 (by decide)]; simpa using ht
      · rw [hrest 1 (by decide), hrest 2 (by decide), hrest 3 (by decide)]; simpa using ht
    have h2 : (2 * n : ℤ) = 1 ∨ (2 * n : ℤ) = -1 := by
      rcases hs with h | h
      · left; rw [h] at hn; exact_mod_cast (by linarith : (2 * n : ℚ) = 1)
      · right; rw [h] at hn; exact_mod_cast (by linarith : (2 * n : ℚ) = -1)
    omega
  subst ht0
  refine ⟨ht, fun r hr => ?_, hrest⟩
  have h00 : piM u 0 0 ^ 2 = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  have e := Finset.add_sum_erase Finset.univ (fun s => piM u s 0 ^ 2) (Finset.mem_univ 0)
  rw [col_norm hu 0, h00] at e
  have h0 : ∑ s ∈ Finset.univ.erase 0, piM u s 0 ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 r
    (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- A Clifford unit of `𝒪_{5,0}` fixing `1` is even. -/
theorem even_of_fix {u : A} (hu : u ∈ cliffordUnits O50) (h00 : piM u 0 0 = 1)
    (hcol : ∀ r, r ≠ 0 → piM u r 0 = 0) : Cl.par u = u := by
  have h1 : u * Cl.rev u = 1 := by
    have h := sandwich_toV hu.2.2 (fun r => if r = 0 then 1 else 0)
    have e0 : toV (fun r => if r = 0 then (1 : ℚ) else 0) = (1 : A) := by
      rw [toV_single, one_smul]; rfl
    have e1 : (piM u *ᵥ fun r => if r = 0 then (1 : ℚ) else 0) =
        fun r => if r = 0 then (1 : ℚ) else 0 := by
      funext r
      simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      by_cases hr : r = 0
      · subst hr; simp [h00]
      · simp [hcol r hr, hr]
    rw [e1, e0, Cl.mul_one] at h
    exact h
  have h2 : Cl.rev u = Cl.conj u := by
    calc Cl.rev u = Cl.conj u * u * Cl.rev u := by rw [(unit_norm50 hu).2, Cl.one_mul]
      _ = Cl.conj u := by rw [← mul_assoc', h1, Cl.mul_one]
  funext k
  have := congrFun h2 k
  rw [rev_apply, conj_apply] at this
  rw [par_apply]
  fin_cases k <;> simp [rs, ps] at this ⊢ <;> linarith

/-! ### The unit `i₁` -/

/-- The signs of `x ↦ i₁ x i₁*` on `1, i₁, …, i₄`. -/
def sgn1 : Fin 5 → ℚ := ![-1, -1, 1, 1, 1]

theorem e1_coef : ∀ c : Fin 5, bladeCoef 4 G (1 : Fin (2 ^ 4)).val (bV c).val *
    bladeCoef 4 G ((1 : Fin (2 ^ 4)) ^^^ bV c).val (1 : Fin (2 ^ 4)).val = sgn1 c ∧
    (1 : Fin (2 ^ 4)) ^^^ bV c ^^^ 1 = bV c := by
  decide +kernel

theorem rev_e1 : Cl.rev (Cl.blade 1 : A) = Cl.blade 1 := by decide +kernel

theorem conj_e1 : Cl.conj (Cl.blade 1 : A) = (-1 : ℚ) • Cl.blade 1 := by decide +kernel

theorem e1_sq : (Cl.blade 1 : A) * Cl.blade 1 = (-1 : ℚ) • 1 := by
  refine (blade_mul_blade (m := 4) (g := G) 1 1).trans ?_
  decide +kernel

theorem e1_sandwich (c : Fin 5) :
    (Cl.blade 1 : A) * Cl.blade (bV c).val * Cl.rev (Cl.blade 1) = sgn1 c • Cl.blade (bV c).val := by
  rw [rev_e1]
  change (Cl.blade (1 : Fin (2 ^ 4)).val * Cl.blade (bV c).val : A) * Cl.blade (1 : Fin (2 ^ 4)).val = _
  rw [blade_mul_blade, Cl.smul_mul, blade_mul_blade, smul_smul, (e1_coef c).1, (e1_coef c).2]

theorem e1_conj : (Cl.blade 1 : A) * Cl.conj (Cl.blade 1) = 1 := by
  rw [conj_e1, Cl.mul_smul, e1_sq, smul_smul]; norm_num

theorem conj_e1_mul : Cl.conj (Cl.blade 1 : A) * Cl.blade 1 = 1 := by
  rw [conj_e1, Cl.smul_mul, e1_sq, smul_smul]; norm_num

theorem isVec_smul_blade (q : ℚ) (c : Fin 5) : Cl.IsVec (q • (Cl.blade (bV c).val : A)) := by
  intro k hk; rw [Cl.smul_apply, isVec_blade c k hk, mul_zero]

theorem e1_vpres : VPres (Cl.blade 1 : A) :=
  vpres_of_blades fun c => by rw [e1_sandwich]; exact isVec_smul_blade _ c

theorem e1_CU : (Cl.blade 1 : A) ∈ cliffordUnits O50 :=
  ⟨⟨blade_mem50 1, _, conj_mem50 (blade_mem50 1), e1_conj, conj_e1_mul⟩,
    ⟨1, by rw [e1_conj, one_smul]⟩, e1_vpres⟩

theorem blade_bV : ∀ r c : Fin 5, (Cl.blade (bV c).val : A) (bV r) = if r = c then 1 else 0 := by
  decide +kernel

theorem piM_e1 (r c : Fin 5) : piM (Cl.blade 1 : A) r c = if r = c then sgn1 c else 0 := by
  unfold piM; rw [e1_sandwich, Cl.smul_apply, blade_bV]; split_ifs <;> simp

theorem actM_e1 (z : Fin 5 → ℝ) : actM (Cl.blade 1 : A) z = fun r => (sgn1 r : ℝ) * z r := by
  funext r
  simp only [actM, piM_e1]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem ofV_e1 {w : A} (hw : Cl.IsVec w) :
    ofV ((Cl.blade 1 : A) * w * Cl.rev (Cl.blade 1)) = fun r => sgn1 r * ofV w r := by
  rw [← toV_ofV hw, sandwich_toV e1_vpres, ofV_toV, ofV_toV]
  funext r; simp [mulVec, dotProduct, piM_e1]

theorem mul_mem_CU50 {u v : A} (hu : u ∈ cliffordUnits O50) (hv : v ∈ cliffordUnits O50) :
    u * v ∈ cliffordUnits O50 := by
  have e1 : u * v * (Cl.conj v * Cl.conj u) = 1 := by
    calc u * v * (Cl.conj v * Cl.conj u) = u * (v * Cl.conj v) * Cl.conj u := by
          simp only [mul_assoc']
      _ = 1 := by rw [(unit_norm50 hv).1, Cl.mul_one, (unit_norm50 hu).1]
  have e2 : Cl.conj v * Cl.conj u * (u * v) = 1 := by
    calc Cl.conj v * Cl.conj u * (u * v) = Cl.conj v * (Cl.conj u * u) * v := by
          simp only [mul_assoc']
      _ = 1 := by rw [(unit_norm50 hu).2, Cl.mul_one, (unit_norm50 hv).2]
  refine ⟨⟨mul_mem50 hu.1.1 hv.1.1, Cl.conj v * Cl.conj u,
    mul_mem50 (conj_mem50 hv.1.1) (conj_mem50 hu.1.1), e1, e2⟩, ⟨1, ?_⟩,
    vpres_mul hu.2.2 hv.2.2⟩
  rw [conj_mul, e1, one_smul]


/-! ### `Γ_∞`, its action, and the domain -/

local notation "F4" => CliffAuto.CasesO4.O4FCor.F

/-- `Γ_∞ ⊂ PSL₂(𝒪_{5,0})`, through its representing matrices `τ_w π_u = (u, w u'; 0, u')`,
`w ∈ Vec(𝒪_{5,0})`, `u ∈ 𝒪_{5,0}^×` (`lem:stabilizer-of-infinity`; same encoding as
`FdInfOddball.gammaInf` and `O4FCor.gammaInf`). It acts on `V₅ ⊗ ℝ` by `FdInfOddball.act`. -/
def gammaInf : Set (M2 4 G) :=
  {γ | ∃ u ∈ cliffordUnits O50, ∃ w : A, Cl.IsVec w ∧ w ∈ O50 ∧ γ = M2.tau w * M2.piU u}

theorem act_tau_piU50 {u : A} (hu : u ∈ cliffordUnits O50) (w : A) (x : Fin 5 → ℝ) :
    act (M2.tau w * M2.piU u) x = fun r => actM u x r + (ofV w r : ℝ) := by
  rw [tau_mul_piU]
  funext r
  simp only [act, actM]
  rw [← mul_assoc', par_rev50 hu, Cl.mul_one]

/-- The open domain: `0 < x₀ < 1/2` and `(x₁, x₂, x₃, x₄) ∈ F°`, where `F°` is the interior of
the domain `F` of `cor:O4-F` in the coordinates `(a, b, c, d) = (x₁, x₂, x₃, x₄)`. -/
def Dopen : Set (Fin 5 → ℝ) := {x | x 0 ∈ Set.Ioo 0 (1 / 2) ∧ Fin.tail x ∈ interior F4}

/-- The printed (closed) domain `{0 ≤ x₀ ≤ 1/2, (x₁, x₂, x₃, x₄) ∈ F}`. -/
def Dclosed : Set (Fin 5 → ℝ) := {x | x 0 ∈ Set.Icc 0 (1 / 2) ∧ Fin.tail x ∈ F4}

/-- `x ↦ (x₀, (x₁, …, x₄))`. -/
def split5 : (Fin 5 → ℝ) ≃ₜ ℝ × (Fin 4 → ℝ) :=
  (Fin.consEquivL ℝ (fun _ : Fin 5 => ℝ)).symm.toHomeomorph

theorem Dopen_eq : Dopen = split5 ⁻¹' (Set.Ioo 0 (1 / 2) ×ˢ interior F4) := rfl

theorem Dclosed_eq : Dclosed = split5 ⁻¹' (Set.Icc 0 (1 / 2) ×ˢ F4) := rfl

theorem isOpen_Dopen : IsOpen Dopen := by
  rw [Dopen_eq]; exact (isOpen_Ioo.prod isOpen_interior).preimage split5.continuous

/-- `D̄ = closure D` is the printed set. -/
theorem closure_Dopen : closure Dopen = Dclosed := by
  rw [Dopen_eq, ← split5.preimage_closure, closure_prod_eq, closure_Ioo (by norm_num),
    CliffAuto.CasesO4.O4FCor.closure_interior_F, Dclosed_eq]

/-! ### Tiling -/

theorem tau_mul_piU4 (u w : A4) :
    M2.tau w * M2.piU u = (⟨u, w * Cl.par u, 0, Cl.par u⟩ : M2 3 C111.G) := by
  show (⟨1 * u + w * 0, 1 * 0 + w * Cl.par u, 0 * u + 1 * 0, 0 * 0 + 1 * Cl.par u⟩ :
    M2 3 C111.G) = _
  simp only [Cl.one_mul, Cl.mul_zero, Cl.zero_mul, add_zero, zero_add]

theorem ofV_add (a b : A) (r : Fin 5) : ofV (a + b) r = ofV a r + ofV b r := rfl

theorem ofV_iota_zero (z : A4) : ofV (iota z) 0 = 0 := rfl

theorem ofV_iota_succ (z : A4) (i : Fin 4) :
    (ofV (iota z) i.succ : ℝ) = CliffAuto.CasesO4.O4FCor.ofV z i := by
  fin_cases i <;> rfl

theorem ofV_one_smul (n : ℚ) (r : Fin 5) : ofV (n • (1 : A)) r = if r = 0 then n else 0 := by
  fin_cases r <;> simp [ofV, bV, one_apply]

/-- Points with `x₀ ∈ n + [0, 1/2]` are covered, using `τ_{n + ι(w')} π_{φ(u')}`. -/
theorem tiling_half (x : Fin 5 → ℝ) (n : ℤ) (h0 : 0 ≤ x 0 - n) (h1 : x 0 - n ≤ 1 / 2) :
    ∃ γ ∈ gammaInf, ∃ y ∈ Dclosed, act γ y = x := by
  obtain ⟨γ', hγ', y', hy', hγy'⟩ :=
    CliffAuto.CasesO4.O4FCor.cor_O4_F.2.2.2.1 (Fin.tail x) trivial
  obtain ⟨u', hu', w', hw'v, hw'O, rfl⟩ := hγ'
  obtain ⟨-, -, -, hpr, -, -⟩ := CliffAuto.CasesO4.O4FCor.unit_facts hu'
  rw [CliffAuto.CasesO4.O4FCor.act_tau_piU hpr] at hγy'
  obtain ⟨hCU, hq⟩ := phi_CU hu'
  set w : A := (n : ℚ) • (1 : A) + iota w' with hw
  have hwv : Cl.IsVec w := by
    intro k hk
    rw [hw, Cl.add_apply, isVec_smul_one _ k hk, iota_isVec hw'v k hk, add_zero]
  have hwO : w ∈ O50 := by
    refine O50.add_mem ?_ ?_
    · rw [show ((n : ℚ) • (1 : A)) = n • (1 : A) from Int.cast_smul_eq_zsmul ℚ n 1]
      exact O50.zsmul_mem O50_isOrder.one_mem n
    · rw [← iota_eq]; exact mul_mem50 (phi_mem hw'O) (blade_mem50 1)
  refine ⟨M2.tau w * M2.piU (phi u'), ⟨_, hCU, w, hwv, hwO, rfl⟩, Fin.cons (x 0 - n) y',
    ⟨show x 0 - n ∈ Set.Icc 0 (1 / 2) from ⟨h0, h1⟩, by
      rw [← CliffAuto.CasesO4.O4FCor.closure_interior_F]; simpa [Fin.tail] using hy'.1⟩, ?_⟩
  rw [act_tau_piU50 hCU, actM_phi hq]
  funext r
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [hw, ofV_add, ofV_one_smul, ofV_iota_zero]; simp
  · have := congrFun hγy' i
    simp only [Pi.add_apply, Fin.tail] at this
    simp only [Fin.cons_succ, Fin.tail_cons]
    rw [← this]
    have e : (ofV w i.succ : ℝ) = CliffAuto.CasesO4.O4FCor.ofV w' i := by
      rw [← ofV_iota_succ, hw, ofV_add, ofV_one_smul]; simp [Fin.succ_ne_zero]
    rw [e]

/-- Every point is in the `Γ_∞`-orbit of `D̄`. -/
theorem tiling (x : Fin 5 → ℝ) : ∃ γ ∈ gammaInf, ∃ y ∈ closure Dopen ∩ Set.univ, act γ y = x := by
  rw [closure_Dopen]
  by_cases hx : x 0 - ⌊x 0⌋ ≤ 1 / 2
  · obtain ⟨γ, hγ, y, hy, h⟩ := tiling_half x ⌊x 0⌋ (by linarith [Int.floor_le (x 0)]) hx
    exact ⟨γ, hγ, y, ⟨hy, trivial⟩, h⟩
  · push Not at hx
    set x' := actM (Cl.blade 1 : A) x with hx'
    have hx'0 : x' 0 = - x 0 := by rw [hx', actM_e1]; simp [sgn1]
    obtain ⟨γ, hγ, y, hy, h⟩ := tiling_half x' (-⌊x 0⌋ - 1)
      (by rw [hx'0]; push_cast; linarith [Int.lt_floor_add_one (x 0)])
      (by rw [hx'0]; push_cast; linarith)
    obtain ⟨u, hu, w, hwv, hwO, rfl⟩ := hγ
    refine ⟨M2.tau (Cl.blade 1 * w * Cl.rev (Cl.blade 1)) * M2.piU (Cl.blade 1 * u),
      ⟨_, mul_mem_CU50 e1_CU hu, _, e1_vpres w hwv,
        mul_mem50 (mul_mem50 (blade_mem50 1) hwO) (rev_mem50 (blade_mem50 1)), rfl⟩,
      y, ⟨hy, trivial⟩, ?_⟩
    rw [act_tau_piU50 (mul_mem_CU50 e1_CU hu), actM_mul e1_vpres hu.2.2, ofV_e1 hwv]
    rw [act_tau_piU50 hu] at h
    funext r
    have hr := congrFun h r
    rw [actM_e1]
    simp only
    have hs : (sgn1 r : ℝ) * sgn1 r = 1 := by fin_cases r <;> norm_num [sgn1]
    rw [hx', actM_e1] at hr
    simp only at hr
    push_cast
    calc (sgn1 r : ℝ) * actM u y r + (sgn1 r : ℝ) * (ofV w r : ℝ)
        = sgn1 r * (actM u y r + ofV w r) := by ring
      _ = sgn1 r * (sgn1 r * x r) := by rw [hr]
      _ = x r := by rw [← mul_assoc, hs, one_mul]


/-! ### Disjointness -/

theorem actM_zero {u : A} (hrow : ∀ c, c ≠ 0 → piM u 0 c = 0) (z : Fin 5 → ℝ) :
    actM u z 0 = piM u 0 0 * z 0 := by
  simp only [actM]
  rw [Fin.sum_univ_succ]
  simp [hrow _ (Fin.succ_ne_zero _)]

theorem ofV_zero_eq {w : A} {n : ℤ} (hn : w 0 = n) :
    (ofV w 0 : ℝ) = n := by
  show ((w 0 : ℚ) : ℝ) = n
  rw [hn]; simp

/-- `γ d ∈ D` for `d ∈ D` forces `γ = ±1`. -/
theorem disjoint {γ : M2 4 G} (hγ : γ ∈ gammaInf) {d : Fin 5 → ℝ} (hd : d ∈ Dopen)
    (hγd : act γ d ∈ Dopen) : M2.IsPMOne γ := by
  obtain ⟨u, hu, w, hwv, hwO, rfl⟩ := hγ
  rw [act_tau_piU50 hu] at hγd
  obtain ⟨h00, hcol, hrow⟩ := piM_split hu
  obtain ⟨n, hn⟩ := vec_scalar_int hwv hwO
  obtain ⟨⟨hd1, hd2⟩, hdF⟩ := hd
  obtain ⟨⟨hg1, hg2⟩, hgF⟩ := hγd
  simp only at hg1 hg2
  rw [actM_zero hrow, ofV_zero_eq hn] at hg1 hg2
  rcases h00 with h1 | h1
  swap
  · -- the `x₀`-coefficient `-1` maps `(0, 1/2)` off itself
    rw [h1] at hg1 hg2
    push_cast at hg1 hg2
    have a : (0 : ℝ) < n := by linarith
    have b : (n : ℝ) < 1 := by linarith
    have a' : (0 : ℤ) < n := by exact_mod_cast a
    have b' : n < (1 : ℤ) := by exact_mod_cast b
    omega
  rw [h1] at hg1 hg2
  push_cast at hg1 hg2
  have hn0 : n = 0 := by
    have a : (-1 : ℝ) < n := by linarith
    have b : (n : ℝ) < 1 := by linarith
    have a' : (-1 : ℤ) < n := by exact_mod_cast a
    have b' : n < (1 : ℤ) := by exact_mod_cast b
    omega
  subst hn0
  -- `u` is even, `u = φ(u')`
  obtain ⟨hu', hφ⟩ := even_CU hu (even_of_fix hu h1 hcol)
  obtain ⟨-, hq'⟩ := phi_CU hu'
  obtain ⟨-, -, -, hpr', -, -⟩ := CliffAuto.CasesO4.O4FCor.unit_facts hu'
  -- `w = ι(w')`
  set w' : A4 := Cl.mk ![w 1, w 2, w 4, 0, w 8, 0, 0, 0] with hw'
  have hw0 : w 0 = 0 := by rw [hn]; simp
  have hiw : iota w' = w := by
    funext k
    fin_cases k <;> first | rfl | exact hw0.symm | exact (hwv _ (by decide)).symm
  have hw'v : Cl.IsVec w' := (CliffAuto.CasesO4.O4FCor.isVec_iff w').2 ⟨rfl, rfl, rfl, rfl⟩
  have hw'O : w' ∈ C111.O4 := by
    apply mem_of_phi
    have : phi w' = w * Cl.conj (Cl.blade 1) := by
      rw [← hiw, ← iota_eq, ← mul_assoc', e1_conj, Cl.mul_one]
    rw [this]
    exact mul_mem50 hwO (conj_mem50 (blade_mem50 1))
  -- apply `cor:O4-F` to `γ' = τ_{w'} π_{u'}` and `Fin.tail d`
  have hγ' : M2.tau w' * M2.piU (phinv u) ∈ CliffAuto.CasesO4.O4FCor.gammaInf :=
    ⟨_, hu', w', hw'v, hw'O, rfl⟩
  have hact : CliffAuto.CasesO4.O4FCor.act (M2.tau w' * M2.piU (phinv u)) (Fin.tail d) =
      Fin.tail (fun r => actM u d r + (ofV w r : ℝ)) := by
    rw [CliffAuto.CasesO4.O4FCor.act_tau_piU hpr']
    funext i
    simp only [Fin.tail, Pi.add_apply]
    rw [show actM u d = actM (phi (phinv u)) d by rw [hφ], actM_phi hq', ← hiw, ofV_iota_succ]
    simp
  have hpm := CliffAuto.CasesO4.O4FCor.cor_O4_F.2.2.2.2 _ hγ' _ hdF (hact ▸ hgF)
  rw [tau_mul_piU4] at hpm
  have key : (phinv u = 1 ∨ phinv u = -1) ∧ w' = 0 := by
    rcases hpm with h | h
    · have ha : phinv u = 1 := congrArg M2.a h
      have hb' : w' * Cl.par (phinv u) = 0 := congrArg M2.b h
      refine ⟨Or.inl ha, ?_⟩
      rw [ha, show Cl.par (1 : A4) = 1 by decide +kernel, Cl.mul_one] at hb'
      exact hb'
    · have ha : phinv u = -1 := congrArg M2.a h
      have hb' : w' * Cl.par (phinv u) = -0 := congrArg M2.b h
      refine ⟨Or.inr ha, ?_⟩
      rw [ha, show Cl.par (-1 : A4) = (-1 : ℚ) • 1 by decide +kernel, Cl.mul_smul,
        Cl.mul_one, neg_zero] at hb'
      have := congrArg (fun z : A4 => (-1 : ℚ) • z) hb'
      simpa using this
  obtain ⟨hu1, hw'0⟩ := key
  have hw00 : w = 0 := by rw [← hiw, hw'0]; funext k; fin_cases k <;> rfl
  subst hw00
  rcases hu1 with h | h
  · left
    rw [← hφ, h, phi_one, tau_mul_piU, show Cl.par (1 : A) = 1 by decide +kernel, Cl.zero_mul]
    rfl
  · right
    have hm : phi (-1) = -1 := by decide +kernel
    rw [← hφ, h, hm, tau_mul_piU, show Cl.par (-1 : A) = -1 by decide +kernel, Cl.zero_mul]
    show (⟨-1, 0, 0, -1⟩ : M2 4 G) = ⟨-1, -0, -0, -1⟩
    rw [neg_zero]

/-- **The unlabelled proposition at auto tex L7596–7598** (STATUS row "L7786-proposition"),
§`sec:c5-reasonable`: "A fundamental domain for the action of `Γ_∞` on `Vec(ℂ₅)` is
`{(x₀,…,x₄): 0 ≤ x₀ ≤ 1/2, (x₁,x₂,x₃,x₄) ∈ F}`, where `F` is the domain of
Corollary `cor:O4-F` in the coordinates `(a,b,c,d) = (x₁,x₂,x₃,x₄)`."

Formal reading (as for `cor_O4_F`): the open set `D = {0 < x₀ < 1/2, (x₁,…,x₄) ∈ F°}` is an
open fundamental domain (`defn:fundamentalDomain`) for `Γ_∞ = {τ_w π_u : u ∈ 𝒪_{5,0}^×,
w ∈ Vec(𝒪_{5,0})}` acting on `V₅ ⊗ ℝ = ℝ⁵` by `x ↦ u x u* + w`, with identity `±1`; and its
closure is the printed set. `F` is `CasesO4.O4FCor.F`, with `(a,b,c,d)` its coordinates on
`(1, i₁, i₂, i₃)`, matched with `(x₁,…,x₄)` on `(i₁,…,i₄)` (`Fin.tail`). -/
theorem prop_L7596 :
    CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain (Set.univ : Set (Fin 5 → ℝ))
      gammaInf act M2.IsPMOne Dopen ∧ closure Dopen = Dclosed :=
  ⟨⟨isOpen_Dopen, Set.subset_univ _, fun _ _ _ _ => trivial, fun x _ => tiling x,
    fun _ hγ _ hd h => disjoint hγ hd h⟩, closure_Dopen⟩

end CliffAuto.CasesO5.O50FdInf
