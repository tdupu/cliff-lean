import CliffAuto.CasesO4.O4Spheres

/-!
# The `𝒪_{5,0}` proposition at L7605: the only hemisphere needed is `B(0)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
proposition at L7605-7607 (STATUS row "L7795-proposition"), §`sec:c5-reasonable`, with its proof
(L7609-7615):

> The only hemisphere needed in the construction of the fundamental domain is `B(0)`.

Proof as printed: `Vec(𝒪_{5,0}) = ℤ ⊕ Λ'` has squared covering radius `1/4 + 1/2 = 3/4`; a
hemisphere `B(a)`, `a ∉ Vec(𝒪_{5,0})`, has `r^{-2} = N ≥ 2`; for `N ≥ 4` the argument of
`lem:O4-spheres`; for `N ∈ {2, 3}`, `a ∈ (1/N) Vec(𝒪_{5,0})` and the exact computation of
§`sec:113-first` (L7321-7323: points `ν_k`, weights `λ_k ≥ 0` with `∑ λ_k = 1`,
`∑ λ_k ν_k = a`, `∑ λ_k |ν_k - a|² ≤ 1 - r²`; 15 classes for `N = 2`, 80 for `N = 3`); finally
only `B(0)` meets the region above the fundamental domain of `Γ_∞`, which lies in the Voronoi
cell of `0`.

Main declarations:
* `O50_only_B0` (the proposition): for every cusp `a = μ^{-1}λ ∈ V_5` (`(μ, λ)` right unimodular
  over `𝒪_{5,0}`, `μ ≠ 0`, radius `1/|μ|`), every point of `ℋ^6` under `B(a)` and above the
  Voronoi cell `voronoi0` of `0` is under the unit hemisphere `B(0)`; `O50_only_B0_closed` is the
  version with "on or under".
* `O50_hemisphere` / `O50_hemisphere_closed` (the covering step): the region under `B(a)` lies in
  the union of the regions under the unit hemispheres `B(ν)`, `ν ∈ Vec(𝒪_{5,0})`.
* Supporting: `O50`, `VecO50`, `psi`, `inL_of_mem` / `mem_of_inL` (`Vec(𝒪_{5,0}) = ℤ ⊕ Λ'` in
  coordinates, `InL`), `normSq_int`, `covering` (squared covering radius `≤ 3/4`), `core`
  (the `N ∈ {2, 3}` computation), `key`.

## Formal reading of "the only hemisphere needed"

The bubble domain (`def:bubble-domain`) is the region above all hemispheres `B(a)`; "only `B(0)`
is needed" over the fundamental domain `D_∞` of `Γ_∞` means that, above `D_∞`, being above
`B(0)` already implies being above every `B(a)`. Contrapositively: a point above `D_∞` that is
under some `B(a)` is under `B(0)`. This is `O50_only_B0`, with `D_∞` replaced by the Voronoi
cell of `0` (see Divergences).

## Conventions

* As in `CasesO4/O4Spheres.lean` and `Domains/BubbleDomain.lean`, now with `p = 4`:
  `CC_5 = C 4 = Clf(ℝ⁴, x₁² + ⋯ + x₄²)`, `V_5 = Vec (Q 4)` with coordinates `E 4 = ℝ × ℝ⁴`
  (`x₀ = y.1`, `x_{j+1} = y.2 j`), `ℋ^6 = {x : E 5 | 0 < ht x}`, `x = z + i_5 ζ` with
  `z = zpart x`, `ζ = ht x`, and `|x - c| = distBdry z ζ c = √(|z - c|² + ζ²)`.
* `B(c)` of radius `ρ`: `underB c ρ = {x ∈ ℋ^6 : |x - c| < ρ}` (the open region under the
  hemisphere), `underBcl c ρ` with `≤` (contains the hemisphere itself).
* Cusps and radii: `(μ, λ)` right unimodular (`RightUnimodular O50 μ λ`, `def:right-unimodular`),
  `a = μ^{-1}λ` (`Ring.inverse μ * λ`) in `V_5`, radius `1/|μ|` (L5020-5027), as in
  `lem:O4-spheres`.
* `𝒪_{5,0}` (`O50`) is `ψ⁻¹(M₂(Hur))` for the algebra map `ψ : CC_5 → M₂(ℍ)` with
  `ψ(i_1) = (0, 1; -1, 0)`, `ψ(i_2) = (0, i; i, 0)`, `ψ(i_3) = (0, j; j, 0)`,
  `ψ(i_4) = (0, k; k, 0)` (`psi`); `ψ(x̄) = ψ(x)^†` (`psi_bar`), so `𝒪_{5,0}` is a subring
  closed under `‾` (`bar_mem`). `ψ(x₀ + v) = (x₀, q; -q̄, x₀)` with `q = x₁ + x₂ i + x₃ j + x₄ k`
  (`psi_vec`), whence `Vec(𝒪_{5,0}) = ℤ ⊕ Λ'` with `Λ' = ℤ⁴ + ℤ(1,1,1,1)/2` the Hurwitz lattice
  in `(x₁, …, x₄)` (`inL_of_mem`, `mem_of_inL`), as printed (L7600). It contains `i_1, …, i_4`
  and `(i_1 + i_2 + i_3 + i_4)/2` (`gens_mem`).
* `voronoi0`: the `z ∈ V_5` with `|z| ≤ |z - ν|` for all `ν ∈ Vec(𝒪_{5,0})`.

## Divergences

* **The region.** The printed statement concerns the region above the fundamental domain of
  `Γ_∞`, `{0 ≤ x₀ ≤ 1/2, (x₁, …, x₄) ∈ F}` (the L7596 proposition, not yet formalized). As
  instructed, that proposition is not used; the theorem is stated over the Voronoi cell of `0`,
  which by the printed proof ("the fundamental domain of `Γ_∞` lies in the Voronoi cell of `0`")
  contains it. This is a stronger statement on a larger region; the inclusion
  `D_∞ ⊆ voronoi0` is not formalized here.
* **The order.** `𝒪_{5,0}` is defined as `ψ⁻¹(M₂(Hur))` in the real algebra `CC_5`, not as "the
  maximal order of `(-1,-1,-1,-1 / ℚ)` containing `∑ i_j/2`" (L7583, L7392-7394). Proved
  here: it is a `‾`-stable subring containing `i_1, …, i_4, ∑ i_j/2`, with `Vec = ℤ ⊕ Λ'`.
  Not proved in Lean: that it equals the paper's `𝒪_{5,0}`. The agent checked in Python (exact
  rational arithmetic) that `ψ` maps the `ℤ`-basis `O50B` of `𝒪_{5,0}` from
  `CasesO5/NotInvariant.lean` (where its maximality is proved, in the blade model) into
  `M₂(Hur)` with index `1`, i.e. `ψ(𝒪_{5,0}) = M₂(Hur)`; the bridge between the two models is not
  formalized.
* `K` is replaced by `CC_5 = K ⊗ ℝ` (as in `lem:O4-spheres`): `a ∈ Vec(K)` is `a ∈ V_5`.
* `μ ≠ 0` is assumed (for `μ = 0` there is no hemisphere; cf. `bubbleDomain`).
* **Proof route.** As printed, with these changes. The case `N = 1` (`a ∈ Vec(𝒪_{5,0})`, since
  then `μ^{-1} = μ̄ ∈ 𝒪_{5,0}`) is included, so `a ∉ Vec(𝒪_{5,0})` is not a hypothesis.
  `|μ|², |λ|² ∈ ℤ` come from `ψ(μ)ψ(μ)^† = |μ|²` (`normSq_int`); `N a = μ̄λ ∈ Vec(𝒪_{5,0})`
  and `N|a|² = |λ|² ∈ ℤ`. For `N ∈ {2, 3}` the convex combinations of §`sec:113-first` are
  replaced by an equivalent pointwise choice: for each `z` one picks `ν` coordinatewise by
  rounding `a` to `ℤ⁵` (case P), to `ℤ × (ℤ + 1/2)⁴` (case H), or (only for `N = 2`, `a₀` and
  `2N a_y` odd) to the nearer of two points of `ℤ ⊕ ℤ⁴` and `ℤ ⊕ (ℤ⁴ + h)` (case M); the bound
  `|z - ν|² ≤ |z - a|² + 1 - 1/N` then reduces to an inequality on residues of `N a`, checked by
  `decide +kernel` over all residue classes (`check2F`, `check3F`, rather than the 15 and 80
  classes of the paper, which are the classes with `N|a|² ∈ ℤ`; the agent's Python enumeration
  confirmed the counts 15 and 80).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated; the map `ψ`, the case split P/H/M and the residue checks
were found by the agent with exact rational arithmetic in Python (`fractions`, `sympy`) and are
re-checked by the Lean kernel. Lemmas `HZ*`, `nq_HZ`, `near`, `dist0`, `sq_near`, `sq_half` are
imported from `CasesO4/O4Spheres.lean`. The fidelity of the statements to the manuscript has NOT
been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Domains CliffAuto.Domains.BubbleDomain
open scoped Quaternion

noncomputable section

namespace CliffAuto.CasesO5.O50Hemisphere

/-! ### The coordinate core: points of `(1/N)(ℤ ⊕ Λ')`, `N ∈ {2, 3}` -/

/-- The squared Euclidean norm on `E 4 = ℝ × ℝ⁴`. -/
def sqE (y : E 4) : ℝ := y.1 ^ 2 + ∑ i, y.2 i ^ 2

/-- `ℤ ⊕ Λ'` in coordinates: `y₀ ∈ ℤ` and `2(y₁, …, y₄) ∈ ℤ⁴` with all entries of the same
parity (`Λ' = ℤ⁴ + ℤ (1,1,1,1)/2`, the Hurwitz lattice). -/
def InL (ν : E 4) : Prop :=
  (∃ n : ℤ, ν.1 = n) ∧ ∃ m : Fin 4 → ℤ, (∀ i, ν.2 i = m i / 2) ∧ ∀ i, m i % 2 = m 0 % 2

/-- One coordinate: the better of the two integers around `k / D`. -/
theorem round1 (k : ℤ) (D : ℕ) (hD : 0 < D) (t : ℝ) :
    ∃ n : ℤ, (t - n) ^ 2 ≤ (t - k / D) ^ 2 +
      (((k % D : ℤ) : ℝ) * D - ((k % D : ℤ) : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  set q := k / (D : ℤ)
  set r := k % (D : ℤ)
  have hk : (k : ℝ) = D * q + r := by
    have := Int.mul_ediv_add_emod k D
    rw [← this]; push_cast; ring
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg k hDz.ne'
  have hr1 : (r : ℝ) < D := by exact_mod_cast Int.emod_lt_of_pos k hDz
  set f : ℝ := r / D with hf
  have hf0 : 0 ≤ f := div_nonneg hr0 hD'.le
  have hf1 : f < 1 := (div_lt_one hD').2 hr1
  have hkD : (k : ℝ) / D = q + f := by rw [hk, hf]; field_simp
  have hB : ((r : ℝ) * D - (r : ℝ) ^ 2) / (D : ℝ) ^ 2 = f - f ^ 2 := by
    rw [hf]; field_simp
  rw [hkD, hB]
  rcases le_or_gt (2 * (t - q)) 1 with h | h
  · refine ⟨q, ?_⟩
    nlinarith
  · refine ⟨q + 1, ?_⟩
    push_cast
    nlinarith

/-- The `Λ'`-part, rounding every coordinate to `ℤ`. -/
theorem yP (D : ℕ) (hD : 0 < D) (s : Fin 4 → ℤ) (z : Fin 4 → ℝ) :
    ∃ m : Fin 4 → ℤ, (∀ i, m i % 2 = 0) ∧
      ∑ i, (z i - m i / 2) ^ 2 ≤ ∑ i, (z i - s i / D) ^ 2 +
        ∑ i, (((s i % D : ℤ) : ℝ) * D - ((s i % D : ℤ) : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
  choose n hn using fun i => round1 (s i) D hD (z i)
  refine ⟨fun i => 2 * n i, fun i => by show (2 * n i) % 2 = 0; omega, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ((2 * n i : ℤ) : ℝ) / 2 = n i := by push_cast; ring
  rw [this]; exact hn i

/-- The `Λ'`-part, rounding every coordinate to `ℤ + 1/2`. -/
theorem yH (N : ℕ) (hN : 0 < N) (s : Fin 4 → ℤ) (z : Fin 4 → ℝ) :
    ∃ m : Fin 4 → ℤ, (∀ i, m i % 2 = 1) ∧
      ∑ i, (z i - m i / 2) ^ 2 ≤ ∑ i, (z i - s i / (2 * N : ℕ)) ^ 2 +
        ∑ i, ((((s i - N) % (2 * N : ℕ) : ℤ) : ℝ) * (2 * N : ℕ) -
          (((s i - N) % (2 * N : ℕ) : ℤ) : ℝ) ^ 2) / ((2 * N : ℕ) : ℝ) ^ 2 := by
  choose n hn using fun i => round1 (s i - N) (2 * N) (by omega) (z i - 1 / 2)
  refine ⟨fun i => 2 * n i + 1, fun i => by show (2 * n i + 1) % 2 = 1; omega, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : z i - ((2 * n i + 1 : ℤ) : ℝ) / 2 = z i - 1 / 2 - n i := by push_cast; ring
  have e2 : z i - (s i : ℝ) / ((2 * N : ℕ) : ℝ) =
      z i - 1 / 2 - ((s i - N : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e1, e2]; exact hn i

/-- The `Λ'`-part for `N = 2` and `s` odd: `y = s/4` is the midpoint of `p ∈ ℤ⁴` and
`q ∈ ℤ⁴ + (1,1,1,1)/2` with `|y - p|² = |y - q|² = 1/4`. -/
theorem yM (s : Fin 4 → ℤ) (hs : ∀ i, s i % 2 = 1) (z : Fin 4 → ℝ) :
    ∃ m : Fin 4 → ℤ, (∀ i, m i % 2 = m 0 % 2) ∧
      ∑ i, (z i - m i / 2) ^ 2 ≤ ∑ i, (z i - s i / 4) ^ 2 + 1 / 4 := by
  set p : Fin 4 → ℤ := fun i => (s i + 1) / 4
  have hp : ∀ i, ((s i : ℝ) / 4 - p i) ^ 2 = 1 / 16 := by
    intro i
    have h := hs i
    have hpi : p i = (s i + 1) / 4 := rfl
    rcases (by omega : s i = 4 * p i - 1 ∨ s i = 4 * p i + 1) with h1 | h1
    · rw [h1]; push_cast; ring
    · rw [h1]; push_cast; ring
  -- `P = 2p` (all even) and `Q = s - 2p` (all odd)
  have key : ∑ i, (z i - ((2 * p i : ℤ) : ℝ) / 2) ^ 2 + ∑ i, (z i - ((s i - 2 * p i : ℤ) : ℝ) / 2) ^ 2
      = 2 * ∑ i, (z i - s i / 4) ^ 2 + 1 / 2 := by
    have : ∀ i, (z i - ((2 * p i : ℤ) : ℝ) / 2) ^ 2 + (z i - ((s i - 2 * p i : ℤ) : ℝ) / 2) ^ 2
        = 2 * (z i - s i / 4) ^ 2 + 2 * ((s i : ℝ) / 4 - p i) ^ 2 := by
      intro i; push_cast; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_congr rfl fun i _ => hp i]
    simp; norm_num
  rcases le_total (∑ i, (z i - ((2 * p i : ℤ) : ℝ) / 2) ^ 2)
      (∑ i, (z i - ((s i - 2 * p i : ℤ) : ℝ) / 2) ^ 2) with h | h
  · exact ⟨fun i => 2 * p i, fun i => by simp [Int.mul_emod_right], by linarith⟩
  · refine ⟨fun i => s i - 2 * p i, fun i => ?_, by linarith⟩
    show (s i - 2 * p i) % 2 = (s 0 - 2 * p 0) % 2
    have := hs i; have := hs 0; omega

theorem check2F : ∀ a : Fin 2, ∀ b c d e : Fin 4,
    let r0 := a.val; let r1 := b.val; let r2 := c.val; let r3 := d.val; let r4 := e.val
    r2 % 2 = r1 % 2 → r3 % 2 = r1 % 2 → r4 % 2 = r1 % 2 →
    (4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) % 8 = 0 → r0 + r1 % 2 ≠ 2 →
    (8 * r0 + 4 * (r1 + r2 + r3 + r4) ≤ 8 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) ∨
    (8 * r0 + 4 * ((r1 + 2) % 4 + (r2 + 2) % 4 + (r3 + 2) % 4 + (r4 + 2) % 4) ≤
      8 + 4 * r0 ^ 2 + ((r1 + 2) % 4) ^ 2 + ((r2 + 2) % 4) ^ 2 + ((r3 + 2) % 4) ^ 2 +
        ((r4 + 2) % 4) ^ 2) := by
  decide +kernel

/-- The finite check for `N = 2` (scaled by `4N² = 16`): for each residue class
`(r₀, r) ∈ ℤ/2 × (ℤ/4)⁴` with `r` of constant parity and `8 ∣ 4r₀² + |r|²`, rounding to `ℤ⁵`
or to `ℤ × (ℤ + 1/2)⁴` costs at most `1 - 1/2`, or else `r₀ = 1` and `r` is odd. -/
theorem check2 (r0 r1 r2 r3 r4 : ℕ) (h0 : r0 < 2) (h1 : r1 < 4) (h2 : r2 < 4) (h3 : r3 < 4)
    (h4 : r4 < 4) :
    r2 % 2 = r1 % 2 → r3 % 2 = r1 % 2 → r4 % 2 = r1 % 2 →
    (4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) % 8 = 0 →
    (8 * r0 + 4 * (r1 + r2 + r3 + r4) ≤ 8 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) ∨
    (8 * r0 + 4 * ((r1 + 2) % 4 + (r2 + 2) % 4 + (r3 + 2) % 4 + (r4 + 2) % 4) ≤
      8 + 4 * r0 ^ 2 + ((r1 + 2) % 4) ^ 2 + ((r2 + 2) % 4) ^ 2 + ((r3 + 2) % 4) ^ 2 +
        ((r4 + 2) % 4) ^ 2) ∨
    (r0 = 1 ∧ r1 % 2 = 1) := by
  have := check2F ⟨r0, h0⟩ ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ ⟨r4, h4⟩
  simp only at this
  intro a b c d
  by_cases hm : r0 + r1 % 2 = 2
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases this a b c d hm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem check3F : ∀ a : Fin 3, ∀ b c d e : Fin 6,
    let r0 := a.val; let r1 := b.val; let r2 := c.val; let r3 := d.val; let r4 := e.val
    r2 % 2 = r1 % 2 → r3 % 2 = r1 % 2 → r4 % 2 = r1 % 2 →
    (4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) % 12 = 0 →
    (12 * r0 + 6 * (r1 + r2 + r3 + r4) ≤ 24 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) ∨
    (12 * r0 + 6 * ((r1 + 3) % 6 + (r2 + 3) % 6 + (r3 + 3) % 6 + (r4 + 3) % 6) ≤
      24 + 4 * r0 ^ 2 + ((r1 + 3) % 6) ^ 2 + ((r2 + 3) % 6) ^ 2 + ((r3 + 3) % 6) ^ 2 +
        ((r4 + 3) % 6) ^ 2) := by
  decide +kernel

/-- The finite check for `N = 3` (scaled by `4N² = 36`): rounding to `ℤ⁵` or to
`ℤ × (ℤ + 1/2)⁴` always costs at most `1 - 1/3`. -/
theorem check3 (r0 r1 r2 r3 r4 : ℕ) (h0 : r0 < 3) (h1 : r1 < 6) (h2 : r2 < 6) (h3 : r3 < 6)
    (h4 : r4 < 6) :
    r2 % 2 = r1 % 2 → r3 % 2 = r1 % 2 → r4 % 2 = r1 % 2 →
    (4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) % 12 = 0 →
    (12 * r0 + 6 * (r1 + r2 + r3 + r4) ≤ 24 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2) ∨
    (12 * r0 + 6 * ((r1 + 3) % 6 + (r2 + 3) % 6 + (r3 + 3) % 6 + (r4 + 3) % 6) ≤
      24 + 4 * r0 ^ 2 + ((r1 + 3) % 6) ^ 2 + ((r2 + 3) % 6) ^ 2 + ((r3 + 3) % 6) ^ 2 +
        ((r4 + 3) % 6) ^ 2) :=
  check3F ⟨r0, h0⟩ ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ ⟨r4, h4⟩

/-- Assembling a point of `ℤ ⊕ Λ'` from a `ℤ`-coordinate and a `Λ'`-part. -/
theorem assemble {N : ℕ} {u0 : ℤ} {s : Fin 4 → ℤ} {z : E 4} {c0 cY : ℝ} (n0 : ℤ)
    (m : Fin 4 → ℤ) (hm : ∀ i, m i % 2 = m 0 % 2)
    (h0 : (z.1 - n0) ^ 2 ≤ (z.1 - u0 / N) ^ 2 + c0)
    (hY : ∑ i, (z.2 i - m i / 2) ^ 2 ≤ ∑ i, (z.2 i - s i / (2 * N : ℕ)) ^ 2 + cY)
    (hc : c0 + cY ≤ 1 - 1 / N) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / N, fun i => (s i : ℝ) / (2 * N : ℕ))) + (1 - 1 / N) := by
  refine ⟨((n0 : ℝ), fun i => (m i : ℝ) / 2), ⟨⟨n0, rfl⟩, m, fun i => rfl, hm⟩, ?_⟩
  simp only [sqE, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  linarith

/-- `4M ∣ x² - (x mod 2M)²`. -/
theorem dvd_sq_emod2 (x M : ℤ) : 4 * M ∣ x ^ 2 - (x % (2 * M)) ^ 2 := by
  have h := Int.mul_ediv_add_emod x (2 * M)
  set q := x / (2 * M)
  set r := x % (2 * M)
  exact ⟨M * q ^ 2 + q * r, by rw [← h]; ring⟩

/-- `4M ∣ 4x² - 4(x mod M)²`. -/
theorem dvd_sq_emod1 (x M : ℤ) : 4 * M ∣ 4 * x ^ 2 - 4 * (x % M) ^ 2 := by
  have h := Int.mul_ediv_add_emod x M
  set q := x / M
  set r := x % M
  exact ⟨M * q ^ 2 + 2 * q * r, by rw [← h]; ring⟩

/-- The divisibility condition passes to residues. -/
theorem dvd_residues (N : ℤ) (u0 : ℤ) (s : Fin 4 → ℤ)
    (hdiv : 4 * N ∣ 4 * u0 ^ 2 + ∑ i, s i ^ 2) :
    4 * N ∣ 4 * (u0 % N) ^ 2 + ∑ i, (s i % (2 * N)) ^ 2 := by
  have h := ((((hdiv.sub (dvd_sq_emod1 u0 N)).sub (dvd_sq_emod2 (s 0) N)).sub
    (dvd_sq_emod2 (s 1) N)).sub (dvd_sq_emod2 (s 2) N)).sub (dvd_sq_emod2 (s 3) N)
  convert h using 1
  simp only [Fin.sum_univ_four]; ring

/-- Case P: rounding to `ℤ⁵`. -/
theorem caseP {N : ℕ} (hN : 0 < N) (u0 : ℤ) (s : Fin 4 → ℤ) (z : E 4)
    (hb : (((u0 % N : ℤ) : ℝ) * N - ((u0 % N : ℤ) : ℝ) ^ 2) / (N : ℝ) ^ 2 +
      ∑ i, (((s i % (2 * N : ℕ) : ℤ) : ℝ) * (2 * N : ℕ) - ((s i % (2 * N : ℕ) : ℤ) : ℝ) ^ 2) /
        ((2 * N : ℕ) : ℝ) ^ 2 ≤ 1 - 1 / N) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / N, fun i => (s i : ℝ) / (2 * N : ℕ))) + (1 - 1 / N) := by
  obtain ⟨n0, h0⟩ := round1 u0 N hN z.1
  obtain ⟨m, hm, hY⟩ := yP (2 * N) (by omega) s z.2
  exact assemble n0 m (fun i => by rw [hm i, hm 0]) h0 hY hb

/-- Case H: rounding to `ℤ × (ℤ + 1/2)⁴`. -/
theorem caseH {N : ℕ} (hN : 0 < N) (u0 : ℤ) (s : Fin 4 → ℤ) (z : E 4)
    (hb : (((u0 % N : ℤ) : ℝ) * N - ((u0 % N : ℤ) : ℝ) ^ 2) / (N : ℝ) ^ 2 +
      ∑ i, ((((s i - N) % (2 * N : ℕ) : ℤ) : ℝ) * (2 * N : ℕ) -
        (((s i - N) % (2 * N : ℕ) : ℤ) : ℝ) ^ 2) / ((2 * N : ℕ) : ℝ) ^ 2 ≤ 1 - 1 / N) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / N, fun i => (s i : ℝ) / (2 * N : ℕ))) + (1 - 1 / N) := by
  obtain ⟨n0, h0⟩ := round1 u0 N hN z.1
  obtain ⟨m, hm, hY⟩ := yH N hN s z.2
  exact assemble n0 m (fun i => by rw [hm i, hm 0]) h0 hY hb

/-- Case M (`N = 2`, `u₀` and `s` odd): the midpoint of `ℤ⁴` and `ℤ⁴ + (1,1,1,1)/2`. -/
theorem caseM (u0 : ℤ) (s : Fin 4 → ℤ) (z : E 4) (hu : u0 % 2 = 1) (hs : ∀ i, s i % 2 = 1) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / (2 : ℕ), fun i => (s i : ℝ) / (2 * 2 : ℕ))) +
        (1 - 1 / (2 : ℕ)) := by
  obtain ⟨n0, h0⟩ := round1 u0 2 (by norm_num) z.1
  obtain ⟨m, hm, hY⟩ := yM s hs z.2
  have hY' : ∑ i, (z.2 i - m i / 2) ^ 2 ≤
      ∑ i, (z.2 i - s i / ((2 * 2 : ℕ) : ℝ)) ^ 2 + 1 / 4 := by norm_num; exact hY
  refine assemble n0 m hm h0 hY' ?_
  have : u0 % ((2 : ℕ) : ℤ) = 1 := by exact_mod_cast hu
  rw [this]; norm_num

theorem resid (x : ℤ) (D : ℕ) (hD : 0 < D) : ∃ r : ℕ, r < D ∧ (r : ℤ) = x % D := by
  have h0 : 0 ≤ x % D := Int.emod_nonneg x (by exact_mod_cast hD.ne')
  have h1 : x % D < D := Int.emod_lt_of_pos x (by exact_mod_cast hD)
  refine ⟨(x % D).toNat, ?_, Int.toNat_of_nonneg h0⟩
  have := Int.toNat_of_nonneg h0
  omega

theorem par_of (D : ℕ) (hD : 2 ∣ D) (a b : ℤ) (ra rb : ℕ) (ha : (ra : ℤ) = a % D)
    (hb : (rb : ℤ) = b % D) (h : b % 2 = a % 2) : rb % 2 = ra % 2 := by
  have e1 : (ra : ℤ) % 2 = a % 2 := by rw [ha, Int.emod_emod_of_dvd]; exact_mod_cast hD
  have e2 : (rb : ℤ) % 2 = b % 2 := by rw [hb, Int.emod_emod_of_dvd]; exact_mod_cast hD
  omega

theorem castR {x : ℤ} {r : ℕ} (h : (r : ℤ) = x) : ((x : ℤ) : ℝ) = (r : ℝ) := by
  rw [← h]; rfl

theorem shift2 (x : ℤ) (r : ℕ) (h : (r : ℤ) = x % ((2 * 2 : ℕ) : ℤ)) :
    (x - ((2 : ℕ) : ℤ)) % ((2 * 2 : ℕ) : ℤ) = (((r + 2) % 4 : ℕ) : ℤ) := by
  push_cast at h ⊢; omega

theorem shift3 (x : ℤ) (r : ℕ) (h : (r : ℤ) = x % ((2 * 3 : ℕ) : ℤ)) :
    (x - ((3 : ℕ) : ℤ)) % ((2 * 3 : ℕ) : ℤ) = (((r + 3) % 6 : ℕ) : ℤ) := by
  push_cast at h ⊢; omega

theorem toNat_dvd {D : ℕ} {R : ℕ} {X : ℤ} (h : (D : ℤ) ∣ X) (hX : ((R : ℕ) : ℤ) = X) :
    R % D = 0 := by
  rw [← hX] at h
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h)

/-- The coordinate core for `N = 2`. -/
theorem core2 (u0 : ℤ) (s : Fin 4 → ℤ) (hs : ∀ i, s i % 2 = s 0 % 2)
    (hdiv : (4 * (2 : ℕ) : ℤ) ∣ 4 * u0 ^ 2 + ∑ i, s i ^ 2) (z : E 4) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / (2 : ℕ), fun i => (s i : ℝ) / (2 * 2 : ℕ))) +
        (1 - 1 / (2 : ℕ)) := by
  have hres := dvd_residues ((2 : ℕ) : ℤ) u0 s hdiv
  obtain ⟨r0, l0, e0⟩ := resid u0 2 (by norm_num)
  obtain ⟨r1, l1, e1⟩ := resid (s 0) (2 * 2) (by norm_num)
  obtain ⟨r2, l2, e2⟩ := resid (s 1) (2 * 2) (by norm_num)
  obtain ⟨r3, l3, e3⟩ := resid (s 2) (2 * 2) (by norm_num)
  obtain ⟨r4, l4, e4⟩ := resid (s 3) (2 * 2) (by norm_num)
  have key : ((4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 : ℕ) : ℤ) =
      4 * (u0 % ((2 : ℕ) : ℤ)) ^ 2 + ∑ i, (s i % (2 * ((2 : ℕ) : ℤ))) ^ 2 := by
    rw [Fin.sum_univ_four]
    have : (2 * ((2 : ℕ) : ℤ)) = ((2 * 2 : ℕ) : ℤ) := by norm_num
    rw [this, ← e0, ← e1, ← e2, ← e3, ← e4]; push_cast; ring
  have hres' := toNat_dvd (D := 4 * 2) (by exact_mod_cast hres) key
  have p2 := par_of (2 * 2) (by norm_num) _ _ r1 r2 e1 e2 (hs 1)
  have p3 := par_of (2 * 2) (by norm_num) _ _ r1 r3 e1 e3 (hs 2)
  have p4 := par_of (2 * 2) (by norm_num) _ _ r1 r4 e1 e4 (hs 3)
  rcases check2 r0 r1 r2 r3 r4 l0 l1 l2 l3 l4 p2 p3 p4 hres' with hP | hH | ⟨hr0, hr1⟩
  · refine caseP (by norm_num) u0 s z ?_
    rw [Fin.sum_univ_four, ← e0, ← e1, ← e2, ← e3, ← e4]
    have : ((8 * r0 + 4 * (r1 + r2 + r3 + r4) : ℕ) : ℝ) ≤
        ((8 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hP
    push_cast at this ⊢
    linarith
  · refine caseH (by norm_num) u0 s z ?_
    rw [Fin.sum_univ_four, ← e0, shift2 _ _ e1, shift2 _ _ e2, shift2 _ _ e3, shift2 _ _ e4]
    generalize (r1 + 2) % 4 = h1 at hH ⊢
    generalize (r2 + 2) % 4 = h2 at hH ⊢
    generalize (r3 + 2) % 4 = h3 at hH ⊢
    generalize (r4 + 2) % 4 = h4 at hH ⊢
    have : ((8 * r0 + 4 * (h1 + h2 + h3 + h4) : ℕ) : ℝ) ≤
        ((8 + 4 * r0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2 + h4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hH
    push_cast at this ⊢
    linarith
  · refine caseM u0 s z ?_ ?_
    · have : (r0 : ℤ) = 1 := by exact_mod_cast hr0
      push_cast at e0; omega
    · intro i
      have h1 : (r1 : ℤ) % 2 = 1 := by exact_mod_cast hr1
      have hs0 : s 0 % 2 = 1 := by push_cast at e1; omega
      rw [hs i, hs0]

/-- The coordinate core for `N = 3`. -/
theorem core3 (u0 : ℤ) (s : Fin 4 → ℤ) (hs : ∀ i, s i % 2 = s 0 % 2)
    (hdiv : (4 * (3 : ℕ) : ℤ) ∣ 4 * u0 ^ 2 + ∑ i, s i ^ 2) (z : E 4) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / (3 : ℕ), fun i => (s i : ℝ) / (2 * 3 : ℕ))) +
        (1 - 1 / (3 : ℕ)) := by
  have hres := dvd_residues ((3 : ℕ) : ℤ) u0 s hdiv
  obtain ⟨r0, l0, e0⟩ := resid u0 3 (by norm_num)
  obtain ⟨r1, l1, e1⟩ := resid (s 0) (2 * 3) (by norm_num)
  obtain ⟨r2, l2, e2⟩ := resid (s 1) (2 * 3) (by norm_num)
  obtain ⟨r3, l3, e3⟩ := resid (s 2) (2 * 3) (by norm_num)
  obtain ⟨r4, l4, e4⟩ := resid (s 3) (2 * 3) (by norm_num)
  have key : ((4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 : ℕ) : ℤ) =
      4 * (u0 % ((3 : ℕ) : ℤ)) ^ 2 + ∑ i, (s i % (2 * ((3 : ℕ) : ℤ))) ^ 2 := by
    rw [Fin.sum_univ_four]
    have : (2 * ((3 : ℕ) : ℤ)) = ((2 * 3 : ℕ) : ℤ) := by norm_num
    rw [this, ← e0, ← e1, ← e2, ← e3, ← e4]; push_cast; ring
  have hres' := toNat_dvd (D := 4 * 3) (by exact_mod_cast hres) key
  have p2 := par_of (2 * 3) (by norm_num) _ _ r1 r2 e1 e2 (hs 1)
  have p3 := par_of (2 * 3) (by norm_num) _ _ r1 r3 e1 e3 (hs 2)
  have p4 := par_of (2 * 3) (by norm_num) _ _ r1 r4 e1 e4 (hs 3)
  rcases check3 r0 r1 r2 r3 r4 l0 l1 l2 l3 l4 p2 p3 p4 hres' with hP | hH
  · refine caseP (by norm_num) u0 s z ?_
    rw [Fin.sum_univ_four, ← e0, ← e1, ← e2, ← e3, ← e4]
    have : ((12 * r0 + 6 * (r1 + r2 + r3 + r4) : ℕ) : ℝ) ≤
        ((24 + 4 * r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hP
    push_cast at this ⊢
    linarith
  · refine caseH (by norm_num) u0 s z ?_
    rw [Fin.sum_univ_four, ← e0, shift3 _ _ e1, shift3 _ _ e2, shift3 _ _ e3, shift3 _ _ e4]
    generalize (r1 + 3) % 6 = h1 at hH ⊢
    generalize (r2 + 3) % 6 = h2 at hH ⊢
    generalize (r3 + 3) % 6 = h3 at hH ⊢
    generalize (r4 + 3) % 6 = h4 at hH ⊢
    have : ((12 * r0 + 6 * (h1 + h2 + h3 + h4) : ℕ) : ℝ) ≤
        ((24 + 4 * r0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2 + h4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hH
    push_cast at this ⊢
    linarith

/-- The coordinate core of the cases `N ∈ {2, 3}`. -/
theorem core (N : ℕ) (hN : N = 2 ∨ N = 3) (u0 : ℤ) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i % 2 = s 0 % 2) (hdiv : (4 * N : ℤ) ∣ 4 * u0 ^ 2 + ∑ i, s i ^ 2) (z : E 4) :
    ∃ ν, InL ν ∧
      sqE (z - ν) ≤ sqE (z - ((u0 : ℝ) / N, fun i => (s i : ℝ) / (2 * N : ℕ))) + (1 - 1 / N) := by
  rcases hN with rfl | rfl
  · exact core2 u0 s hs hdiv z
  · exact core3 u0 s hs hdiv z

/-- The squared covering radius of `ℤ ⊕ Λ'` is at most `1/4 + 1/2 = 3/4`. -/
theorem covering (z : E 4) : ∃ ν, InL ν ∧ sqE (z - ν) ≤ 3 / 4 := by
  have hA : ∀ t : ℝ, CliffAuto.CasesO4.O4Spheres.dist0 t ^ 2 +
      (CliffAuto.CasesO4.O4Spheres.dist0 t - 1 / 2) ^ 2 ≤ 1 / 4 := by
    intro t
    obtain ⟨h0, h1⟩ := CliffAuto.CasesO4.O4Spheres.dist0_mem t
    nlinarith
  have h0 : (z.1 - (CliffAuto.CasesO4.O4Spheres.near z.1 : ℝ)) ^ 2 ≤ 1 / 4 := by
    rw [CliffAuto.CasesO4.O4Spheres.sq_near]
    obtain ⟨h0, h1⟩ := CliffAuto.CasesO4.O4Spheres.dist0_mem z.1
    nlinarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hA (z.2 i)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rcases le_total (∑ i, CliffAuto.CasesO4.O4Spheres.dist0 (z.2 i) ^ 2)
      (∑ i, (CliffAuto.CasesO4.O4Spheres.dist0 (z.2 i) - 1 / 2) ^ 2) with h | h
  · refine ⟨((CliffAuto.CasesO4.O4Spheres.near z.1 : ℝ),
      fun i => ((2 * CliffAuto.CasesO4.O4Spheres.near (z.2 i) : ℤ) : ℝ) / 2),
      ⟨⟨_, rfl⟩, fun i => 2 * CliffAuto.CasesO4.O4Spheres.near (z.2 i), fun i => rfl,
        fun i => by simp⟩, ?_⟩
    simp only [sqE, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    have e : ∀ i, (z.2 i - ((2 * CliffAuto.CasesO4.O4Spheres.near (z.2 i) : ℤ) : ℝ) / 2) ^ 2 =
        CliffAuto.CasesO4.O4Spheres.dist0 (z.2 i) ^ 2 := by
      intro i; rw [← CliffAuto.CasesO4.O4Spheres.sq_near]; push_cast; ring_nf
    rw [Finset.sum_congr rfl fun i _ => e i]
    linarith
  · refine ⟨((CliffAuto.CasesO4.O4Spheres.near z.1 : ℝ), fun i => ((2 * ⌊z.2 i⌋ + 1 : ℤ) : ℝ) / 2),
      ⟨⟨_, rfl⟩, fun i => 2 * ⌊z.2 i⌋ + 1, fun i => rfl,
        fun i => by show (2 * ⌊z.2 i⌋ + 1) % 2 = (2 * ⌊z.2 0⌋ + 1) % 2; omega⟩, ?_⟩
    simp only [sqE, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    have e : ∀ i, (z.2 i - ((2 * ⌊z.2 i⌋ + 1 : ℤ) : ℝ) / 2) ^ 2 =
        (CliffAuto.CasesO4.O4Spheres.dist0 (z.2 i) - 1 / 2) ^ 2 := by
      intro i; rw [← CliffAuto.CasesO4.O4Spheres.sq_half]; push_cast; ring_nf
    rw [Finset.sum_congr rfl fun i _ => e i]
    linarith

/-! ### The order `𝒪_{5,0}` as `ψ⁻¹(M₂(Hur))` -/

open CliffAuto.CasesO4.O4Spheres (HZ HZ_zero HZ_one HZ_add HZ_neg HZ_mul nq nq_HZ)

theorem HZ_star {q : ℍ[ℝ]} (hq : HZ q) : HZ (star q) := by
  obtain ⟨m0, m1, m2, m3, rfl⟩ := hq
  exact ⟨m0, -m0 - m1, -m0 - m2, -m0 - m3, by ext <;> simp <;> ring⟩

/-- `v ↦ v₁ + v₂ i + v₃ j + v₄ k`. -/
def qv (v : W 4) : ℍ[ℝ] := ⟨v 0, v 1, v 2, v 3⟩

/-- `v ↦ (0, q(v); -q̄(v), 0)`: the images `ψ(i_1) = (0, 1; -1, 0)`, `ψ(i_2) = (0, i; i, 0)`,
`ψ(i_3) = (0, j; j, 0)`, `ψ(i_4) = (0, k; k, 0)`. -/
def fP : W 4 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] where
  toFun v := !![0, qv v; -star (qv v), 0]
  map_add' v w := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [qv, add_comm]
  map_smul' r v := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [qv]

theorem fP_sq (v : W 4) : fP v * fP v = algebraMap ℝ _ ((-Q 4) v) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [fP, qv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      Q_apply, Fin.sum_univ_four, QuaternionAlgebra.mk_mul_mk] <;> ring

/-- The algebra map `ψ : C_5 → M₂(ℍ)`. -/
def psi : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] := CliffordAlgebra.lift (-Q 4) ⟨fP, fP_sq⟩

theorem psi_ι (v : W 4) : psi (clfι (Q 4) v) = fP v := CliffordAlgebra.lift_ι_apply _ _ _

theorem psi_bar (x : C 4) : psi (bar (Q 4) x) = (psi x).conjTranspose := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [bar_algebraMap, AlgHom.commutes]
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply, Matrix.conjTranspose_apply]
  | ι w =>
    change psi (bar (Q 4) (clfι (Q 4) w)) = (psi (clfι (Q 4) w)).conjTranspose
    rw [bar_ι, map_neg, psi_ι]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [fP, qv, Matrix.conjTranspose_apply]
  | mul a b ha hb => rw [bar_mul, map_mul, map_mul, ha, hb, Matrix.conjTranspose_mul]
  | add a b ha hb => simp only [map_add, ha, hb, Matrix.conjTranspose_add]

/-- `𝒪_{5,0} = ψ⁻¹(M₂(Hur))`. -/
def O50 : Subring (C 4) where
  carrier := {x | ∀ i j, HZ (psi x i j)}
  zero_mem' := by intro i j; simp only [map_zero, Matrix.zero_apply]; exact HZ_zero
  one_mem' := by
    intro i j; simp only [map_one, Matrix.one_apply]
    split_ifs
    · exact HZ_one
    · exact HZ_zero
  add_mem' ha hb := by
    intro i j; simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at *
    exact HZ_add (ha i j) (hb i j)
  neg_mem' ha := by
    intro i j; simp only [Set.mem_ofPred_eq, map_neg, Matrix.neg_apply] at *
    exact HZ_neg (ha i j)
  mul_mem' ha hb := by
    intro i j; simp only [Set.mem_ofPred_eq, map_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    exact HZ_add (HZ_mul (ha i 0) (hb 0 j)) (HZ_mul (ha i 1) (hb 1 j))

/-- `Vec(𝒪_{5,0}) = 𝒪_{5,0} ∩ V_5`. -/
def VecO50 : Set (C 4) := {ν | ν ∈ O50 ∧ ν ∈ Vec (Q 4)}

theorem bar_mem {x : C 4} (hx : x ∈ O50) : bar (Q 4) x ∈ O50 := by
  intro i j
  rw [psi_bar, Matrix.conjTranspose_apply]
  exact HZ_star (hx j i)

theorem psi_vec (y : E 4) :
    psi (vec 4 y) = !![(⟨y.1, 0, 0, 0⟩ : ℍ[ℝ]), qv y.2; -star (qv y.2), ⟨y.1, 0, 0, 0⟩] := by
  rw [vec_apply, map_add, AlgHom.commutes, psi_ι]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [fP, qv, Matrix.algebraMap_matrix_apply]

theorem HZ_real {r : ℝ} (h : HZ ⟨r, 0, 0, 0⟩) : ∃ n : ℤ, r = n := by
  obtain ⟨m0, m1, m2, m3, hq⟩ := h
  have h0 := congrArg QuaternionAlgebra.re hq
  have h1 := congrArg QuaternionAlgebra.imI hq
  simp at h0 h1
  exact ⟨-m1, by push_cast; linarith⟩

theorem HZ_real_of (n : ℤ) : HZ ⟨(n : ℝ), 0, 0, 0⟩ :=
  ⟨2 * n, -n, -n, -n, by ext <;> simp⟩

/-- Coordinates of the Clifford vectors of `𝒪_{5,0}`: `Vec(𝒪_{5,0}) ⊆ ℤ ⊕ Λ'`. -/
theorem inL_of_mem {y : E 4} (h : vec 4 y ∈ O50) : InL y := by
  have h00 := h 0 0
  have h01 := h 0 1
  rw [psi_vec] at h00 h01
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01
  refine ⟨HZ_real h00, ?_⟩
  obtain ⟨m0, m1, m2, m3, hq⟩ := h01
  have e0 := congrArg QuaternionAlgebra.re hq
  have e1 := congrArg QuaternionAlgebra.imI hq
  have e2 := congrArg QuaternionAlgebra.imJ hq
  have e3 := congrArg QuaternionAlgebra.imK hq
  simp only [qv] at e0 e1 e2 e3
  refine ⟨![m0, m0 + 2 * m1, m0 + 2 * m2, m0 + 2 * m3], fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp

/-- `ℤ ⊕ Λ' ⊆ Vec(𝒪_{5,0})`. -/
theorem mem_of_inL {y : E 4} (h : InL y) : vec 4 y ∈ VecO50 := by
  refine ⟨?_, CliffAuto.Mobius.AffineMoebius.vec_mem_Vec y⟩
  obtain ⟨⟨n, hn⟩, m, hm, hpar⟩ := h
  obtain ⟨k1, hk1⟩ : ∃ k, m 1 = m 0 + 2 * k := ⟨(m 1 - m 0) / 2, by have := hpar 1; omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, m 2 = m 0 + 2 * k := ⟨(m 2 - m 0) / 2, by have := hpar 2; omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, m 3 = m 0 + 2 * k := ⟨(m 3 - m 0) / 2, by have := hpar 3; omega⟩
  intro i j
  rw [psi_vec]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · rw [hn]; exact HZ_real_of n
  · refine ⟨m 0, k1, k2, k3, ?_⟩
    ext <;> simp [qv, hm, hk1, hk2, hk3] <;> ring
  · refine ⟨-m 0, k1 + m 0, k2 + m 0, k3 + m 0, ?_⟩
    ext <;> simp [qv, hm, hk1, hk2, hk3] <;> ring
  · rw [hn]; exact HZ_real_of n

/-- The printed generators lie in `𝒪_{5,0}`: `i_1, …, i_4` and `(i_1 + i_2 + i_3 + i_4)/2`. -/
theorem gens_mem : (∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O50) ∧
    clfι (Q 4) (fun _ => 1 / 2) ∈ O50 := by
  have hv : ∀ w : W 4, clfι (Q 4) w = vec 4 (0, w) := fun w => by simp [vec_apply]
  refine ⟨fun j => ?_, ?_⟩
  · rw [hv]
    refine (mem_of_inL ⟨⟨0, by simp⟩, fun i => if i = j then 2 else 0, fun i => ?_, fun i => ?_⟩).1
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · fin_cases j <;> fin_cases i <;> simp
  · rw [hv]
    exact (mem_of_inL ⟨⟨0, by simp⟩, fun _ => 1, fun i => by simp, fun i => rfl⟩).1

/-! ### Integrality of norms -/

theorem normSq_vec4 (y : E 4) : normSq (ι := Fin 4) (vec 4 y) = sqE y := by
  have h := nrd_vec_E y
  rw [algebraMap_inj' ((nrd_eq_normSq ⟨_, h⟩).symm.trans h), sqE, Q_apply]
  simp only [sq]

/-- `|μ|² ∈ ℤ` for `μ ∈ 𝒪_{5,0}` with `μμ̄ ∈ ℝ`: the `(1,1)` entry of
`ψ(μ)ψ(μ)^† = |μ|²` is a sum of two norms of Hurwitz quaternions. -/
theorem normSq_int {μ : C 4} (hμ : μ ∈ O50) (hS : IsScalar (Q 4) (nrd (Q 4) μ)) :
    ∃ n : ℤ, normSq (ι := Fin 4) μ = n := by
  have h0 := congrArg psi (nrd_eq_normSq (ι := Fin 4) hS)
  have h : psi μ * (psi μ).conjTranspose =
      algebraMap ℝ _ (normSq (ι := Fin 4) μ) := by
    rw [← psi_bar, ← map_mul, ← AlgHom.commutes psi]; exact h0
  have h1 := congrArg (fun A => (A 0 0).re) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.algebraMap_matrix_apply, ↓reduceIte, QuaternionAlgebra.re_add,
    Quaternion.self_mul_star, Quaternion.re_coe] at h1
  obtain ⟨n1, -, hn1⟩ := nq_HZ (hμ 0 0)
  obtain ⟨n2, -, hn2⟩ := nq_HZ (hμ 0 1)
  refine ⟨n1 + n2, ?_⟩
  rw [Quaternion.normSq_def', Quaternion.normSq_def'] at h1
  simp only [nq] at hn1 hn2
  push_cast
  have : (algebraMap ℝ ℍ[ℝ] (normSq (ι := Fin 4) μ)).re = normSq (ι := Fin 4) μ := rfl
  linarith

/-! ### The hemispheres -/

/-- The open region under the hemisphere `B(c)` of radius `ρ`: `{x ∈ ℋ^6 : |x - c| < ρ}`. -/
def underB (c : C 4) (ρ : ℝ) : Set (E (4 + 1)) :=
  {x | 0 < ht x ∧ distBdry (ι := Fin 4) (zpart x) (ht x) c < ρ}

/-- The closed region on or under the hemisphere `B(c)` of radius `ρ` (it contains `B(c)`). -/
def underBcl (c : C 4) (ρ : ℝ) : Set (E (4 + 1)) :=
  {x | 0 < ht x ∧ distBdry (ι := Fin 4) (zpart x) (ht x) c ≤ ρ}

theorem zpart_eq (x : E (4 + 1)) : zpart x = vec 4 (x.1, Fin.init x.2) := rfl

/-- The cases `|μ|² = N ∈ {2, 3}`: `N a = μ̄λ ∈ Vec(𝒪_{5,0})`, `N |a|² = |λ|² ∈ ℤ`, and the
coordinate core applies. -/
theorem case23 {μ lam : C 4} (N : ℕ) (hN23 : N = 2 ∨ N = 3)
    (hNμ : normSq (ι := Fin 4) μ = N) (hS : IsScalar (Q 4) (nrd (Q 4) μ))
    (hSl : IsScalar (Q 4) (nrd (Q 4) lam)) (M : ℤ) (hM : normSq (ι := Fin 4) lam = M)
    (hw : bar (Q 4) μ * lam ∈ O50) {a : C 4} (ha : a ∈ Vec (Q 4))
    (haw : a = (N : ℝ)⁻¹ • (bar (Q 4) μ * lam)) (y : E 4) :
    ∃ ν ∈ VecO50, normSq (ι := Fin 4) (vec 4 y - ν) ≤
      normSq (ι := Fin 4) (vec 4 y - a) + (1 - 1 / N) := by
  have hNpos : (0 : ℝ) < N := by rcases hN23 with rfl | rfl <;> norm_num
  obtain ⟨r, w, hrw⟩ := (mem_Vec_iff (Q 4) a).mp ha
  have hav : a = vec 4 (r, w) := by rw [hrw]; rfl
  have hNa : vec 4 ((N : ℝ) • ((r, w) : E 4)) = bar (Q 4) μ * lam := by
    rw [map_smul, ← hav, haw, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  obtain ⟨⟨u0, hu0⟩, s, hs, hpar⟩ := inL_of_mem (hNa ▸ hw)
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hu0 hs
  have hyA : ((r, w) : E 4) = ((u0 : ℝ) / N, fun i => (s i : ℝ) / (2 * N : ℕ)) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only; field_simp; linarith
    · simp only; push_cast; field_simp; linarith [hs i]
  -- `|a|² = M / N`
  have hbS : IsScalar (Q 4) (nrd (Q 4) (bar (Q 4) μ)) :=
    ⟨_, by rw [nrd, bar_bar]; exact bar_mul_self_eq hS⟩
  have hna : normSq (ι := Fin 4) a = M / N := by
    have h1 : normSq (ι := Fin 4) ((N : ℝ)⁻¹ • (bar (Q 4) μ * lam)) =
        (N : ℝ)⁻¹ ^ 2 * normSq (ι := Fin 4) (bar (Q 4) μ * lam) := normSq_smul _ _
    have h2 : normSq (ι := Fin 4) (bar (Q 4) μ * lam) =
        normSq (ι := Fin 4) (bar (Q 4) μ) * normSq (ι := Fin 4) lam := (normSq_mul hbS hSl).2
    have h3 : normSq (ι := Fin 4) (bar (Q 4) μ) = normSq (ι := Fin 4) μ := normSq_bar hS
    rw [haw, h1, h2, h3, hNμ, hM]
    field_simp
  rw [hav, normSq_vec4, hyA] at hna
  simp only [sqE, Fin.sum_univ_four] at hna
  have hint : ((4 * u0 ^ 2 + ∑ i, s i ^ 2 : ℤ) : ℝ) = ((4 * N * M : ℤ) : ℝ) := by
    simp only [Fin.sum_univ_four]
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hN2
    field_simp at hna
    push_cast at hna ⊢
    linear_combination hna
  have hdiv : (4 * N : ℤ) ∣ 4 * u0 ^ 2 + ∑ i, s i ^ 2 := ⟨M, by exact_mod_cast hint⟩
  obtain ⟨ν, hν, hd⟩ := core N hN23 u0 s hpar hdiv y
  refine ⟨vec 4 ν, mem_of_inL hν, ?_⟩
  rw [← map_sub, normSq_vec4, hav, ← map_sub, normSq_vec4, hyA]
  exact hd

/-- The key estimate: for a cusp `a = μ^{-1}λ ∈ V_5` of `SL₂(𝒪_{5,0})` with `μ ≠ 0`, every
`z ∈ V_5` has a point `ν ∈ Vec(𝒪_{5,0})` with `|z - ν|² ≤ |z - a|² + 1 - 1/|μ|²`. -/
theorem key {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) (y : E 4) :
    ∃ ν ∈ VecO50, normSq (ι := Fin 4) (vec 4 y - ν) ≤
      normSq (ι := Fin 4) (vec 4 y - Ring.inverse μ * lam) + (1 - 1 / normSq (ι := Fin 4) μ) := by
  obtain ⟨-, hlm, hμO, hlO, hS, -⟩ := row_facts hu
  have hSl := inMon_isScalar hlm
  obtain ⟨N, hN⟩ := normSq_int hμO hS
  obtain ⟨M, hM⟩ := normSq_int hlO hSl
  have hpos : (0 : ℝ) < N := hN ▸ normSq_pos hμ
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNne : (N : ℝ) ≠ 0 := hpos.ne'
  have hnrd : nrd (Q 4) μ = algebraMap ℝ (C 4) N := by rw [← hN]; exact nrd_eq_normSq hS
  have hinv : Ring.inverse μ = (N : ℝ)⁻¹ • bar (Q 4) μ := by
    apply CliffAuto.Mobius.Isometries.inverse_eq_of_mul_eq_one
    rw [mul_smul_comm, ← nrd, hnrd, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hNne, map_one]
  set a := Ring.inverse μ * lam with ha_def
  have hw : bar (Q 4) μ * lam ∈ O50 := mul_mem (bar_mem hμO) hlO
  have haw : a = (N : ℝ)⁻¹ • (bar (Q 4) μ * lam) := by rw [ha_def, hinv, smul_mul_assoc]
  rw [hN]
  rcases (by omega : N = 1 ∨ N = 2 ∨ N = 3 ∨ 4 ≤ N) with h1 | h23 | h23 | h4
  · -- `|μ| = 1`: `a ∈ Vec(𝒪_{5,0})`
    refine ⟨a, ⟨?_, ha⟩, ?_⟩
    · rw [haw, h1]; simpa using hw
    · rw [h1]; simp
  · subst h23
    have := case23 (μ := μ) (lam := lam) 2 (Or.inl rfl) (by rw [hN]; norm_num) hS hSl M hM hw ha
      (by rw [haw]; norm_num) y
    norm_num at this ⊢; exact this
  · subst h23
    have := case23 (μ := μ) (lam := lam) 3 (Or.inr rfl) (by rw [hN]; norm_num) hS hSl M hM hw ha
      (by rw [haw]; norm_num) y
    norm_num at this ⊢; exact this
  · -- `N ≥ 4`: the covering radius
    obtain ⟨ν, hν, hd⟩ := covering y
    refine ⟨vec 4 ν, mem_of_inL hν, ?_⟩
    rw [← map_sub, normSq_vec4]
    have h4' : (4 : ℝ) ≤ N := by exact_mod_cast h4
    have : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4'
    have := normSq_nonneg (ι := Fin 4) (vec 4 y - a)
    linarith

/-! ### The proposition -/

theorem dist_lt {a ν z : Clf (sumSq (Fin 4))} {ζ N : ℝ}
    (hd : normSq (ι := Fin 4) (z - ν) ≤ normSq (ι := Fin 4) (z - a) + (1 - 1 / N))
    (hx : distBdry (ι := Fin 4) z ζ a < 1 / Real.sqrt N) : distBdry (ι := Fin 4) z ζ ν < 1 := by
  unfold distBdry at *
  have h0 := normSq_nonneg (ι := Fin 4) (z - a)
  rw [one_div, ← Real.sqrt_inv, Real.sqrt_lt_sqrt_iff (add_nonneg h0 (sq_nonneg ζ))] at hx
  rw [Real.sqrt_lt' one_pos, one_pow]
  have : (1 : ℝ) / N = N⁻¹ := one_div N
  linarith

theorem dist_le {a ν z : Clf (sumSq (Fin 4))} {ζ N : ℝ} (hN : 0 < N)
    (hd : normSq (ι := Fin 4) (z - ν) ≤ normSq (ι := Fin 4) (z - a) + (1 - 1 / N))
    (hx : distBdry (ι := Fin 4) z ζ a ≤ 1 / Real.sqrt N) : distBdry (ι := Fin 4) z ζ ν ≤ 1 := by
  unfold distBdry at *
  have h0 := normSq_nonneg (ι := Fin 4) (z - a)
  rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (inv_nonneg.2 hN.le)] at hx
  rw [Real.sqrt_le_one]
  have : (1 : ℝ) / N = N⁻¹ := one_div N
  linarith

/-- **The covering statement** behind the proposition at L7605-7607 of
`cliff-revised-revision-01-auto.tex` (proof L7609-7615): for every cusp `a = μ^{-1}λ ∈ V_5` of
`SL₂(𝒪_{5,0})` (`(μ, λ)` right unimodular), the open region under the hemisphere `B(a)` of radius
`1/|μ|` lies in the union of the open regions under the unit hemispheres `B(ν)`,
`ν ∈ Vec(𝒪_{5,0})`. -/
theorem O50_hemisphere {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) :
    underB (Ring.inverse μ * lam) (1 / Real.sqrt (normSq (ι := Fin 4) μ)) ⊆
      ⋃ ν ∈ VecO50, underB ν 1 := by
  intro x ⟨hx0, hx⟩
  obtain ⟨ν, hν, hd⟩ := key hu ha hμ (x.1, Fin.init x.2)
  rw [← zpart_eq] at hd
  exact Set.mem_iUnion₂.2 ⟨ν, hν, hx0, dist_lt hd hx⟩

/-- The same for the closed regions: every point on or under `B(a)` (in particular every point
of the hemisphere `B(a)`) is on or under some unit hemisphere `B(ν)`, `ν ∈ Vec(𝒪_{5,0})`. -/
theorem O50_hemisphere_closed {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) :
    underBcl (Ring.inverse μ * lam) (1 / Real.sqrt (normSq (ι := Fin 4) μ)) ⊆
      ⋃ ν ∈ VecO50, underBcl ν 1 := by
  intro x ⟨hx0, hx⟩
  obtain ⟨ν, hν, hd⟩ := key hu ha hμ (x.1, Fin.init x.2)
  rw [← zpart_eq] at hd
  exact Set.mem_iUnion₂.2 ⟨ν, hν, hx0, dist_le (normSq_pos hμ) hd hx⟩

theorem dist0_le {z ν : Clf (sumSq (Fin 4))} {ζ : ℝ}
    (h : normSq (ι := Fin 4) z ≤ normSq (ι := Fin 4) (z - ν)) :
    distBdry (ι := Fin 4) z ζ 0 ≤ distBdry (ι := Fin 4) z ζ ν := by
  unfold distBdry
  rw [sub_zero]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The Voronoi cell of `0` in `Vec(𝒪_{5,0})`: the `z ∈ V_5` at least as close to `0` as to any
`ν ∈ Vec(𝒪_{5,0})`. -/
def voronoi0 : Set (C 4) :=
  {z | z ∈ Vec (Q 4) ∧ ∀ ν ∈ VecO50, normSq (ι := Fin 4) z ≤ normSq (ι := Fin 4) (z - ν)}

/-- **The proposition at L7605-7607** (`cliff-revised-revision-01-auto.tex`, §`sec:c5-reasonable`):
"The only hemisphere needed in the construction of the fundamental domain is `B(0)`."

Formal reading: for every cusp `a = μ^{-1}λ ∈ V_5` of `SL₂(𝒪_{5,0})` (`(μ, λ)` right unimodular,
radius `1/|μ|`), every point `x = z + i_5 ζ ∈ ℋ^6` that lies under the hemisphere `B(a)` and
above the Voronoi cell of `0` in `Vec(𝒪_{5,0})` lies under the unit hemisphere `B(0)`. So in the
region above the Voronoi cell of `0` — which by the printed proof contains the fundamental
domain of `Γ_∞` — the bubble domain is cut out by `B(0)` alone.

Divergences: see the module docstring (the region above the `Γ_∞` domain is replaced by the
larger region above the Voronoi cell of `0`; `𝒪_{5,0}` is `ψ⁻¹(M₂(Hur))`). -/
theorem O50_only_B0 {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) {x : E (4 + 1)}
    (hx : x ∈ underB (Ring.inverse μ * lam) (1 / Real.sqrt (normSq (ι := Fin 4) μ)))
    (hz : zpart x ∈ voronoi0) : x ∈ underB 0 1 := by
  obtain ⟨ν, hν, hx0, hxν⟩ := Set.mem_iUnion₂.1 (O50_hemisphere hu ha hμ hx)
  exact ⟨hx0, lt_of_le_of_lt (dist0_le (hz.2 ν hν)) hxν⟩

/-- `O50_only_B0` for the closed regions (points on or under `B(a)` are on or under `B(0)`). -/
theorem O50_only_B0_closed {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) {x : E (4 + 1)}
    (hx : x ∈ underBcl (Ring.inverse μ * lam) (1 / Real.sqrt (normSq (ι := Fin 4) μ)))
    (hz : zpart x ∈ voronoi0) : x ∈ underBcl 0 1 := by
  obtain ⟨ν, hν, hx0, hxν⟩ := Set.mem_iUnion₂.1 (O50_hemisphere_closed hu ha hμ hx)
  exact ⟨hx0, le_trans (dist0_le (hz.2 ν hν)) hxν⟩

end CliffAuto.CasesO5.O50Hemisphere
