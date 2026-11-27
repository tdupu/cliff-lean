import CliffAuto.Orders.EuclideanIndefiniteOrderThree

/-!
# `def:clifford-euclidean` on the standard order of `Clf(x² - 2y²)` (anisotropic, indefinite)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`def:clifford-euclidean` (L2947-2960), with the `R^mon` readings of L2944 ("Recall that
`R^mon` denotes the Clifford monoid of an order of a Clifford algebra `R`
(Definition `defn:CliffordGroup`)") and of L404 (`C_n^mon = C_n^× ∪ {0}`). NIGHT-QUEUE item 31.

Items 28 and 30 (`EuclideanIndefiniteOrder.lean`, `EuclideanIndefiniteOrderThree.lean`)
separated the copies on the order `ℤ⟨e₁, e₂⟩` of `Clf(x² - y²)`, an *isotropic* form. This file
does the same for the *anisotropic* indefinite form `x² - 2y²`, with the same outcome.

## Setting

* Form: `qf = x² - 2y²` on `ℚ × ℚ`, as `SL2QuatBridge.qH (-1) 2` (`qf_apply`). It is
  nondegenerate, indefinite and **anisotropic** (`qf_anisotropic`: `√2 ∉ ℚ`). With the paper's
  convention `Clf q = CliffordAlgebra (-q)`, `e₁² = -1`, `e₂² = 2`, so
  `Clf qf ≅ (-1, 2 / ℚ)` (`eE = SL2QuatBridge.E (-1) 2`), with reduced norm
  `nrd(a + b e₁ + c e₂ + d e₁e₂) = a² + b² - 2c² - 2d²`.
* The algebra is **split** (`≅ M₂(ℚ)`, since `2 = 1² + 1²` is a norm from `ℚ(i)`): the element
  `z = 1 + e₁ + e₂` has `nrd z = 0`, and `z · z̄ = 0` with `z, z̄ ≠ 0` (`split_witness`). So
  the vectors are anisotropic but the algebra has zero-divisors (all of them of degree mixing
  the scalar and vector parts).
* Order: `stdO = ℤ⟨e₁, e₂⟩ = ℤ + ℤ e₁ + ℤ e₂ + ℤ e₁e₂`, `isOrder_stdO`, `*`-stable
  (`stdO_starStable`).
* Every element of `Clf qf` lies in `defn:CliffordGroup`'s `cliffordMonoid`
  (`SL2QuatBridge.mem_cliffordMonoid`), so the L2944 reading is `R^mon = 𝒪`. The L404 reading
  is `R^mon = 𝒪 ∩ (C^× ∪ {0}) = {0} ∪ {x ∈ 𝒪 : nrd x ≠ 0}` (`inMon_of_nq`, `nq_ne_zero`);
  every nonzero non-unit of the algebra is a zero-divisor (`zd_iff`).

## Results

* `covering_stdO`: the `CoveringRadius` copy (`R^mon = 𝒪 ∩ cliffordMonoid`) holds with
  `N(x) = |nrd(x)|`. If `x y^* ∈ Vec`, then `x̄ y = nrd(x) (α + β e₁ + γ e₂)` has zero
  `e₁e₂`-coordinate; rounding `α, β, γ` to integers `t` gives `r = y - x t` with
  `nrd(x) nrd(r) = u₀² + u₁² - 2u₂²`, `|uᵢ| ≤ |nrd x| / 2`, so
  `|nrd r| ≤ |nrd x| / 2 < |nrd x|` (`natAbs_lt_of_bounds2`). The remainder may be a
  zero-divisor (`N(r) = 0`).
* `not_weak_stdO`: the `WeakEuclidean` copy (`R^mon = 𝒪 ∩ (C^× ∪ {0})`, `InMon`) fails for
  **every** norm. Descent on `Bad = {x ∈ 𝒪 : nrd x ≠ 0, 4 ∣ nrd x}` (contains `2`):
  `4 ∣ nrd x` forces `a ≡ b ≡ c + d (mod 2)` (`parity`), and then `y = x W` is integral for
  `W = 1/2 + (3/2) e₁ + (1/2) e₂` (a paravector with `nrd W = 2`), `y ∈ InMon`,
  `x y^* = x W x^* ∈ Vec(𝒪)`. Every remainder is `r = x (W - t)` with `W - t ≠ 0` and
  `nrd(W - t) ∈ ℤ`, so an admissible (invertible) remainder lies in `Bad` and has smaller `N`:
  infinite descent.
* `orders_stdO4`: the `Orders.Clifford` copy (`Clf ![1, -2]`, one-sided zero-divisors) holds on
  the transported order `stdO4 ⊇ ℤ[i₁, i₂]`, via the item-30 transport lemmas and
  `EuclideanBridgeFull.ordersWith_iff_coveringWith`; `not_weak_mapO` transports the failure.
* `anisotropic_covering_and_not_weak` (main theorem): all of the above together.

## Divergences

* Only the right-hand copies are treated; the "weakly Clifford-Euclidean" variant
  (extra hypothesis `xR + yR = R`, L2959) is not formalized in any copy.
* `def:clifford-euclidean` says `N : R^mon → ℕ`; all copies take `N` on the whole algebra and
  use only its values on `R^mon`.
* `stdO4` is the transport of `stdO` to `Orders.Clifford.Clf ![1, -2]`; it contains
  `cliffordOrder ![1, -2]` (`cliffordOrder_le_stdO4`), equality is not proved.
* The form lives on `ℚ × ℚ`; the `Orders.Clifford` statement is reached through the isometry
  `(Fin 2 → ℚ, y₁² - 2y₂²) ≅ (ℚ × ℚ, x² - 2y²)`.

## What this means for the manuscript

Anisotropy of the form on vectors does not make the two `R^mon` readings agree: the even/odd
mixed elements `1 + e₁ + e₂` are zero-divisors of the split algebra. The divergence found in
item 28 is therefore not an artifact of isotropic vectors; it is governed by whether the
*algebra* (not the form) has zero-divisors. No new false statement is exposed beyond the known
`R^mon` ambiguity between L2944 and L404.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.EuclideanAnisotropicOrder

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge
open CliffAuto.Orders.EuclideanIndefiniteOrderThree (phi phi_ι comapO mem_comapO zd_comap
  oneSided_comap covering_comap not_weak_comap isOrder_comap)
open CliffAuto.Orders.EuclideanBridgeFull (mapO mem_mapO)
open scoped Quaternion

/-! ### The model -/

/-- The form `x² - 2y²` on `ℚ × ℚ`. -/
abbrev qf : QuadraticForm ℚ (ℚ × ℚ) := qH (-1 : ℚ) 2

theorem qf_apply (v : ℚ × ℚ) : qf v = v.1 * v.1 - 2 * (v.2 * v.2) := by
  simp [CliffordAlgebraQuaternion.Q_apply]; ring

theorem not_sq_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have h' : Real.sqrt 2 = |(q : ℝ)| := by
    rw [← Real.sqrt_mul_self_eq_abs]
    congr 1
    exact_mod_cast h.symm
  exact irrational_sqrt_two ⟨|q|, by rw [h']; push_cast; rfl⟩

/-- `x² - 2y²` is anisotropic over `ℚ`. -/
theorem qf_anisotropic (v : ℚ × ℚ) (h : qf v = 0) : v = 0 := by
  rw [qf_apply] at h
  by_cases h2 : v.2 = 0
  · have h1 : v.1 = 0 := by rw [h2] at h; simpa using h
    exact Prod.ext h1 h2
  · exfalso
    apply not_sq_two (v.1 / v.2)
    field_simp
    linarith

theorem qf_nondegenerate : qf.Nondegenerate :=
  qH_nondegenerate two_ne_zero (by norm_num) (by norm_num)

/-- The quaternion model `(-1, 2 / ℚ)`: `i² = -1`, `j² = 2`, `k = i j`. -/
abbrev H := ℍ[ℚ,-1,0,2]

/-- `Clf(ℚ², x² - 2y²) ≃ (-1, 2 / ℚ)`. -/
noncomputable abbrev eE : Clf qf ≃ₐ[ℚ] H := E (-1 : ℚ) 2

theorem mk_mul_mk (a b c d a' b' c' d' : ℚ) :
    (⟨a, b, c, d⟩ : H) * ⟨a', b', c', d'⟩ =
      ⟨a * a' - b * b' + 2 * (c * c') + 2 * (d * d'),
        a * b' + b * a' - 2 * (c * d') + 2 * (d * c'),
        a * c' + c * a' - b * d' + d * b', a * d' + d * a' + b * c' - c * b'⟩ := by
  ext <;> simp <;> ring

/-- The reduced norm `x₀² + x₁² - 2x₂² - 2x₃²`. -/
def nq (z : H) : ℚ := z.re * z.re + z.imI * z.imI - 2 * (z.imJ * z.imJ) - 2 * (z.imK * z.imK)

/-- Quaternion conjugation. -/
def cj (z : H) : H := ⟨z.re, -z.imI, -z.imJ, -z.imK⟩

theorem nq_mul (z w : H) : nq (z * w) = nq z * nq w := by
  obtain ⟨a, b, c, d⟩ := z; obtain ⟨a', b', c', d'⟩ := w
  rw [mk_mul_mk]; simp only [nq]; ring

theorem cj_mul_self (z : H) : cj z * z = ⟨nq z, 0, 0, 0⟩ := by
  obtain ⟨a, b, c, d⟩ := z
  simp only [cj, mk_mul_mk, nq]; ext <;> simp <;> ring

theorem mul_cj_self (z : H) : z * cj z = ⟨nq z, 0, 0, 0⟩ := by
  obtain ⟨a, b, c, d⟩ := z
  simp only [cj, mk_mul_mk, nq]; ext <;> simp <;> ring

theorem scal_mul (n : ℚ) (z : H) :
    (⟨n, 0, 0, 0⟩ : H) * z = ⟨n * z.re, n * z.imI, n * z.imJ, n * z.imK⟩ := by
  obtain ⟨a, b, c, d⟩ := z
  rw [mk_mul_mk]; ext <;> simp

theorem mul_scal (n : ℚ) (z : H) :
    z * (⟨n, 0, 0, 0⟩ : H) = ⟨n * z.re, n * z.imI, n * z.imJ, n * z.imK⟩ := by
  obtain ⟨a, b, c, d⟩ := z
  rw [mk_mul_mk]; ext <;> simp <;> ring

theorem eq_zero_of_mul_left {z w : H} (hz : nq z ≠ 0) (h : z * w = 0) : w = 0 := by
  have h1 := congrArg (cj z * ·) h
  simp only [← mul_assoc, cj_mul_self, scal_mul, mul_zero] at h1
  obtain ⟨a, b, c, d⟩ := w
  simp only [QuaternionAlgebra.ext_iff] at h1 ⊢
  simpa [hz] using h1

theorem eq_zero_of_mul_right {z w : H} (hz : nq z ≠ 0) (h : w * z = 0) : w = 0 := by
  have h1 := congrArg (· * cj z) h
  simp only [mul_assoc, mul_cj_self, mul_scal, zero_mul] at h1
  obtain ⟨a, b, c, d⟩ := w
  simp only [QuaternionAlgebra.ext_iff] at h1 ⊢
  simpa [hz] using h1

/-- **The algebra is split**: `z = 1 + e₁ + e₂` and its conjugate are nonzero with `z z̄ = 0`. -/
theorem split_witness :
    eE.symm ⟨1, 1, 1, 0⟩ ≠ 0 ∧ eE.symm ⟨1, -1, -1, 0⟩ ≠ 0 ∧
      eE.symm ⟨1, 1, 1, 0⟩ * eE.symm ⟨1, -1, -1, 0⟩ = 0 := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg (fun x => (eE x).re) h; simp at this
  · have := congrArg (fun x => (eE x).re) h; simp at this
  · apply eE.injective
    rw [map_mul, eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk, map_zero]
    ext <;> norm_num

/-! ### The standard order `ℤ⟨e₁, e₂⟩` -/

/-- Integral coordinates. -/
def IsIntQ (z : H) : Prop := ∃ a b c d : ℤ, z = ⟨a, b, c, d⟩

/-- The standard order `ℤ⟨e₁, e₂⟩ = ℤ + ℤ e₁ + ℤ e₂ + ℤ e₁ e₂` of `Clf(ℚ², x² - 2y²)`. -/
noncomputable def stdO : Subring (Clf qf) where
  carrier := {x | IsIntQ (eE x)}
  mul_mem' := by
    rintro x y ⟨a, b, c, d, hx⟩ ⟨a', b', c', d', hy⟩
    refine ⟨a * a' - b * b' + 2 * (c * c') + 2 * (d * d'),
        a * b' + b * a' - 2 * (c * d') + 2 * (d * c'),
        a * c' + c * a' - b * d' + d * b', a * d' + d * a' + b * c' - c * b', ?_⟩
    change eE (x * y) = _
    rw [map_mul, hx, hy, mk_mul_mk]; push_cast; rfl
  one_mem' := ⟨1, 0, 0, 0, by change eE 1 = _; rw [map_one]; ext <;> simp⟩
  add_mem' := by
    rintro x y ⟨a, b, c, d, hx⟩ ⟨a', b', c', d', hy⟩
    refine ⟨a + a', b + b', c + c', d + d', ?_⟩
    change eE (x + y) = _
    rw [map_add, hx, hy]; ext <;> simp
  zero_mem' := ⟨0, 0, 0, 0, by change eE 0 = _; rw [map_zero]; ext <;> simp⟩
  neg_mem' := by
    rintro x ⟨a, b, c, d, hx⟩
    refine ⟨-a, -b, -c, -d, ?_⟩
    change eE (-x) = _
    rw [map_neg, hx]; ext <;> simp

theorem symm_mem_stdO (a b c d : ℤ) : eE.symm ⟨a, b, c, d⟩ ∈ stdO :=
  ⟨a, b, c, d, by simp⟩

theorem eE_transpose (x : Clf qf) : eE (transpose qf x) = CasesSmall.rev (eE x) :=
  E_reverse x

theorem transpose_mem {x : Clf qf} (hx : x ∈ stdO) : transpose qf x ∈ stdO := by
  obtain ⟨a, b, c, d, h⟩ := hx
  refine ⟨a, b, c, -d, ?_⟩
  rw [eE_transpose, h]; ext <;> simp [CasesSmall.rev]

theorem stdO_starStable : IsStarStable qf stdO := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact transpose_mem hy
  · intro hx; exact ⟨transpose qf x, transpose_mem hx, transpose_transpose qf x⟩

theorem stdO_starStable' : CoveringRadius.StarStable qf stdO := fun _ hx => transpose_mem hx

/-- The `ℤ`-span of `1, e₁, e₂, e₁e₂`. -/
noncomputable def M : Submodule ℤ (Clf qf) :=
  Submodule.span ℤ {eE.symm ⟨1, 0, 0, 0⟩, eE.symm ⟨0, 1, 0, 0⟩, eE.symm ⟨0, 0, 1, 0⟩,
    eE.symm ⟨0, 0, 0, 1⟩}

theorem stdO_le_M {x : Clf qf} (hx : x ∈ stdO) : x ∈ M := by
  obtain ⟨a, b, c, d, h⟩ := hx
  have hx : x = a • eE.symm ⟨1, 0, 0, 0⟩ + b • eE.symm ⟨0, 1, 0, 0⟩ +
      c • eE.symm ⟨0, 0, 1, 0⟩ + d • eE.symm ⟨0, 0, 0, 1⟩ := by
    apply eE.injective
    rw [h]
    simp only [map_add, map_zsmul, AlgEquiv.apply_symm_apply]
    ext <;> simp
  rw [hx]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem e₁_mem : clfι qf (1, 0) ∈ stdO := ⟨0, 1, 0, 0, by rw [E_ι]; ext <;> simp⟩
theorem e₂_mem : clfι qf (0, 1) ∈ stdO := ⟨0, 0, 1, 0, by rw [E_ι]; ext <;> simp⟩

theorem clfι_eq (w : ℚ × ℚ) : clfι qf w = w.1 • clfι qf (1, 0) + w.2 • clfι qf (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

/-- **`stdO` is an order.** -/
theorem isOrder_stdO : IsOrder stdO := by
  refine ⟨?_, ?_⟩
  · have hfg : M.FG := Submodule.fg_span (Set.toFinite _)
    have h : (stdO.toAddSubgroup.toIntSubmodule).FG :=
      Submodule.FG.of_le hfg (fun x hx => stdO_le_M hx)
    exact (Submodule.fg_iff_addSubgroup_fg _).1 h
  · refine eq_top_iff.2 ?_
    rw [← CliffordAlgebra.adjoin_range_ι]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨w, rfl⟩
    change clfι qf w ∈ _
    rw [clfι_eq w]
    exact add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin e₁_mem) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin e₂_mem) _)

/-! ### The norm and the zero-divisors -/

/-- The integer reduced norm `a² + b² - 2c² - 2d²`. -/
def nqZ (a b c d : ℤ) : ℤ := a * a + b * b - 2 * (c * c) - 2 * (d * d)

theorem nq_int (a b c d : ℤ) : nq ⟨a, b, c, d⟩ = (nqZ a b c d : ℚ) := by
  simp [nq, nqZ]

/-- The norm `N(x) = |nrd(x)|`. -/
noncomputable def N (x : Clf qf) : ℕ := (nq (eE x)).num.natAbs

theorem N_of {x : Clf qf} {a b c d : ℤ} (h : eE x = ⟨a, b, c, d⟩) :
    N x = (nqZ a b c d).natAbs := by
  rw [N, h, nq_int, Rat.num_intCast]

theorem cj_int_mem {x : Clf qf} (hx : x ∈ stdO) : eE.symm (cj (eE x)) ∈ stdO := by
  obtain ⟨a, b, c, d, h⟩ := hx
  change IsIntQ (eE (eE.symm _))
  rw [eE.apply_symm_apply, h]; exact ⟨a, -b, -c, -d, by simp [cj]⟩

theorem cj_ne_zero {x : Clf qf} (hx0 : x ≠ 0) : eE.symm (cj (eE x)) ≠ 0 := by
  intro h0
  apply hx0
  have h1 : cj (eE x) = 0 := by rw [← eE.apply_symm_apply (cj (eE x)), h0, map_zero]
  have h2 : eE x = 0 := by
    have := congrArg cj h1
    rw [show cj (cj (eE x)) = eE x by simp [cj]] at this
    rw [this]; ext <;> simp [cj]
  rw [← eE.symm_apply_apply x, h2, map_zero]

theorem mul_cj_eq_zero {x : Clf qf} (hn : nq (eE x) = 0) : x * eE.symm (cj (eE x)) = 0 := by
  apply eE.injective
  rw [map_mul, eE.apply_symm_apply, mul_cj_self, hn, map_zero]; rfl

theorem zd_iff {x : Clf qf} (hx : x ∈ stdO) :
    CoveringRadius.IsZeroDivisorIn qf stdO x ↔ nq (eE x) = 0 := by
  constructor
  · rintro ⟨y, -, hy0, h⟩
    by_contra hn
    apply hy0
    have : eE y = 0 := by
      rcases h with h | h
      · exact eq_zero_of_mul_left hn (by rw [← map_mul, h, map_zero])
      · exact eq_zero_of_mul_right hn (by rw [← map_mul, h, map_zero])
    rw [← eE.symm_apply_apply y, this, map_zero]
  · intro hn
    by_cases hx0 : x = 0
    · exact ⟨1, one_mem _, one_ne_zero, Or.inl (by rw [hx0, zero_mul])⟩
    exact ⟨_, cj_int_mem hx, cj_ne_zero hx0, Or.inl (mul_cj_eq_zero hn)⟩

theorem zd_iff' {x : Clf qf} (hx : x ∈ stdO) :
    WeakEuclidean.IsZeroDivisorIn stdO x ↔ nq (eE x) = 0 := zd_iff hx

/-- On `stdO` one-sided and two-sided zero-divisors agree. -/
theorem zd_oneSided {x : Clf qf} (hx : x ∈ stdO) :
    CoveringRadius.IsZeroDivisorIn qf stdO x ↔ ∃ y ∈ stdO, y ≠ 0 ∧ x * y = 0 := by
  refine ⟨fun h => ?_, fun ⟨y, hy, hy0, h⟩ => ⟨y, hy, hy0, Or.inl h⟩⟩
  have hn := (zd_iff hx).1 h
  by_cases hx0 : x = 0
  · exact ⟨1, one_mem _, one_ne_zero, by rw [hx0, zero_mul]⟩
  exact ⟨_, cj_int_mem hx, cj_ne_zero hx0, mul_cj_eq_zero hn⟩

/-! ### The `CoveringRadius` copy holds -/

theorem natAbs_lt_of_bounds2 {n m u0 u1 u2 : ℤ} (hn : n ≠ 0)
    (h : n * m = u0 * u0 + u1 * u1 - 2 * (u2 * u2))
    (b0 : 2 * u0 ≤ |n| ∧ -|n| ≤ 2 * u0) (b1 : 2 * u1 ≤ |n| ∧ -|n| ≤ 2 * u1)
    (b2 : 2 * u2 ≤ |n| ∧ -|n| ≤ 2 * u2) : m.natAbs < n.natAbs := by
  have sq : ∀ u : ℤ, 2 * u ≤ |n| ∧ -|n| ≤ 2 * u → 4 * (u * u) ≤ n * n := by
    rintro u ⟨h1, h2⟩
    have := abs_mul_abs_self n
    nlinarith
  have s0 := sq u0 b0
  have s1 := sq u1 b1
  have s2 := sq u2 b2
  have hnn : 0 < n * n := mul_self_pos.2 hn
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  by_contra hc
  replace hc := not_lt.1 hc
  have h3 : |n| * |n| ≤ |n| * |m| := mul_le_mul_of_nonneg_left hc (abs_nonneg n)
  rw [abs_mul_abs_self, ← abs_mul] at h3
  rcases abs_cases (n * m) with ⟨h4, -⟩ | ⟨h4, -⟩
  · linarith [mul_self_nonneg u2]
  · linarith [mul_self_nonneg u0, mul_self_nonneg u1]

/-- **The `CoveringRadius` copy of `def:clifford-euclidean` holds on `stdO`** for the norm
`N(x) = |nrd(x)|`. -/
theorem covering_stdO : CoveringRadius.IsRightCliffordEuclideanWith qf stdO N := by
  refine ⟨stdO_starStable', fun x hx _ => ?_, ?_⟩
  · rw [zd_iff hx]
    obtain ⟨a, b, c, d, h⟩ := hx
    rw [N_of h, h, nq_int, Int.natAbs_eq_zero]
    exact_mod_cast Iff.rfl
  rintro x hx - y hy - hNx ⟨-, hxyV⟩
  change x * transpose qf y ∈ Vec qf at hxyV
  obtain ⟨a, b, c, d, hX⟩ := hx
  obtain ⟨a', b', c', d', hY⟩ := hy
  rw [mem_Vec_iff_imK, map_mul, eE_transpose, hX, hY] at hxyV
  simp only [CasesSmall.rev, mk_mul_mk] at hxyV
  have hk : a * d' - d * a' - b * c' + c * b' = 0 := by
    have : ((a * d' - d * a' - b * c' + c * b' : ℤ) : ℚ) = 0 := by
      push_cast; linear_combination -hxyV
    exact_mod_cast this
  rw [N_of hX] at hNx
  have hn : nqZ a b c d ≠ 0 := by omega
  obtain ⟨t0, ht0⟩ := EuclideanIndefiniteOrder.exists_round
    (a * a' + b * b' - 2 * (c * c') - 2 * (d * d')) (nqZ a b c d) hn
  obtain ⟨t1, ht1⟩ := EuclideanIndefiniteOrder.exists_round
    (a * b' - b * a' + 2 * (c * d') - 2 * (d * c')) (nqZ a b c d) hn
  obtain ⟨t2, ht2⟩ := EuclideanIndefiniteOrder.exists_round
    (a * c' - c * a' + b * d' - d * b') (nqZ a b c d) hn
  set T : Clf qf := eE.symm ⟨t0, t1, t2, 0⟩ with hT
  refine ⟨T, ⟨by simpa using symm_mem_stdO t0 t1 t2 0, ?_⟩, y - x * T,
    sub_mem ⟨a', b', c', d', hY⟩ (mul_mem ⟨a, b, c, d, hX⟩ (by simpa using symm_mem_stdO t0 t1 t2 0)),
    mem_cliffordMonoid _, (add_sub_cancel _ _).symm, ?_⟩
  · show T ∈ Vec qf
    rw [mem_Vec_iff_imK, hT, eE.apply_symm_apply]
  have hR : eE (y - x * T) = ⟨((a' - (a * t0 - b * t1 + 2 * (c * t2)) : ℤ) : ℚ),
      ((b' - (a * t1 + b * t0 + 2 * (d * t2)) : ℤ) : ℚ),
      ((c' - (a * t2 + c * t0 + d * t1) : ℤ) : ℚ),
      ((d' - (d * t0 + b * t2 - c * t1) : ℤ) : ℚ)⟩ := by
    rw [map_sub, map_mul, hX, hY, hT, eE.apply_symm_apply, mk_mul_mk]
    ext <;> simp
  rw [N_of hR, N_of hX]
  refine natAbs_lt_of_bounds2 hn ?_ ht0 ht1 ht2
  simp only [nqZ]
  linear_combination (-2 * (a * d' - d * a' - b * c' + c * b')) * hk

/-! ### The `WeakEuclidean` copy fails for every norm -/

theorem isUnit_of_nq {x : Clf qf} (h : nq (eE x) ≠ 0) : IsUnit x := by
  have e : algebraMap ℚ (Clf qf) (nq (eE x)) = eE.symm ⟨nq (eE x), 0, 0, 0⟩ := by
    apply eE.injective; rw [eE.apply_symm_apply, E_algebraMap]
  refine Generation.isUnit_of_mul_eq qf (y := eE.symm (cj (eE x))) h ?_ ?_
  · rw [e]; apply eE.injective
    rw [map_mul, eE.apply_symm_apply, eE.apply_symm_apply, mul_cj_self]
  · rw [e]; apply eE.injective
    rw [map_mul, eE.apply_symm_apply, eE.apply_symm_apply, cj_mul_self]

/-- `C^× ∪ {0}` (`InMon`) contains every element of nonzero reduced norm. -/
theorem inMon_of_nq {x : Clf qf} (h : nq (eE x) ≠ 0) : InMon qf x := by
  rw [InMonBridge.inMon_iff_zero_or_cliffordGroup qf two_ne_zero qf_nondegenerate]
  exact Or.inr (Submonoid.mem_inf.2 ⟨mem_cliffordMonoid x, isUnit_of_nq h⟩)

theorem nq_ne_zero {x : Clf qf} (hx : x ∈ stdO) (hm : InMon qf x) (h0 : x ≠ 0) :
    nq (eE x) ≠ 0 := by
  intro hn
  obtain ⟨y, -, hy0, h⟩ := (zd_iff hx).2 hn
  rcases hm with h' | ⟨u, -, rfl⟩
  · exact h0 h'
  apply hy0
  rcases h with h | h
  · calc y = ↑u⁻¹ * (↑u * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h, mul_zero]
  · calc y = (y * ↑u) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h, zero_mul]

/-- `4 ∣ a² + b² - 2c² - 2d²` forces `a ≡ b ≡ c + d` mod `2`. -/
theorem parity {a b c d : ℤ} (h : 4 ∣ nqZ a b c d) : 2 ∣ a + b ∧ 2 ∣ a + c + d := by
  obtain ⟨ra, ha, rfl, h0a, h1a⟩ : ∃ r k : ℤ, a = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨a % 2, a / 2, by omega, by omega, by omega⟩
  obtain ⟨rb, hb, rfl, h0b, h1b⟩ : ∃ r k : ℤ, b = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨b % 2, b / 2, by omega, by omega, by omega⟩
  obtain ⟨rc, hc, rfl, h0c, h1c⟩ : ∃ r k : ℤ, c = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨c % 2, c / 2, by omega, by omega, by omega⟩
  obtain ⟨rd, hd, rfl, h0d, h1d⟩ : ∃ r k : ℤ, d = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨d % 2, d / 2, by omega, by omega, by omega⟩
  have e : nqZ (ra + 2 * ha) (rb + 2 * hb) (rc + 2 * hc) (rd + 2 * hd) =
      4 * (ha * ha + ha * ra + hb * hb + hb * rb - 2 * (hc * hc) - 2 * (hc * rc)
        - 2 * (hd * hd) - 2 * (hd * rd)) +
        (ra * ra + rb * rb - 2 * (rc * rc) - 2 * (rd * rd)) := by
    simp only [nqZ]; ring
  rw [e] at h
  have h' := (Int.dvd_add_right (dvd_mul_right 4 _)).1 h
  clear h e
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> interval_cases rd <;> omega

/-- The bad set: nonzero elements of `stdO ∩ InMon` with `4 ∣ nrd`. -/
def Bad (x : Clf qf) : Prop :=
  x ∈ stdO ∧ InMon qf x ∧ x ≠ 0 ∧ ∃ a b c d : ℤ, eE x = ⟨a, b, c, d⟩ ∧ 4 ∣ nqZ a b c d

/-- One descent step: given a paravector `W` of nonzero norm with `x W` integral,
`W ∉ stdO`, and `nrd(W - T) ∈ ℤ` for every integral `T`, every admissible remainder of the
division of `y = x W` by `x` lies in `Bad` and has smaller norm. -/
theorem step {N' : Clf qf → ℕ} (hE : WeakEuclidean.IsRightCliffordEuclideanWith stdO N')
    {x : Clf qf} (hB : Bad x) (W : H) (hWk : W.imK = 0) (hW : nq W ≠ 0)
    (hY : IsIntQ (eE x * W)) (hint : ∀ t0 t1 t2 t3 : ℤ, ∃ k : ℤ, nq (W - ⟨t0, t1, t2, t3⟩) = k)
    (hnot : ∀ t0 t1 t2 t3 : ℤ, W ≠ ⟨t0, t1, t2, t3⟩) : ∃ r, Bad r ∧ N' r < N' x := by
  obtain ⟨-, hzd, hdiv⟩ := hE
  obtain ⟨hx, hxm, hx0, a, b, c, d, hX, h4⟩ := hB
  have hn := nq_ne_zero hx hxm hx0
  have hNpos : 0 < N' x :=
    Nat.pos_of_ne_zero fun h0 => hn ((zd_iff' hx).1 ((hzd x hx hxm).1 h0))
  set w : Clf qf := eE.symm W with hw
  have hwV : w ∈ Vec qf := by rw [mem_Vec_iff_imK, hw, eE.apply_symm_apply]; exact hWk
  have hy : x * w ∈ stdO := by
    change IsIntQ (eE (x * w)); rw [map_mul, hw, eE.apply_symm_apply]; exact hY
  have hym : InMon qf (x * w) := by
    refine inMon_of_nq ?_
    rw [map_mul, nq_mul, hw, eE.apply_symm_apply]; exact mul_ne_zero hn hW
  have hxyV : x * transpose qf (x * w) ∈ Vec qf := by
    rw [transpose_mul, transpose_eq_self_of_mem_Vec qf hwV, ← mul_assoc]
    exact (mem_cliffordMonoid x).2 w hwV
  obtain ⟨t, ht, htV, r, hr, hrm, hyr, hlt⟩ :=
    hdiv x hx hxm (x * w) hy hym hNpos (mul_mem hx (transpose_mem hy)) hxyV
  obtain ⟨t0, t1, t2, t3, hT⟩ := ht
  have hr' : r = x * w - x * t := by rw [hyr, add_sub_cancel_left]
  have hRe : eE r = eE x * (W - ⟨t0, t1, t2, t3⟩) := by
    rw [hr', map_sub, map_mul, map_mul, hw, eE.apply_symm_apply, hT, mul_sub]
  refine ⟨r, ⟨hr, hrm, ?_, ?_⟩, hlt⟩
  · intro h0
    rw [h0, map_zero] at hRe
    exact hnot t0 t1 t2 t3 (sub_eq_zero.1 (eq_zero_of_mul_left hn hRe.symm))
  · obtain ⟨r0, r1, r2, r3, hR⟩ := hr
    refine ⟨r0, r1, r2, r3, hR, ?_⟩
    obtain ⟨k, hk⟩ := hint t0 t1 t2 t3
    have := congrArg nq hRe
    rw [nq_mul, hR, hX, nq_int, nq_int, hk] at this
    have e : nqZ r0 r1 r2 r3 = nqZ a b c d * k := by exact_mod_cast this
    rw [e]; exact Dvd.dvd.mul_right h4 k

/-- From every bad element there is a division with a bad remainder of smaller norm, using
`W = 1/2 + (3/2) e₁ + (1/2) e₂` (`nrd W = 2`). -/
theorem step' {N' : Clf qf → ℕ} (hE : WeakEuclidean.IsRightCliffordEuclideanWith stdO N')
    {x : Clf qf} (hB : Bad x) : ∃ r, Bad r ∧ N' r < N' x := by
  obtain ⟨a, b, c, d, hX, h4⟩ := hB.2.2.2
  obtain ⟨⟨m, hm⟩, ⟨l, hl⟩⟩ := parity h4
  obtain rfl : b = 2 * m - a := by omega
  obtain rfl : d = 2 * l - a - c := by omega
  refine step hE hB ⟨1 / 2, 3 / 2, 1 / 2, 0⟩ rfl (by simp [nq]; norm_num)
    ⟨2 * a - 3 * m + c, m + 2 * l - c, 3 * l - a - c, l - a - 2 * c + m, ?_⟩
    (fun t0 t1 t2 t3 => ⟨t0 * t0 - t0 + t1 * t1 - 3 * t1 + 2 - 2 * (t2 * t2) + 2 * t2
      - 2 * (t3 * t3), ?_⟩) ?_
  · rw [hX, mk_mul_mk]; ext <;> push_cast <;> ring
  · simp only [nq]; simp; ring
  · intro t0 t1 t2 t3 h
    have h' := congrArg QuaternionAlgebra.re h
    simp only at h'
    have : (2 * t0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * t0 = 1)
    omega

/-- `2 ∈ Bad`. -/
theorem bad_two : Bad (eE.symm ⟨2, 0, 0, 0⟩) := by
  have h2 : nq (eE (eE.symm ⟨2, 0, 0, 0⟩)) ≠ 0 := by
    rw [eE.apply_symm_apply]; simp [nq]
  refine ⟨⟨2, 0, 0, 0, by simp⟩, inMon_of_nq h2, fun h => ?_, 2, 0, 0, 0, by simp, by decide⟩
  rw [h, map_zero] at h2; exact h2 (by simp [nq])

/-- **The `WeakEuclidean` copy of `def:clifford-euclidean` fails on `stdO` for every norm.** -/
theorem not_weak_stdO : ¬ WeakEuclidean.IsRightCliffordEuclidean stdO := by
  rintro ⟨N', hE⟩
  have key : ∀ k : ℕ, ∀ x, Bad x → N' x = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro x hB rfl
      obtain ⟨r, hr, hlt⟩ := step' hE hB
      exact ih _ hlt r hr rfl
  exact key _ _ bad_two rfl

/-! ### The `Orders.Clifford` copy, via the item-30 transport -/

/-- The weights `d₄ = (1, -2)`: `i₁² = -1`, `i₂² = 2`. -/
def d₄ : Fin 2 → ℚ := ![1, -2]

/-- The isometry `(Fin 2 → ℚ, -(y₁² - 2y₂²)) ≅ (ℚ × ℚ, -(x² - 2y²))`. -/
def iso : (-(wSumSq d₄)).IsometryEquiv (-qf) where
  toLinearEquiv := LinearEquiv.piFinTwo ℚ (fun _ => ℚ)
  map_app' v := by
    change -(qf (v 0, v 1)) = -(wSumSq d₄ v)
    rw [qf_apply]
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, d₄]
    ring

/-- `Orders.Clifford.Clf d₄ ≃ₐ Clf (wSumSq d₄) ≃ₐ Clf qf`. -/
noncomputable abbrev Φ : CliffAuto.Orders.Clifford.Clf d₄ ≃ₐ[ℚ] Clf qf :=
  (Units.clfEquiv d₄).trans (phi iso)

theorem Phi_gen₀ : Φ (CliffAuto.Orders.Clifford.gen d₄ 0) = clfι qf (1, 0) := by
  rw [AlgEquiv.trans_apply, CliffAuto.Orders.Clifford.gen, Units.clfEquiv_ι, ← clfι, phi_ι]
  rfl

theorem Phi_gen₁ : Φ (CliffAuto.Orders.Clifford.gen d₄ 1) = clfι qf (0, 1) := by
  rw [AlgEquiv.trans_apply, CliffAuto.Orders.Clifford.gen, Units.clfEquiv_ι, ← clfι, phi_ι]
  rfl

/-- The order `stdO` transported to `Orders.Clifford.Clf d₄`. -/
noncomputable def stdO4 : Subring (CliffAuto.Orders.Clifford.Clf d₄) :=
  (comapO iso stdO).comap (Units.clfEquiv d₄).toRingEquiv.toRingHom

theorem mapO_stdO4 : mapO d₄ stdO4 = comapO iso stdO := by
  ext y
  rw [mem_mapO]
  change phi iso (Units.clfEquiv d₄ ((Units.clfEquiv d₄).symm y)) ∈ stdO ↔ phi iso y ∈ stdO
  rw [AlgEquiv.apply_symm_apply]

theorem isOrder_stdO4 : IsOrder stdO4 :=
  isOrder_comap _ (isOrder_comap _ isOrder_stdO)

theorem cliffordOrder_le_stdO4 : CliffAuto.Orders.Clifford.cliffordOrder d₄ ≤ stdO4 := by
  rw [CliffAuto.Orders.Clifford.cliffordOrder, Subring.closure_le]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · show Φ (CliffAuto.Orders.Clifford.gen d₄ 0) ∈ stdO
    rw [Phi_gen₀]; exact e₁_mem
  · show Φ (CliffAuto.Orders.Clifford.gen d₄ 1) ∈ stdO
    rw [Phi_gen₁]; exact e₂_mem

/-- The norm `|nrd|` pulled back to `Orders.Clifford.Clf d₄`. -/
noncomputable def N4 (x : CliffAuto.Orders.Clifford.Clf d₄) : ℕ := N (Φ x)

theorem covering_mapO :
    CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₄) (mapO d₄ stdO4)
      (fun z => N4 ((Units.clfEquiv d₄).symm z)) := by
  have h := covering_comap iso covering_stdO
  rw [← mapO_stdO4] at h
  simpa only [N4, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using h

theorem hzd_stdO4 : ∀ x ∈ mapO d₄ stdO4, x ∈ cliffordMonoid (wSumSq d₄) →
    (CoveringRadius.IsZeroDivisorIn (wSumSq d₄) (mapO d₄ stdO4) x ↔
      ∃ y ∈ mapO d₄ stdO4, y ≠ 0 ∧ x * y = 0) := by
  intro x hx _
  rw [mapO_stdO4] at hx ⊢
  rw [zd_comap, oneSided_comap]
  exact zd_oneSided hx

/-- The `Orders.Clifford` copy holds on `stdO4`. -/
theorem orders_stdO4 : CliffAuto.Orders.Clifford.IsRightCliffordEuclideanWith stdO4 N4 :=
  (EuclideanBridgeFull.ordersWith_iff_coveringWith stdO4 N4 hzd_stdO4).2 covering_mapO

theorem not_weak_mapO : ¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₄ stdO4) := by
  rw [mapO_stdO4]
  exact not_weak_comap iso not_weak_stdO

/-! ### Main theorem -/

/-- **`def:clifford-euclidean` (auto tex L2947-2960) on the standard order of the anisotropic
indefinite form `x² - 2y²`.** The form `qf = x² - 2y²` on `ℚ²` is nondegenerate and
anisotropic, but `Clf qf ≅ (-1, 2 / ℚ)` is split (`1 + e₁ + e₂` is a zero-divisor). The order
`stdO = ℤ⟨e₁, e₂⟩` is `*`-stable, and
* the `CoveringRadius` copy (`R^mon = 𝒪 ∩ cliffordMonoid`, L2944) holds with
  `N = |nrd|`;
* the `WeakEuclidean` copy (`R^mon = 𝒪 ∩ (C^× ∪ {0})`, L404) fails for every norm;
* the `Orders.Clifford` copy holds on the transported order `stdO4 ⊇ ℤ[i₁, i₂]` of
  `Orders.Clifford.Clf ![1, -2]`, and the `WeakEuclidean` copy fails on its image.

Divergences: right-hand copies only; the "weakly" variant (L2959) is not treated; `N` is
defined on the whole algebra. -/
theorem anisotropic_covering_and_not_weak :
    qf.Nondegenerate ∧ (∀ v, qf v = 0 → v = 0) ∧
      (∃ z w : Clf qf, z ≠ 0 ∧ w ≠ 0 ∧ z * w = 0) ∧
      IsOrder stdO ∧ IsStarStable qf stdO ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf stdO N ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean stdO ∧
      IsOrder stdO4 ∧ CliffAuto.Orders.Clifford.cliffordOrder d₄ ≤ stdO4 ∧
      CliffAuto.Orders.Clifford.IsRightCliffordEuclideanWith stdO4 N4 ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₄ stdO4) :=
  ⟨qf_nondegenerate, qf_anisotropic,
    ⟨_, _, split_witness.1, split_witness.2.1, split_witness.2.2⟩,
    isOrder_stdO, stdO_starStable, covering_stdO, not_weak_stdO,
    isOrder_stdO4, cliffordOrder_le_stdO4, orders_stdO4, not_weak_mapO⟩

end CliffAuto.Orders.EuclideanAnisotropicOrder
