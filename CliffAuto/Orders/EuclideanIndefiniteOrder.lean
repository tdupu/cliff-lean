import CliffAuto.Clifford.SL2ModelBridge
import CliffAuto.Orders.WeakEuclidean

/-!
# The copies of `def:clifford-euclidean` disagree on a genuine order of `Clf(x² - y²)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`def:clifford-euclidean` (L2947-2960). NIGHT-QUEUE item 28 (AUDIT §6 gap 2, order case).
Item 22 (`Orders/EuclideanIndefinite.lean`) separated the `CoveringRadius` and `WeakEuclidean`
copies on the rank-2 subring `ℤ[e]`, `e² = 0`, which is not an order. This file separates them
on a **genuine order** (outcome (A)).

## Setting

* Form: `qf = x² - y²` on `ℚ × ℚ`, as `SL2QuatBridge.qH (-1) 1` (`qf_apply`). It is
  nondegenerate and indefinite. With the paper's convention `Clf q = CliffordAlgebra (-q)`,
  `e₁² = -1`, `e₂² = 1`, so `Clf qf ≅ (-1, 1 / ℚ) ≅ M₂(ℚ)` (`eE = SL2QuatBridge.E (-1) 1`).
* Order: `stdO = ℤ⟨e₁, e₂⟩ = ℤ + ℤ e₁ + ℤ e₂ + ℤ e₁e₂`, the elements with integral quaternion
  coordinates. `isOrder_stdO : IsOrder stdO` (`Orders/Basic.lean`: finitely generated over `ℤ`,
  spans `Clf qf` over `ℚ`); `stdO_starStable`: it is `*`-stable.

## Results

* `covering_stdO`: the `CoveringRadius` copy (`R^mon = 𝒪 ∩ cliffordMonoid`, the
  `defn:CliffordGroup` monoid) holds for `N(x) = |nrd(x)|`,
  `nrd(a + b e₁ + c e₂ + d e₁e₂) = a² + b² - c² - d²`. Here every element lies in
  `cliffordMonoid` (`SL2QuatBridge.mem_cliffordMonoid`). Division: `v = x⁻¹ y` is a Clifford
  vector `(α, β, γ)`; rounding each coordinate gives a remainder `r = x (v - t)` with
  `nrd(r) = nrd(x) (α² + β² - γ²)` and `-1/4 ≤ α² + β² - γ² ≤ 1/2`. The remainder may be a
  zero-divisor (`N(r) = 0`).
* `not_weak_stdO`: the `WeakEuclidean` copy (`R^mon = 𝒪 ∩ (C^× ∪ {0})`, `InMon`) fails for
  **every** norm `N`. In this algebra `InMon` is `{0} ∪ units` (`inMon_of_nq`), so a remainder
  must be `0` or invertible. Descent on the set `Bad` of nonzero invertible `x ∈ stdO` with
  `4 ∣ nrd(x)` (it contains `2`, `bad_two`): `4 ∣ nrd(x)` forces `a ≡ c, b ≡ d` or
  `a ≡ d, b ≡ c` mod `2` (`parity`), so `y = x W` is integral for `W = 1/2 + e₁ + e₂/2`,
  resp. `W = 1 + e₁/2 + e₂/2`. Then `y ∈ InMon`, `x y^* ∈ Vec(𝒪)`, and every remainder
  `r = x (W - t)`, `t ∈ Vec(𝒪)`, is nonzero (`W ∉ Vec(𝒪)`) with
  `nrd(r) = nrd(x) nrd(W - t)`, `nrd(W - t) ∈ ℤ`; so `r ∈ Bad` and `N(r) < N(x)` (`step`,
  `step'`), an infinite descent.
* `covering_and_not_weak_stdO`: the combination, with `qf.Nondegenerate`, `IsOrder stdO` and
  `*`-stability.

## Divergences

* The `Orders.Clifford` copy (stated for `CliffordAlgebra (mathlibForm d)` on `Fin k → ℚ`) is not
  treated: the form here lives on `ℚ × ℚ`, and transporting the predicate along the isometry
  `(Fin 2 → ℚ, wSumSq ![1, -1]) ≅ (ℚ × ℚ, qf)` is not done. `EuclideanBridgeFull` relates it to
  the `CoveringRadius` copy when the zero-divisor notions agree.
* The form is `x² - y²` on `ℚ × ℚ` rather than `wSumSq ![1, -1]` on `Fin 2 → ℚ` (`d₂` of item
  22); the two are isometric.
* Only the right-hand copies are compared; the "weakly Clifford-Euclidean" variant (extra
  hypothesis `xR + yR = R`, L2959) is not formalized in either copy and is not treated.

## What the separation means

The two copies differ only in `R^mon`. In the `cliffordMonoid` reading (the manuscript's,
L2944: "`R^mon` denotes the Clifford monoid ... (Definition `defn:CliffordGroup`)"), zero-divisor
remainders with `N = 0` are allowed, and `stdO` is Clifford-Euclidean. In the `C^× ∪ {0}`
reading (L404, introduced for the definite `C_n`), they are not, and `stdO` is not
Clifford-Euclidean for any norm. So for orders of isotropic algebras the two readings are
genuinely different properties; `EuclideanBridgeFull` shows they agree when the two monoids
agree on `𝒪` (for instance positive definite forms).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.EuclideanIndefiniteOrder

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge
open scoped Quaternion

/-! ### The model -/

/-- The form `x² - y²` on `ℚ × ℚ`. -/
abbrev qf : QuadraticForm ℚ (ℚ × ℚ) := qH (-1 : ℚ) 1

theorem qf_apply (v : ℚ × ℚ) : qf v = v.1 * v.1 - v.2 * v.2 := by
  simp [CliffordAlgebraQuaternion.Q_apply]; ring

/-- The quaternion model `(-1, 1 / ℚ)`: `i² = -1`, `j² = 1`, `k = i j`. -/
abbrev H := ℍ[ℚ,-1,0,1]

/-- `Clf(ℚ², x² - y²) ≃ (-1, 1 / ℚ)`. -/
noncomputable abbrev eE : Clf qf ≃ₐ[ℚ] H := E (-1 : ℚ) 1

theorem mk_mul_mk (a b c d a' b' c' d' : ℚ) :
    (⟨a, b, c, d⟩ : H) * ⟨a', b', c', d'⟩ =
      ⟨a * a' - b * b' + c * c' + d * d', a * b' + b * a' - c * d' + d * c',
        a * c' + c * a' - b * d' + d * b', a * d' + d * a' + b * c' - c * b'⟩ := by
  ext <;> simp <;> ring

/-- The reduced norm `x₀² + x₁² - x₂² - x₃²`. -/
def nq (z : H) : ℚ := z.re * z.re + z.imI * z.imI - z.imJ * z.imJ - z.imK * z.imK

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

/-! ### The standard order `ℤ⟨i, j⟩ = ℤ + ℤ i + ℤ j + ℤ k` -/

/-- Integral coordinates. -/
def IsIntQ (z : H) : Prop := ∃ a b c d : ℤ, z = ⟨a, b, c, d⟩

/-- The standard order `ℤ⟨e₁, e₂⟩ = ℤ + ℤ e₁ + ℤ e₂ + ℤ e₁ e₂` of `Clf(ℚ², x² - y²)`. -/
noncomputable def stdO : Subring (Clf qf) where
  carrier := {x | IsIntQ (eE x)}
  mul_mem' := by
    rintro x y ⟨a, b, c, d, hx⟩ ⟨a', b', c', d', hy⟩
    refine ⟨a * a' - b * b' + c * c' + d * d', a * b' + b * a' - c * d' + d * c',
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

theorem mem_stdO {x : Clf qf} : x ∈ stdO ↔ IsIntQ (eE x) := Iff.rfl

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


/-! ### `stdO` is an order -/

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

/-- **`stdO` is an order** (`IsOrder`: finitely generated, spans `Clf` over `ℚ`). -/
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

/-- The integer reduced norm `a² + b² - c² - d²`. -/
def nqZ (a b c d : ℤ) : ℤ := a * a + b * b - c * c - d * d

theorem nq_int (a b c d : ℤ) : nq ⟨a, b, c, d⟩ = (nqZ a b c d : ℚ) := by
  simp [nq, nqZ]

/-- The norm `N(x) = |nrd(x)|`. -/
noncomputable def N (x : Clf qf) : ℕ := (nq (eE x)).num.natAbs

theorem N_of {x : Clf qf} {a b c d : ℤ} (h : eE x = ⟨a, b, c, d⟩) :
    N x = (nqZ a b c d).natAbs := by
  rw [N, h, nq_int, Rat.num_intCast]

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
    obtain ⟨a, b, c, d, h⟩ := hx
    refine ⟨eE.symm (cj (eE x)), ?_, ?_, Or.inl ?_⟩
    · rw [h]; exact ⟨a, -b, -c, -d, by simp [cj]⟩
    · intro h0
      apply hx0
      have h1 : cj (eE x) = 0 := by rw [← eE.apply_symm_apply (cj (eE x)), h0, map_zero]
      have h2 : eE x = 0 := by
        have := congrArg cj h1
        rw [show cj (cj (eE x)) = eE x by simp [cj]] at this
        rw [this]; ext <;> simp [cj]
      rw [← eE.symm_apply_apply x, h2, map_zero]
    · apply eE.injective
      rw [map_mul, eE.apply_symm_apply, mul_cj_self, hn, map_zero]; rfl

theorem zd_iff' {x : Clf qf} (hx : x ∈ stdO) :
    WeakEuclidean.IsZeroDivisorIn stdO x ↔ nq (eE x) = 0 := zd_iff hx

/-! ### Integer rounding -/

theorem exists_round (p n : ℤ) (hn : n ≠ 0) :
    ∃ t : ℤ, 2 * (p - n * t) ≤ |n| ∧ -|n| ≤ 2 * (p - n * t) := by
  have e := Int.mul_ediv_add_emod p n
  have h0 := Int.emod_nonneg p hn
  have h1 : p % n < |n| := by
    have := Int.emod_lt p hn; simpa [Int.natCast_natAbs] using this
  by_cases hs : 2 * (p % n) ≤ |n|
  · refine ⟨p / n, ?_⟩
    rw [show p - n * (p / n) = p % n by linarith]
    constructor <;> linarith [abs_nonneg n]
  · rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨p / n - 1, ?_⟩
      rw [show p - n * (p / n - 1) = p % n + n by rw [mul_sub, mul_one]; linarith]
      rw [abs_of_neg hneg] at hs h1 ⊢
      constructor <;> linarith
    · refine ⟨p / n + 1, ?_⟩
      rw [show p - n * (p / n + 1) = p % n - n by rw [mul_add, mul_one]; linarith]
      rw [abs_of_pos hpos] at hs h1 ⊢
      constructor <;> linarith

theorem natAbs_lt_of_bounds {n m u0 u1 u2 : ℤ} (hn : n ≠ 0)
    (h : n * m = u0 * u0 + u1 * u1 - u2 * u2)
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

/-! ### The `CoveringRadius` copy holds -/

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
  obtain ⟨t0, ht0⟩ := exists_round (a * a' + b * b' - c * c' - d * d') (nqZ a b c d) hn
  obtain ⟨t1, ht1⟩ := exists_round (a * b' - b * a' + c * d' - d * c') (nqZ a b c d) hn
  obtain ⟨t2, ht2⟩ := exists_round (a * c' - c * a' + b * d' - d * b') (nqZ a b c d) hn
  set T : Clf qf := eE.symm ⟨t0, t1, t2, 0⟩ with hT
  refine ⟨T, ⟨by simpa using symm_mem_stdO t0 t1 t2 0, ?_⟩, y - x * T,
    sub_mem ⟨a', b', c', d', hY⟩ (mul_mem ⟨a, b, c, d, hX⟩ (by simpa using symm_mem_stdO t0 t1 t2 0)),
    mem_cliffordMonoid _, (add_sub_cancel _ _).symm, ?_⟩
  · show T ∈ Vec qf
    rw [mem_Vec_iff_imK, hT, eE.apply_symm_apply]
  have hR : eE (y - x * T) = ⟨((a' - (a * t0 - b * t1 + c * t2) : ℤ) : ℚ),
      ((b' - (a * t1 + b * t0 + d * t2) : ℤ) : ℚ), ((c' - (a * t2 + c * t0 + d * t1) : ℤ) : ℚ),
      ((d' - (d * t0 + b * t2 - c * t1) : ℤ) : ℚ)⟩ := by
    rw [map_sub, map_mul, hX, hY, hT, eE.apply_symm_apply, mk_mul_mk]
    ext <;> simp
  rw [N_of hR, N_of hX]
  refine natAbs_lt_of_bounds hn ?_ ht0 ht1 ht2
  simp only [nqZ]
  linear_combination (-(a * d' - d * a' - b * c' + c * b')) * hk


/-! ### The `WeakEuclidean` copy fails for every norm -/

theorem isUnit_of_nq {x : Clf qf} (h : nq (eE x) ≠ 0) : IsUnit x := by
  have e : algebraMap ℚ (Clf qf) (nq (eE x)) = eE.symm ⟨nq (eE x), 0, 0, 0⟩ := by
    apply eE.injective; rw [eE.apply_symm_apply, E_algebraMap]
  refine Generation.isUnit_of_mul_eq qf (y := eE.symm (cj (eE x))) h ?_ ?_
  · rw [e]; apply eE.injective
    rw [map_mul, eE.apply_symm_apply, eE.apply_symm_apply, mul_cj_self]
  · rw [e]; apply eE.injective
    rw [map_mul, eE.apply_symm_apply, eE.apply_symm_apply, cj_mul_self]

/-- In `Clf(ℚ², x² - y²)` the monoid `C^× ∪ {0}` (`InMon`) contains every element of nonzero
reduced norm. -/
theorem inMon_of_nq {x : Clf qf} (h : nq (eE x) ≠ 0) : InMon qf x := by
  rw [InMonBridge.inMon_iff_zero_or_cliffordGroup qf two_ne_zero
    (qH_nondegenerate two_ne_zero (by norm_num) (by norm_num))]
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

/-- `4 ∣ a² + b² - c² - d²` forces `a ≡ c, b ≡ d` or `a ≡ d, b ≡ c` mod `2`. -/
theorem parity {a b c d : ℤ} (h : 4 ∣ nqZ a b c d) :
    (2 ∣ a + c ∧ 2 ∣ b + d) ∨ (2 ∣ a + d ∧ 2 ∣ b + c) := by
  obtain ⟨ra, ha, rfl, h0a, h1a⟩ : ∃ r k : ℤ, a = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨a % 2, a / 2, by omega, by omega, by omega⟩
  obtain ⟨rb, hb, rfl, h0b, h1b⟩ : ∃ r k : ℤ, b = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨b % 2, b / 2, by omega, by omega, by omega⟩
  obtain ⟨rc, hc, rfl, h0c, h1c⟩ : ∃ r k : ℤ, c = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨c % 2, c / 2, by omega, by omega, by omega⟩
  obtain ⟨rd, hd, rfl, h0d, h1d⟩ : ∃ r k : ℤ, d = r + 2 * k ∧ 0 ≤ r ∧ r < 2 :=
    ⟨d % 2, d / 2, by omega, by omega, by omega⟩
  have e : nqZ (ra + 2 * ha) (rb + 2 * hb) (rc + 2 * hc) (rd + 2 * hd) =
      4 * (ha * ha + ha * ra + hb * hb + hb * rb - hc * hc - hc * rc - hd * hd - hd * rd) +
        (ra * ra + rb * rb - rc * rc - rd * rd) := by
    simp only [nqZ]; ring
  rw [e] at h
  have h' := (Int.dvd_add_right (dvd_mul_right 4 _)).1 h
  clear h e
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> interval_cases rd <;> omega

/-- The bad set: nonzero elements of `stdO ∩ InMon` with `4 ∣ nrd`. -/
def Bad (x : Clf qf) : Prop :=
  x ∈ stdO ∧ InMon qf x ∧ x ≠ 0 ∧ ∃ a b c d : ℤ, eE x = ⟨a, b, c, d⟩ ∧ 4 ∣ nqZ a b c d

/-- One descent step: given a paravector `W` of norm `1` with `x W` integral, `W ∉ Vec(stdO)`,
and `nrd(W - T) ∈ ℤ` for every integral `T`, the division of `y = x W` by `x` has only
remainders in `Bad` (of smaller norm). -/
theorem step {N' : Clf qf → ℕ} (hE : WeakEuclidean.IsRightCliffordEuclideanWith stdO N')
    {x : Clf qf} (hB : Bad x) (W : H) (hWk : W.imK = 0) (hW1 : nq W = 1)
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
    rw [map_mul, nq_mul, hw, eE.apply_symm_apply, hW1, mul_one]; exact hn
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

/-- From every bad element there is a division with a bad remainder of smaller norm. -/
theorem step' {N' : Clf qf → ℕ} (hE : WeakEuclidean.IsRightCliffordEuclideanWith stdO N')
    {x : Clf qf} (hB : Bad x) : ∃ r, Bad r ∧ N' r < N' x := by
  obtain ⟨a, b, c, d, hX, h4⟩ := hB.2.2.2
  rcases parity h4 with ⟨⟨m, hm⟩, ⟨l, hl⟩⟩ | ⟨⟨m, hm⟩, ⟨l, hl⟩⟩
  · -- `a ≡ c`, `b ≡ d`: `W = 1/2 + e₁ + e₂/2`
    obtain rfl : c = 2 * m - a := by omega
    obtain rfl : d = 2 * l - b := by omega
    refine step hE hB ⟨1 / 2, 1, 1 / 2, 0⟩ rfl (by simp [nq])
      ⟨m - b, a + l, m + 2 * l - b, l - 2 * m + a, ?_⟩ (fun t0 t1 t2 t3 =>
        ⟨t0 * t0 - t0 + (1 - t1) * (1 - t1) - t2 * t2 + t2 - t3 * t3, ?_⟩) ?_
    · rw [hX, mk_mul_mk]; ext <;> push_cast <;> ring
    · simp only [nq]; simp; ring
    · intro t0 t1 t2 t3 h
      have h' := congrArg QuaternionAlgebra.re h
      simp only at h'
      have : (2 * t0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * t0 = 1)
      omega
  · -- `a ≡ d`, `b ≡ c`: `W = 1 + e₁/2 + e₂/2`
    obtain rfl : d = 2 * m - a := by omega
    obtain rfl : c = 2 * l - b := by omega
    refine step hE hB ⟨1, 1 / 2, 1 / 2, 0⟩ rfl (by simp [nq])
      ⟨a + l - b, m + b, m + 2 * l - b, 2 * m - a + b - l, ?_⟩ (fun t0 t1 t2 t3 =>
        ⟨(1 - t0) * (1 - t0) + t1 * t1 - t1 - t2 * t2 + t2 - t3 * t3, ?_⟩) ?_
    · rw [hX, mk_mul_mk]; ext <;> push_cast <;> ring
    · simp only [nq]; simp; ring
    · intro t0 t1 t2 t3 h
      have h' := congrArg QuaternionAlgebra.imI h
      simp only at h'
      have : (2 * t1 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * t1 = 1)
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


/-! ### Main theorem -/

/-- **The copies of `def:clifford-euclidean` disagree on a genuine order of an indefinite
algebra.** For `q = x² - y²` on `ℚ²` (nondegenerate, indefinite; `Clf q ≅ (-1, 1 / ℚ) ≅ M₂(ℚ)`),
the standard order `stdO = ℤ⟨e₁, e₂⟩ = ℤ + ℤ e₁ + ℤ e₂ + ℤ e₁e₂` is a `*`-stable order on which
* the `CoveringRadius` copy (`R^mon = 𝒪 ∩ cliffordMonoid`) holds for `N(x) = |nrd(x)|`, and
* the `WeakEuclidean` copy (`R^mon = 𝒪 ∩ (C^× ∪ {0})`, `InMon`) fails for every norm `N`. -/
theorem covering_and_not_weak_stdO :
    qf.Nondegenerate ∧ IsOrder stdO ∧ IsStarStable qf stdO ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf stdO N ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean stdO :=
  ⟨qH_nondegenerate two_ne_zero (by norm_num) (by norm_num), isOrder_stdO, stdO_starStable,
    covering_stdO, not_weak_stdO⟩

end CliffAuto.Orders.EuclideanIndefiniteOrder
