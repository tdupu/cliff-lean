import CliffAuto.Orders.EuclideanIndefiniteOrder

/-!
# Weakly Clifford-Euclidean orders, and an order of `Clf(x² - y²)` that is weakly
# Clifford-Euclidean but not Clifford-Euclidean (in the `C^× ∪ {0}` reading)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`. NIGHT-QUEUE item 32.

* `def:clifford-euclidean` (L2947-2960), last sentence (L2959): "If condition
  (I:division-algorithm) holds under the further assumption `xR + yR = R`, we say that `R` is
  weakly Clifford-Euclidean."
* `rem:left-vs-right-division` (L2978): "If `R` is weakly Clifford-Euclidean, then every right
  unimodular pair `(a,b)` is right quasi-Euclidean." (Context only; not formalized here.)
* Open question (L7652): "Is there an order that is weakly Clifford-Euclidean but not
  Clifford-Euclidean?"

## Definitions (1)

Condition (I:division-algorithm) reads: for all `x, y ∈ R^mon` with `N(x) > 0` and
`x y^* ∈ Vec(R)` there are `q ∈ Vec(R)`, `r ∈ R^mon` with `y = x q + r`, `N(r) < N(x)`. The
weakly variant adds the hypothesis `xR + yR = R` to this condition only (condition 1 on `N`
and `*`-stability are kept). Two readings of `R^mon`, matching the existing copies:

* `IsWeaklyRightCliffordEuclideanWith` / `IsWeaklyRightCliffordEuclidean`:
  `R^mon = 𝒪 ∩ (C^× ∪ {0})` (`InMon`, the monoid `C_n^mon` of L404), shape of
  `WeakEuclidean.IsRightCliffordEuclideanWith`.
* `IsWeaklyRightCliffordEuclideanWithCM` / `IsWeaklyRightCliffordEuclideanCM`:
  `R^mon = 𝒪 ∩ cliffordMonoid` (L2944: "the Clifford monoid ... (Definition
  `defn:CliffordGroup`)"), shape of `CoveringRadius.IsRightCliffordEuclideanWith`.

`xR + yR = R` is the set equality `rightSpan 𝒪 x y = 𝒪` of right ideals (the existing
`WeakEuclidean.rightSpan`), which is the literal reading of the tex. `rightSpan_eq_iff` shows it
is equivalent to `∃ s t ∈ 𝒪, x s + y t = 1` (right unimodularity of the row `(x, y)`).
`weakly_of_euclidean`, `weaklyCM_of_euclidean`: Clifford-Euclidean implies weakly.

## Results on `stdO = ℤ⟨e₁, e₂⟩ ⊂ Clf(ℚ², x² - y²) ≅ M₂(ℚ)` (2), (3)

* `weakly_stdO` (2): in the `InMon` reading, `stdO` is weakly Clifford-Euclidean for
  `N(x) = |nrd(x)|`. Proof: with `n = nrd(x)` and `x⁻¹ y = (p₀ + p₁ e₁ + p₂ e₂)/n`, round each
  `pᵢ` to `uᵢ = pᵢ - n tᵢ`, `|2uᵢ| ≤ |n|`; the remainder `r = y - x t` has
  `n · nrd(r) = u₀² + u₁² - u₂²`, so `|nrd(r)| < |n|`. If `nrd(r) ≠ 0`, `r` is a unit of `Clf`
  and we are done; if all `uᵢ = 0`, `r = 0`. If `nrd(r) = 0 ≠ r` and `n` is odd, then
  `|2u₂| < |n|`, `u₂ ≠ 0`, and moving `t₂` by `±1` gives `nrd(r') = ±(|n| - 2|u₂|)`, nonzero of
  absolute value `< |n|` (`core`). If `nrd(r) = 0` and `n` is even, the pair is not unimodular
  (`not_unimod_of_even`): `a + b e₁ + c e₂ + d e₁e₂ ↦ a + b + c + d mod 2` is a ring map
  `stdO → 𝔽₂` equal to `nrd mod 2`, and `x 𝒪 + r 𝒪 = x 𝒪 + y 𝒪 = 𝒪` would force `nrd(x)` or
  `nrd(r)` odd. This is exactly the obstruction behind `not_weak_stdO`: its descent pairs
  `(x, x W)` have `4 ∣ nrd(x)` and are not unimodular.
* `weakly_not_euclidean_stdO`: `qf` nondegenerate, `stdO` a `*`-stable order, weakly
  Clifford-Euclidean (`InMon` reading, `N = |nrd|`) and not Clifford-Euclidean for any norm
  (`InMon` reading, `not_weak_stdO`).
* `weaklyCM_stdO` (3): in the `cliffordMonoid` reading `stdO` is weakly Clifford-Euclidean,
  since it is Clifford-Euclidean (`covering_stdO`); so it gives no example in that reading.

## What this answers, and what it does not

`weakly_not_euclidean_stdO` answers the L7652 question affirmatively **only** for the
`R^mon = 𝒪 ∩ (C^× ∪ {0})` reading (L404) and for an **indefinite** form `x² - y²` (an order in
the split algebra `M₂(ℚ)`). It does not answer the question in the reading of L2944
(`cliffordMonoid`; there `stdO` is fully Clifford-Euclidean), nor for the positive definite
forms of the paper's Clifford numbers `C_n`, where the two readings agree
(`EuclideanBridgeFull`) and the question stays open.

## Divergences

* "Clifford-Euclidean" in L7652 is read as right Clifford-Euclidean, as in the existing copies.
* As in the existing copies: the norm is a total function `N : Clf → ℕ` (only its values on
  `R^mon` matter); "zero-divisor" is read in `𝒪`, on either side; `Vec(R) = 𝒪 ∩ Vec`.
* The `InMon` definitions are stated over any field `K`; the `cliffordMonoid` ones over `ℚ`
  (as `CoveringRadius`). The order hypothesis is not part of either predicate (as in the
  existing copies); `isOrder_stdO` supplies it for `stdO`.
* The form is `x² - y²` on `ℚ × ℚ` (`qf = qH (-1) 1`), not a diagonal form on `Fin 2 → ℚ`;
  the `Orders.Clifford` copy is not treated.
* L2978 (weakly ⇒ unimodular pairs right quasi-Euclidean) is not formalized.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.WeaklyEuclideanOrder

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder
open CliffAuto.Orders.WeakEuclidean (rightSpan IsZeroDivisorIn)


/-! ### Definitions -/

section Defs

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-- The weakly variant of `def:clifford-euclidean`, `R^mon = 𝒪 ∩ (C^× ∪ {0})` (`InMon`, L404):
the shape of `WeakEuclidean.IsRightCliffordEuclideanWith` with condition (2), the division
algorithm, required only for pairs with `x 𝒪 + y 𝒪 = 𝒪` (`rightSpan`). -/
def IsWeaklyRightCliffordEuclideanWith (O : Subring (Clf q)) (N : Clf q → ℕ) : Prop :=
  IsStarStable q O ∧
    (∀ x ∈ O, InMon q x → (N x = 0 ↔ IsZeroDivisorIn O x)) ∧
    (∀ x ∈ O, InMon q x → ∀ y ∈ O, InMon q y → 0 < N x →
      x * transpose q y ∈ O → x * transpose q y ∈ Vec q →
      rightSpan O x y = (O : Set (Clf q)) →
      ∃ t ∈ O, t ∈ Vec q ∧ ∃ r ∈ O, InMon q r ∧ y = x * t + r ∧ N r < N x)

/-- Weakly (right) Clifford-Euclidean, `InMon` reading: for some norm `N`. -/
def IsWeaklyRightCliffordEuclidean (O : Subring (Clf q)) : Prop :=
  ∃ N : Clf q → ℕ, IsWeaklyRightCliffordEuclideanWith O N

/-- For `x, y ∈ 𝒪`, `x 𝒪 + y 𝒪 = 𝒪` iff `x s + y t = 1` for some `s, t ∈ 𝒪`. -/
theorem rightSpan_eq_iff {O : Subring (Clf q)} {x y : Clf q} (hx : x ∈ O) (hy : y ∈ O) :
    rightSpan O x y = (O : Set (Clf q)) ↔ ∃ s ∈ O, ∃ t ∈ O, x * s + y * t = 1 := by
  constructor
  · intro h
    have : (1 : Clf q) ∈ rightSpan O x y := by rw [h]; exact one_mem O
    obtain ⟨s, hs, t, ht, e⟩ := this
    exact ⟨s, hs, t, ht, e.symm⟩
  · rintro ⟨s, hs, t, ht, e⟩
    ext z
    constructor
    · rintro ⟨s', hs', t', ht', rfl⟩
      exact add_mem (mul_mem hx hs') (mul_mem hy ht')
    · intro hz
      exact ⟨s * z, mul_mem hs hz, t * z, mul_mem ht hz, by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, e, one_mul]⟩

/-- Clifford-Euclidean implies weakly Clifford-Euclidean (`InMon` reading). -/
theorem weakly_of_euclidean {O : Subring (Clf q)} {N : Clf q → ℕ}
    (h : WeakEuclidean.IsRightCliffordEuclideanWith O N) :
    IsWeaklyRightCliffordEuclideanWith O N :=
  ⟨h.1, h.2.1, fun x hx hxm y hy hym hN h1 h2 _ => h.2.2 x hx hxm y hy hym hN h1 h2⟩

end Defs

section DefsCM

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

/-- The weakly variant of `def:clifford-euclidean`, `R^mon = 𝒪 ∩ cliffordMonoid` (L2944,
`defn:CliffordGroup`): the shape of `CoveringRadius.IsRightCliffordEuclideanWith` with the
division algorithm required only for pairs with `x 𝒪 + y 𝒪 = 𝒪`. -/
def IsWeaklyRightCliffordEuclideanWithCM (O : Subring (Clf q)) (N : Clf q → ℕ) : Prop :=
  CoveringRadius.StarStable q O ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → (N x = 0 ↔ CoveringRadius.IsZeroDivisorIn q O x)) ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → ∀ y ∈ O, y ∈ cliffordMonoid q → 0 < N x →
      x * transpose q y ∈ (O : Set (Clf q)) ∩ Vec q →
      rightSpan O x y = (O : Set (Clf q)) →
      ∃ c ∈ (O : Set (Clf q)) ∩ Vec q, ∃ r ∈ O, r ∈ cliffordMonoid q ∧
        y = x * c + r ∧ N r < N x)

/-- Weakly (right) Clifford-Euclidean, `cliffordMonoid` reading: for some norm `N`. -/
def IsWeaklyRightCliffordEuclideanCM (O : Subring (Clf q)) : Prop :=
  ∃ N : Clf q → ℕ, IsWeaklyRightCliffordEuclideanWithCM q O N

/-- Clifford-Euclidean implies weakly Clifford-Euclidean (`cliffordMonoid` reading). -/
theorem weaklyCM_of_euclidean {O : Subring (Clf q)} {N : Clf q → ℕ}
    (h : CoveringRadius.IsRightCliffordEuclideanWith q O N) :
    IsWeaklyRightCliffordEuclideanWithCM q O N :=
  ⟨h.1, h.2.1, fun x hx hxm y hy hym hN h1 _ => h.2.2 x hx hxm y hy hym hN h1⟩

end DefsCM

/-! ### Integer core -/

/-- The ternary form `u₀² + u₁² - u₂²` (the reduced norm on paravectors, times `n²`). -/
def Qf (u0 u1 u2 : ℤ) : ℤ := u0 * u0 + u1 * u1 - u2 * u2

/-- The integer core of the division: rounding `pᵢ` modulo `n`, possibly moving `t₂` by `±1`,
gives `uᵢ = pᵢ - n tᵢ` with `u = 0`, or `0 < |u₀² + u₁² - u₂²| < n²`, or `n` even and
`u₀² + u₁² - u₂² = 0`. -/
theorem core (n p0 p1 p2 : ℤ) (hn : n ≠ 0) : ∃ t0 t1 t2 : ℤ,
    (p0 - n * t0 = 0 ∧ p1 - n * t1 = 0 ∧ p2 - n * t2 = 0) ∨
    (Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) ≠ 0 ∧
      |Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * t2)| < n * n) ∨
    (2 ∣ n ∧ Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) = 0) := by
  obtain ⟨t0, b0⟩ := exists_round p0 n hn
  obtain ⟨t1, b1⟩ := exists_round p1 n hn
  obtain ⟨t2, b2⟩ := exists_round p2 n hn
  have hnn : 0 < n * n := mul_self_pos.2 hn
  have sq : ∀ u : ℤ, 2 * u ≤ |n| ∧ -|n| ≤ 2 * u → 4 * (u * u) ≤ n * n := by
    rintro u ⟨h1, h2⟩
    have := abs_mul_abs_self n
    nlinarith
  have s0 := sq _ b0
  have s1 := sq _ b1
  have s2 := sq _ b2
  by_cases hQ : Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) = 0
  swap
  · refine ⟨t0, t1, t2, Or.inr (Or.inl ⟨hQ, abs_lt.2 ⟨?_, ?_⟩⟩)⟩ <;> simp only [Qf] <;>
      nlinarith [mul_self_nonneg (p0 - n * t0), mul_self_nonneg (p1 - n * t1),
        mul_self_nonneg (p2 - n * t2)]
  by_cases h2 : 2 ∣ n
  · exact ⟨t0, t1, t2, Or.inr (Or.inr ⟨h2, hQ⟩)⟩
  by_cases hu : p0 - n * t0 = 0 ∧ p1 - n * t1 = 0 ∧ p2 - n * t2 = 0
  · exact ⟨t0, t1, t2, Or.inl hu⟩
  -- `n` is odd, so `|2 u₂| < |n|`; and `u₂ ≠ 0`
  obtain ⟨u0, hu0⟩ : ∃ u, u = p0 - n * t0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, u = p1 - n * t1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, u = p2 - n * t2 := ⟨_, rfl⟩
  rw [← hu0, ← hu1, ← hu2] at hQ hu
  rw [← hu2] at b2
  have hQ' : u0 * u0 + u1 * u1 = u2 * u2 := by simp only [Qf] at hQ; linarith
  have hu2ne : u2 ≠ 0 := by
    rintro rfl
    apply hu
    have h0 : u0 * u0 + u1 * u1 = 0 := by simpa using hQ'
    have e0 : u0 * u0 = 0 := by nlinarith [mul_self_nonneg u0, mul_self_nonneg u1]
    have e1 : u1 * u1 = 0 := by nlinarith [mul_self_nonneg u0, mul_self_nonneg u1]
    exact ⟨mul_self_eq_zero.1 e0, mul_self_eq_zero.1 e1, rfl⟩
  have hb : 2 * |u2| < |n| := by
    rcases abs_choice n with hn' | hn' <;> rcases abs_choice u2 with hu' | hu' <;>
      rw [hn'] at b2 ⊢ <;> rw [hu'] <;> omega
  have hmul : 2 * (|n| * |u2|) < n * n := by
    rw [← abs_mul_abs_self n]; nlinarith [abs_pos.2 hn]
  have hle : |n * u2| = |n| * |u2| := abs_mul n u2
  rcases lt_or_gt_of_ne (mul_ne_zero hn hu2ne) with hneg | hpos
  · refine ⟨t0, t1, t2 - 1, Or.inr (Or.inl ?_)⟩
    have e : Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * (t2 - 1)) = -(2 * (n * u2)) - n * n := by
      rw [← hu0, ← hu1, show p2 - n * (t2 - 1) = u2 + n by rw [hu2]; ring]
      simp only [Qf]; linear_combination hQ'
    rw [e]
    have : -(n * u2) ≤ |n| * |u2| := by rw [← hle]; exact neg_le_abs _
    refine ⟨by nlinarith, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩
  · refine ⟨t0, t1, t2 + 1, Or.inr (Or.inl ?_)⟩
    have e : Qf (p0 - n * t0) (p1 - n * t1) (p2 - n * (t2 + 1)) = 2 * (n * u2) - n * n := by
      rw [← hu0, ← hu1, show p2 - n * (t2 + 1) = u2 - n by rw [hu2]; ring]
      simp only [Qf]; linear_combination hQ'
    rw [e]
    have : n * u2 ≤ |n| * |u2| := by rw [← hle]; exact le_abs_self _
    refine ⟨by nlinarith, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩

/-! ### The parity obstruction -/

theorem sum_coords_even {a b c d : ℤ} (h : 2 ∣ nqZ a b c d) : ∃ k, a + b + c + d = 2 * k := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ka, hka⟩ := Int.even_mul_pred_self a
  obtain ⟨kb, hkb⟩ := Int.even_mul_pred_self b
  obtain ⟨kc, hkc⟩ := Int.even_mul_succ_self c
  obtain ⟨kd, hkd⟩ := Int.even_mul_succ_self d
  refine ⟨k - ka - kb + kc + kd, ?_⟩
  simp only [nqZ] at hk
  linear_combination hk - hka - hkb + hkc + hkd

/-- If `x, z ∈ stdO` both have even reduced norm, then `x 𝒪 + z 𝒪 ≠ 𝒪`. (The map
`a + b e₁ + c e₂ + d e₁e₂ ↦ a + b + c + d mod 2` is a ring map `stdO → 𝔽₂` that agrees with
`nrd mod 2`.) -/
theorem not_unimod_of_even {x z s s' : Clf qf} {a b c d e f g h : ℤ}
    (hX : eE x = ⟨a, b, c, d⟩) (h2x : 2 ∣ nqZ a b c d) (hZ : eE z = ⟨e, f, g, h⟩)
    (h2z : 2 ∣ nqZ e f g h) (hs : s ∈ stdO) (hs' : s' ∈ stdO) (h1 : x * s + z * s' = 1) :
    False := by
  obtain ⟨α, β, γ, δ, hS⟩ := hs
  obtain ⟨α', β', γ', δ', hS'⟩ := hs'
  have hq := congrArg eE h1
  rw [map_add, map_mul, map_mul, hX, hZ, hS, hS', mk_mul_mk, mk_mul_mk, map_one] at hq
  have hre := congrArg QuaternionAlgebra.re hq
  have hi := congrArg QuaternionAlgebra.imI hq
  have hj := congrArg QuaternionAlgebra.imJ hq
  have hk := congrArg QuaternionAlgebra.imK hq
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] at hre hi hj hk
  have E : ((a + b + c + d) * (α + β + γ + δ) - 2 * ((b + c) * (β + δ)) +
      ((e + f + g + h) * (α' + β' + γ' + δ') - 2 * ((f + g) * (β' + δ')))  : ℤ) = 1 := by
    have : (((a + b + c + d) * (α + β + γ + δ) - 2 * ((b + c) * (β + δ)) +
      ((e + f + g + h) * (α' + β' + γ' + δ') - 2 * ((f + g) * (β' + δ')))  : ℤ) : ℚ) = 1 := by
      push_cast; linear_combination hre + hi + hj + hk
    exact_mod_cast this
  obtain ⟨k, hk'⟩ := sum_coords_even h2x
  obtain ⟨l, hl'⟩ := sum_coords_even h2z
  rw [hk', hl'] at E
  exact (by norm_num : ¬ (2 : ℤ) ∣ 1)
    ⟨k * (α + β + γ + δ) - (b + c) * (β + δ) + (l * (α' + β' + γ' + δ') - (f + g) * (β' + δ')),
      by linear_combination -E⟩


/-! ### `stdO` is weakly Clifford-Euclidean in the `InMon` reading -/

theorem nq_cj (z : H) : nq (cj z) = nq z := by simp [nq, cj]

/-- **`stdO` is weakly Clifford-Euclidean in the `InMon` reading** (`def:clifford-euclidean`,
L2959, with `R^mon = 𝒪 ∩ (C^× ∪ {0})` of L404), for the norm `N(x) = |nrd(x)|`. Divergences: see
the file header. -/
theorem weakly_stdO : IsWeaklyRightCliffordEuclideanWith stdO N := by
  refine ⟨stdO_starStable, fun x hx _ => ?_, ?_⟩
  · rw [zd_iff' hx]
    obtain ⟨a, b, c, d, h⟩ := hx
    rw [N_of h, h, nq_int, Int.natAbs_eq_zero]
    exact_mod_cast Iff.rfl
  rintro x hx - y hy - hNx - hxyV hspan
  obtain ⟨s, hs, s', hs', h1⟩ := (rightSpan_eq_iff hx hy).1 hspan
  have hxO := hx
  have hyO := hy
  obtain ⟨a, b, c, d, hX⟩ := hx
  obtain ⟨a', b', c', d', hY⟩ := hy
  rw [mem_Vec_iff_imK, map_mul, eE_transpose, hX, hY] at hxyV
  simp only [CasesSmall.rev, mk_mul_mk] at hxyV
  have hk : a * d' - d * a' - b * c' + c * b' = 0 := by
    have : ((a * d' - d * a' - b * c' + c * b' : ℤ) : ℚ) = 0 := by
      push_cast; linear_combination -hxyV
    exact_mod_cast this
  have hkQ : ((a : ℚ) * d' - d * a' - b * c' + c * b') = 0 := by exact_mod_cast hk
  rw [N_of hX] at hNx
  have hn : nqZ a b c d ≠ 0 := by omega
  obtain ⟨t0, t1, t2, hcase⟩ := core (nqZ a b c d) (a * a' + b * b' - c * c' - d * d')
    (a * b' - b * a' + c * d' - d * c') (a * c' - c * a' + b * d' - d * b') hn
  set T : Clf qf := eE.symm ⟨t0, t1, t2, 0⟩ with hT
  have hTO : T ∈ stdO := by simpa using symm_mem_stdO t0 t1 t2 0
  have hTV : T ∈ Vec qf := by rw [mem_Vec_iff_imK, hT, eE.apply_symm_apply]
  have hrO : y - x * T ∈ stdO := sub_mem hyO (mul_mem hxO hTO)
  have hR : eE (y - x * T) = ⟨((a' - (a * t0 - b * t1 + c * t2) : ℤ) : ℚ),
      ((b' - (a * t1 + b * t0 + d * t2) : ℤ) : ℚ), ((c' - (a * t2 + c * t0 + d * t1) : ℤ) : ℚ),
      ((d' - (d * t0 + b * t2 - c * t1) : ℤ) : ℚ)⟩ := by
    rw [map_sub, map_mul, hX, hY, hT, eE.apply_symm_apply, mk_mul_mk]
    ext <;> simp
  have hQ : nqZ a b c d * nqZ (a' - (a * t0 - b * t1 + c * t2)) (b' - (a * t1 + b * t0 + d * t2))
      (c' - (a * t2 + c * t0 + d * t1)) (d' - (d * t0 + b * t2 - c * t1)) =
      Qf (a * a' + b * b' - c * c' - d * d' - nqZ a b c d * t0)
        (a * b' - b * a' + c * d' - d * c' - nqZ a b c d * t1)
        (a * c' - c * a' + b * d' - d * b' - nqZ a b c d * t2) := by
    simp only [nqZ, Qf]
    linear_combination (-(a * d' - d * a' - b * c' + c * b')) * hk
  have hnq : nq (eE x) ≠ 0 := by rw [hX, nq_int]; exact_mod_cast hn
  rcases hcase with ⟨e0, e1, e2⟩ | ⟨hQ0, hQlt⟩ | ⟨h2, hQ0⟩
  · -- `x⁻¹ y ∈ Vec(𝒪)`: remainder `0`
    have e0' : ((a * a' + b * b' - c * c' - d * d' - nqZ a b c d * t0 : ℤ) : ℚ) = 0 := by
      exact_mod_cast e0
    have e1' : ((a * b' - b * a' + c * d' - d * c' - nqZ a b c d * t1 : ℤ) : ℚ) = 0 := by
      exact_mod_cast e1
    have e2' : ((a * c' - c * a' + b * d' - d * b' - nqZ a b c d * t2 : ℤ) : ℚ) = 0 := by
      exact_mod_cast e2
    simp only [nqZ] at e0' e1' e2'
    push_cast at e0' e1' e2'
    have hc : cj (eE x) * eE (y - x * T) = 0 := by
      rw [hX, hR]
      simp only [cj, mk_mul_mk]
      ext
      · simp; linear_combination e0'
      · simp; linear_combination e1'
      · simp; linear_combination e2'
      · simp; linear_combination hkQ
    have hr0 : y - x * T = 0 := by
      have h0 := eq_zero_of_mul_left (by rw [nq_cj]; exact hnq) hc
      exact (map_eq_zero_iff eE eE.injective).1 h0
    refine ⟨T, hTO, hTV, y - x * T, hrO, ?_, (add_sub_cancel _ _).symm, ?_⟩
    · rw [hr0]; exact WeakEuclidean.inMon_zero
    · rw [hr0, N_of (show eE 0 = ⟨((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ by
        rw [map_zero]; ext <;> simp), N_of hX]
      have : nqZ 0 0 0 0 = 0 := by simp [nqZ]
      rw [this]; exact hNx
  · -- remainder of nonzero reduced norm, smaller in absolute value
    rw [← hQ] at hQ0 hQlt
    have hm : nqZ (a' - (a * t0 - b * t1 + c * t2)) (b' - (a * t1 + b * t0 + d * t2))
        (c' - (a * t2 + c * t0 + d * t1)) (d' - (d * t0 + b * t2 - c * t1)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ0; exact hQ0 rfl
    refine ⟨T, hTO, hTV, y - x * T, hrO, inMon_of_nq ?_, (add_sub_cancel _ _).symm, ?_⟩
    · rw [hR, nq_int]; exact_mod_cast hm
    · rw [N_of hR, N_of hX, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
      have h3 : |nqZ a b c d| * |nqZ (a' - (a * t0 - b * t1 + c * t2))
          (b' - (a * t1 + b * t0 + d * t2)) (c' - (a * t2 + c * t0 + d * t1))
          (d' - (d * t0 + b * t2 - c * t1))| < |nqZ a b c d| * |nqZ a b c d| := by
        rw [← abs_mul, abs_mul_abs_self]; exact hQlt
      exact lt_of_mul_lt_mul_left h3 (abs_nonneg _)
  · -- the parity obstruction: impossible for a unimodular pair
    exfalso
    rw [← hQ] at hQ0
    have hm := (mul_eq_zero.1 hQ0).resolve_left hn
    refine not_unimod_of_even hX h2 hR (by rw [hm]; exact dvd_zero 2) (add_mem hs (mul_mem hTO hs')) hs' ?_
    rw [← h1]; noncomm_ring

/-- **A weakly Clifford-Euclidean order that is not Clifford-Euclidean, in the `InMon`
reading** (L7652 question; `def:clifford-euclidean`, L2947-2960). For the indefinite form
`x² - y²` on `ℚ²`, `stdO = ℤ⟨e₁, e₂⟩` is a `*`-stable order which is weakly right
Clifford-Euclidean for `N = |nrd|` and not right Clifford-Euclidean for any norm, both with
`R^mon = 𝒪 ∩ (C^× ∪ {0})` (L404). Not an answer in the L2944 `cliffordMonoid` reading
(`weaklyCM_stdO`, `covering_stdO`), nor for positive definite forms. -/
theorem weakly_not_euclidean_stdO :
    qf.Nondegenerate ∧ IsOrder stdO ∧ IsStarStable qf stdO ∧
      IsWeaklyRightCliffordEuclideanWith stdO N ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean stdO :=
  ⟨qH_nondegenerate two_ne_zero (by norm_num) (by norm_num), isOrder_stdO, stdO_starStable,
    weakly_stdO, not_weak_stdO⟩

/-- (3) In the `cliffordMonoid` reading (L2944) `stdO` is weakly Clifford-Euclidean for
`N = |nrd|`, because it is Clifford-Euclidean (`covering_stdO`). -/
theorem weaklyCM_stdO : IsWeaklyRightCliffordEuclideanWithCM qf stdO N :=
  weaklyCM_of_euclidean qf covering_stdO

end CliffAuto.Orders.WeaklyEuclideanOrder
