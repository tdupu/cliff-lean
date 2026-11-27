import CliffAuto.Orders.QuasiEuclidean
import CliffAuto.Orders.EuclideanAnisotropicOrder

/-!
# (C2) of `rem:left-vs-right-division` in the `cliffordMonoid` reading, without `alg:gcd`'s hypothesis

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`rem:left-vs-right-division` (L2963-2985), item 2. NIGHT-QUEUE item 41.

* (C2) L2978: "If `R` is weakly Clifford-Euclidean, then every right unimodular pair `(a,b)` is
  right quasi-Euclidean."
* L2944: "Recall that `R^mon` denotes the Clifford monoid of an order of a Clifford algebra `R`
  (Definition `defn:CliffordGroup`)." This is the reading used here: `R^mon = 𝒪 ∩ cliffordMonoid`
  (`WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM`).
* `def:clifford-euclidean` (L2947-2960), last sentence L2959: weakly means the division algorithm
  is only required when `xR + yR = R`.
* L2979: "Algorithm `alg:gcd` proves these statements." `alg:gcd` (L2999-3014) assumes "that `0`
  is the only zero-divisor in `R^mon` (for example, `q` positive definite), so that `N(r)=0`
  forces `r=0`." Item 37 (`QuasiEuclidean.lean`) proved C2 in this reading **with** that
  hypothesis (`quasiEuclidean_of_weaklyCM_unimodular`, hypothesis `hz`). This file drops it.
* Right unimodular (`def:right-unimodular`, L2883-2885): `(* *; a b) ∈ SL_2(𝒪)`.

## What is decided

1. **Where the descent can stop** (`quasiEuclidean_of_weaklyCM_of_stuck`). Without `hz`, the
   descent of `alg:gcd` from a pair with `a, b ∈ R^mon`, `b a^* ∈ Vec`, `b𝒪 + a𝒪 = 𝒪` keeps all
   these conditions (`rem:still-vec`), and it can only stop at a pair whose second entry `b` is
   a **nonzero** element of `R^mon` with `N(b) = 0`, i.e. a nonzero zero-divisor of `𝒪`
   (condition 1 of `def:clifford-euclidean`). The theorem: if every such *stuck* pair is right
   quasi-Euclidean, every pair satisfying the conditions is. (`hz` makes the hypothesis vacuous.)
   The first pair of a right unimodular row is never stuck (its entries lie in `C^× ∪ {0}`, so a
   nonzero `b` is a unit and `N(b) > 0`); later remainders may be.
2. **C2 holds as printed whenever the two readings of `R^mon` agree on `𝒪`**
   (`quasiEuclidean_of_weaklyCM_of_mon`, hypothesis `hmon`: every element of `𝒪 ∩ cliffordMonoid`
   lies in `C^× ∪ {0}`). `hmon` refers to `𝒪` and `q` only, not to the norm `N`, and with
   condition 1 it implies `hz` (`hz_of_mon`). In particular **C2 holds in the L2944 reading for
   every positive definite rational form** (`quasiEuclidean_of_weaklyCM_of_pos`), which is the
   paper's setting (the Clifford numbers `C_n`): no extra hypothesis is needed there, because a
   positive definite `q` gives `hmon` (`EuclideanBridgeFull.inMon_iff_cliffordMonoid_of_pos`).
3. **`hz` is not necessary.** Both test orders are weakly Clifford-Euclidean in the L2944 reading,
   violate `hz` **for every admissible norm** (they have nonzero zero-divisors in `R^mon`, and
   condition 1 forces `N = 0` on them), and still satisfy C2:
   * `c2CM_indefinite`: `stdO = ℤ⟨e₁, e₂⟩ ⊂ Clf(ℚ², x² - y²)` (isotropic form), via
     item 32's `weakly_stdO` (the `C^× ∪ {0}` reading) and item 37's
     `quasiEuclidean_unimodular_stdO`.
   * `c2CM_anisotropic`: `stdO = ℤ⟨e₁, e₂⟩ ⊂ Clf(ℚ², x² - 2y²)` (anisotropic form, split
     algebra), via the new `weakly_stdO2`: this order is weakly Clifford-Euclidean in the
     `C^× ∪ {0}` reading for `N = |nrd|`, although it is not Clifford-Euclidean in that reading
     for any norm (item 31's `not_weak_stdO`). The proof: round `x̄ y / nrd(x)` coordinatewise
     (`|uᵢ| ≤ |n|/2`, so `|u₀² + u₁² - 2u₂²| ≤ n²/2`); if the remainder has norm `0` and is
     nonzero, then `(u₀, u₁) ≠ 0`; for odd `n` moving `t₀` or `t₁` by `±1` gives remainder norm
     `±(|n| - 2|uᵢ|) ≠ 0` (`core2`); for even `n` the pair is not unimodular, because
     `a + b e₁ + c e₂ + d e₁e₂ ↦ a + b mod 2` is a ring map `𝒪 → 𝔽₂` agreeing with `nrd mod 2`
     (`not_unimod_of_even2`).

## Mathematical remark on the general question (not formalized)

C2's conclusion is a property of the ring `𝒪` alone (a right unimodular row is right
quasi-Euclidean iff it reduces to `(u, 0)` by the steps `(a, b) ↦ (b, a - b t)`, a GE₂-type
condition in the sense of Cohn). In the L2944 reading the weakly Clifford-Euclidean hypothesis can
be almost empty for orders in split algebras: when every rational paravector `w` (with the
relevant coprimality) has some `t ∈ Vec(𝒪)` with `w - t` isotropic, the norm
`N = 1` on non-zero-divisors and `N = 0` on zero-divisors satisfies `def:clifford-euclidean`, since
every remainder can be taken to be a zero-divisor. So C2 without `hz` amounts, for such orders,
to the GE₂-type statement that all right unimodular rows of `𝒪` reduce. No order with a
non-reducible unimodular row satisfying the weakly hypothesis was found, and none is claimed;
proving that a unimodular row does **not** reduce needs an invariant of Cohn's type (the gcd
argument of `not_isRightQEPair_ex` gives nothing for unimodular rows, whose gcd is `1`).

## Divergences

* As in item 37: quotients and remainders lie in `𝒪`; "order" and "rational Clifford algebra"
  are only used where stated (`quasiEuclidean_of_weaklyCM_of_stuck` and
  `quasiEuclidean_of_weaklyCM_of_mon` hold for any `*`-stable subring over `ℚ`); the norm is a
  total function `Clf → ℕ`; zero-divisors are read in `𝒪`, on either side.
* `quasiEuclidean_of_weaklyCM_of_stuck` takes the conditions that a right unimodular row gives
  (`a, b ∈ R^mon`, `b a^* ∈ Vec`, `b𝒪 + a𝒪 = 𝒪`) rather than `SL_2(𝒪)` membership; item 37's
  `bottom_bezout` argument converts.
* `quasiEuclidean_of_weaklyCM_of_pos` assumes `W` finite-dimensional (as `EuclideanBridgeFull`).
* "Weakly Clifford-Euclidean" is the right-handed property (as in all existing copies).

## What stays open

C2 in the L2944 reading for an arbitrary weakly Clifford-Euclidean order with nonzero norm-`0`
elements in `R^mon` (an indefinite form or a split algebra): neither proved nor refuted. By (1)
it reduces to the stuck pairs.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.QuasiEuclideanUnimodular

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Orders.WeakEuclidean (rightSpan)
open CliffAuto.Orders.QuasiEuclidean

/-! ### The `cliffordMonoid` reading (L2944), general results -/

section General

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

/-- **The descent of `alg:gcd` without `hz` (L2944 reading).** For a weakly Clifford-Euclidean
`𝒪` (`R^mon = 𝒪 ∩ cliffordMonoid`), every pair `(a, b)` with `a, b ∈ R^mon`, `b a^* ∈ Vec` and
`b𝒪 + a𝒪 = 𝒪` is right quasi-Euclidean, provided every such pair whose second entry is nonzero
of norm `0` (a *stuck* pair) is. -/
theorem quasiEuclidean_of_weaklyCM_of_stuck {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM q O Nf)
    (hstuck : ∀ a b : Clf q, a ∈ O → a ∈ cliffordMonoid q → b ∈ O → b ∈ cliffordMonoid q →
      b * transpose q a ∈ Vec q → rightSpan O b a = (O : Set (Clf q)) → b ≠ 0 → Nf b = 0 →
      IsRightQEPair O a b) :
    ∀ a b : Clf q, a ∈ O → a ∈ cliffordMonoid q → b ∈ O → b ∈ cliffordMonoid q →
      b * transpose q a ∈ Vec q → rightSpan O b a = (O : Set (Clf q)) →
      IsRightQEPair O a b := by
  suffices key : ∀ n, ∀ a b : Clf q, Nf b = n → a ∈ O → a ∈ cliffordMonoid q → b ∈ O →
      b ∈ cliffordMonoid q → b * transpose q a ∈ Vec q →
      rightSpan O b a = (O : Set (Clf q)) → IsRightQEPair O a b from
    fun a b => key _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn haO ha hbO hb hba hspan
    by_cases hb0 : b = 0
    · subst hb0; exact .zero a
    by_cases hN0 : Nf b = 0
    · exact hstuck a b haO ha hbO hb hba hspan hb0 hN0
    have hpos : 0 < Nf b := Nat.pos_of_ne_zero hN0
    obtain ⟨t, ⟨htO, htV⟩, r, hrO, hr, e, hlt⟩ :=
      hE.2.2 b hbO hb a haO ha hpos ⟨mul_mem hbO (hE.1 a haO), hba⟩ hspan
    have hrb : r * transpose q b ∈ Vec q :=
      mul_star_mem_Vec_of_mem (still_vec_cm hb hba htV e)
    have hspan' : rightSpan O r b = (O : Set (Clf q)) := by
      obtain ⟨s, hs, s', hs', h1⟩ := (WeaklyEuclideanOrder.rightSpan_eq_iff hbO haO).1 hspan
      refine (WeaklyEuclideanOrder.rightSpan_eq_iff hrO hbO).2
        ⟨s', hs', s + t * s', add_mem hs (mul_mem htO hs'), ?_⟩
      rw [← h1, e]; noncomm_ring
    exact .step htO hrO e (ih (Nf r) (hn ▸ hlt) b r rfl hbO hb hrO hr hrb hspan')

/-- If the two readings of `R^mon` agree on `𝒪` (`hmon`), condition 1 of
`def:clifford-euclidean` gives `alg:gcd`'s hypothesis `hz`. -/
theorem hz_of_mon {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (h1 : ∀ x ∈ O, x ∈ cliffordMonoid q → (Nf x = 0 ↔ CoveringRadius.IsZeroDivisorIn q O x))
    (hmon : ∀ x ∈ O, x ∈ cliffordMonoid q → InMon q x) :
    ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0 := by
  intro x hxO hx h0
  by_contra hx0
  obtain ⟨y, -, hy0, hy⟩ := (h1 x hxO hx).1 h0
  rcases hmon x hxO hx with h | ⟨u, -, rfl⟩
  · exact hx0 h
  rcases hy with hy | hy
  · exact hy0 (by rw [← one_mul y, ← u.inv_mul, mul_assoc, hy, mul_zero])
  · exact hy0 (by rw [← mul_one y, ← u.mul_inv, ← mul_assoc, hy, zero_mul])

/-- **(C2), L2944 reading, when the two readings of `R^mon` agree on `𝒪`.**
`rem:left-vs-right-division` (L2978): "If `R` is weakly Clifford-Euclidean, then every right
unimodular pair `(a,b)` is right quasi-Euclidean." Here weakly Clifford-Euclidean is read with
`R^mon = 𝒪 ∩ cliffordMonoid` (L2944), and the only extra hypothesis is `hmon`
(`𝒪 ∩ cliffordMonoid ⊆ C^× ∪ {0}`), which does not involve the norm. -/
theorem quasiEuclidean_of_weaklyCM_of_mon {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM q O Nf)
    (hmon : ∀ x ∈ O, x ∈ cliffordMonoid q → InMon q x) {a b : Clf q}
    (hab : ∃ c d, IsSL2O q O !![c, d; a, b]) : IsRightQEPair O a b :=
  quasiEuclidean_of_weaklyCM_unimodular hE (hz_of_mon hE.2.1 hmon) hab

/-- **(C2), L2944 reading, positive definite forms: as printed, with no extra hypothesis.**
`rem:left-vs-right-division` (L2978) for `q` positive definite on a finite-dimensional rational
space (the paper's setting): if `𝒪` is weakly Clifford-Euclidean with
`R^mon = 𝒪 ∩ cliffordMonoid` (L2944, `defn:CliffordGroup`), every right unimodular pair
(`def:right-unimodular`) is right quasi-Euclidean. -/
theorem quasiEuclidean_of_weaklyCM_of_pos [FiniteDimensional ℚ W]
    (hpos : ∀ w, w ≠ 0 → 0 < q w) {O : Subring (Clf q)}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanCM q O) {a b : Clf q}
    (hab : ∃ c d, IsSL2O q O !![c, d; a, b]) : IsRightQEPair O a b := by
  obtain ⟨Nf, hE⟩ := hE
  exact quasiEuclidean_of_weaklyCM_of_mon hE
    (fun x _ hx => (EuclideanBridgeFull.inMon_iff_cliffordMonoid_of_pos hpos x).2 hx) hab

end General

/-! ### `x² - y²`: C2 holds although `hz` fails for every admissible norm -/

section Indefinite

open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder

/-- **C2 in the L2944 reading on `stdO ⊂ Clf(ℚ², x² - y²)`, without `hz`.** `stdO` is weakly
Clifford-Euclidean with `R^mon = 𝒪 ∩ cliffordMonoid` (for `N = |nrd|`); for **every** norm
`Nf` making it so, `alg:gcd`'s hypothesis fails (`1 + e₂ ≠ 0` lies in `R^mon` with `Nf = 0`);
and every right unimodular pair is right quasi-Euclidean. -/
theorem c2CM_indefinite :
    WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM qf stdO N ∧
      (∀ Nf : Clf qf → ℕ, WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM qf stdO Nf →
        ¬ ∀ x ∈ stdO, x ∈ cliffordMonoid qf → Nf x = 0 → x = 0) ∧
      ∀ a b : Clf qf, (∃ c d, IsSL2O qf stdO !![c, d; a, b]) → IsRightQEPair stdO a b := by
  refine ⟨WeaklyEuclideanOrder.weaklyCM_stdO, fun Nf hE hz => ?_,
    fun a b h => quasiEuclidean_unimodular_stdO h⟩
  have hn : nq (eE aEx) = 0 := by rw [aEx, eE.apply_symm_apply]; simp [nq]
  have hzd := (zd_iff aEx_mem).2 hn
  exact aEx_ne_zero (hz aEx aEx_mem (mem_cliffordMonoid _)
    ((hE.2.1 aEx aEx_mem (mem_cliffordMonoid _)).2 hzd))

end Indefinite

/-! ### `x² - 2y²`: weakly Clifford-Euclidean in the `C^× ∪ {0}` reading, and C2 -/

section Anisotropic

open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanAnisotropicOrder

/-- The ternary form `u₀² + u₁² - 2u₂²` (the reduced norm on paravectors). -/
def Qf2 (u0 u1 u2 : ℤ) : ℤ := u0 * u0 + u1 * u1 - 2 * (u2 * u2)

/-- Moving one rounded coordinate `u` (with `0 < 2|u| < |n|`) by `±n` changes `u²` by a nonzero
amount of absolute value `< n²`. -/
theorem shift (n u : ℤ) (hn : n ≠ 0) (hu : u ≠ 0) (hb : 2 * |u| < |n|) :
    ∃ s : ℤ, (u - n * s) * (u - n * s) - u * u ≠ 0 ∧
      |(u - n * s) * (u - n * s) - u * u| < n * n := by
  have hmul : 2 * (|n| * |u|) < n * n := by
    rw [← abs_mul_abs_self n]; nlinarith [abs_pos.2 hn]
  have hle : |n * u| = |n| * |u| := abs_mul n u
  rcases lt_or_gt_of_ne (mul_ne_zero hn hu) with hneg | hpos
  · refine ⟨-1, ?_⟩
    have e : (u - n * -1) * (u - n * -1) - u * u = 2 * (n * u) + n * n := by ring
    rw [e]
    have : -(n * u) ≤ |n| * |u| := by rw [← hle]; exact neg_le_abs _
    exact ⟨by nlinarith, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩
  · refine ⟨1, ?_⟩
    have e : (u - n * 1) * (u - n * 1) - u * u = n * n - 2 * (n * u) := by ring
    rw [e]
    have : n * u ≤ |n| * |u| := by rw [← hle]; exact le_abs_self _
    exact ⟨by nlinarith, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- The integer core of the division for `x² - 2y²`: `u = 0`, or `0 < |u₀² + u₁² - 2u₂²| < n²`,
or `n` even and `u₀² + u₁² - 2u₂² = 0`. -/
theorem core2 (n p0 p1 p2 : ℤ) (hn : n ≠ 0) : ∃ t0 t1 t2 : ℤ,
    (p0 - n * t0 = 0 ∧ p1 - n * t1 = 0 ∧ p2 - n * t2 = 0) ∨
    (Qf2 (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) ≠ 0 ∧
      |Qf2 (p0 - n * t0) (p1 - n * t1) (p2 - n * t2)| < n * n) ∨
    (2 ∣ n ∧ Qf2 (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) = 0) := by
  obtain ⟨t0, b0⟩ := EuclideanIndefiniteOrder.exists_round p0 n hn
  obtain ⟨t1, b1⟩ := EuclideanIndefiniteOrder.exists_round p1 n hn
  obtain ⟨t2, b2⟩ := EuclideanIndefiniteOrder.exists_round p2 n hn
  have hnn : 0 < n * n := mul_self_pos.2 hn
  have sq : ∀ u : ℤ, 2 * u ≤ |n| ∧ -|n| ≤ 2 * u → 4 * (u * u) ≤ n * n := by
    rintro u ⟨h1, h2⟩
    have := abs_mul_abs_self n
    nlinarith
  have s0 := sq _ b0
  have s1 := sq _ b1
  have s2 := sq _ b2
  by_cases hQ : Qf2 (p0 - n * t0) (p1 - n * t1) (p2 - n * t2) = 0
  swap
  · refine ⟨t0, t1, t2, Or.inr (Or.inl ⟨hQ, abs_lt.2 ⟨?_, ?_⟩⟩)⟩ <;> simp only [Qf2] <;>
      nlinarith [mul_self_nonneg (p0 - n * t0), mul_self_nonneg (p1 - n * t1),
        mul_self_nonneg (p2 - n * t2)]
  by_cases h2 : 2 ∣ n
  · exact ⟨t0, t1, t2, Or.inr (Or.inr ⟨h2, hQ⟩)⟩
  by_cases hu : p0 - n * t0 = 0 ∧ p1 - n * t1 = 0 ∧ p2 - n * t2 = 0
  · exact ⟨t0, t1, t2, Or.inl hu⟩
  have odd_bound : ∀ u : ℤ, 2 * u ≤ |n| ∧ -|n| ≤ 2 * u → 2 * |u| < |n| := by
    rintro u ⟨h1, h1'⟩
    rcases abs_choice n with hn' | hn' <;> rcases abs_choice u with hu' | hu' <;>
      rw [hn'] at h1 h1' ⊢ <;> rw [hu'] <;> omega
  by_cases h0 : p0 - n * t0 = 0
  · have h1 : p1 - n * t1 ≠ 0 := by
      intro h1
      apply hu
      refine ⟨h0, h1, ?_⟩
      have : (p2 - n * t2) * (p2 - n * t2) = 0 := by
        simp only [Qf2] at hQ; rw [h0, h1] at hQ; linarith
      exact mul_self_eq_zero.1 this
    obtain ⟨s, hs1, hs2⟩ := shift n _ hn h1 (odd_bound _ b1)
    refine ⟨t0, t1 + s, t2, Or.inr (Or.inl ?_)⟩
    have e : Qf2 (p0 - n * t0) (p1 - n * (t1 + s)) (p2 - n * t2) =
        (p1 - n * t1 - n * s) * (p1 - n * t1 - n * s) - (p1 - n * t1) * (p1 - n * t1) := by
      simp only [Qf2] at hQ ⊢; linear_combination hQ
    rw [e]; exact ⟨hs1, hs2⟩
  · obtain ⟨s, hs1, hs2⟩ := shift n _ hn h0 (odd_bound _ b0)
    refine ⟨t0 + s, t1, t2, Or.inr (Or.inl ?_)⟩
    have e : Qf2 (p0 - n * (t0 + s)) (p1 - n * t1) (p2 - n * t2) =
        (p0 - n * t0 - n * s) * (p0 - n * t0 - n * s) - (p0 - n * t0) * (p0 - n * t0) := by
      simp only [Qf2] at hQ ⊢; linear_combination hQ
    rw [e]; exact ⟨hs1, hs2⟩

/-- An even reduced norm `a² + b² - 2c² - 2d²` forces `a + b` even. -/
theorem sum_even2 {a b c d : ℤ} (h : 2 ∣ nqZ a b c d) : ∃ k, a + b = 2 * k := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨ka, hka⟩ := Int.even_mul_pred_self a
  obtain ⟨kb, hkb⟩ := Int.even_mul_pred_self b
  refine ⟨k - ka - kb + c * c + d * d, ?_⟩
  simp only [nqZ] at hk
  linear_combination hk - hka - hkb

/-- If `x, z ∈ stdO` both have even reduced norm, then `x 𝒪 + z 𝒪 ≠ 𝒪`. (The map
`a + b e₁ + c e₂ + d e₁e₂ ↦ a + b mod 2` is a ring map `stdO → 𝔽₂` that agrees with
`nrd mod 2`.) -/
theorem not_unimod_of_even2 {x z s s' : Clf qf} {a b c d e f g h : ℤ}
    (hX : eE x = ⟨a, b, c, d⟩) (h2x : 2 ∣ nqZ a b c d) (hZ : eE z = ⟨e, f, g, h⟩)
    (h2z : 2 ∣ nqZ e f g h) (hs : s ∈ stdO) (hs' : s' ∈ stdO) (h1 : x * s + z * s' = 1) :
    False := by
  obtain ⟨α, β, γ, δ, hS⟩ := hs
  obtain ⟨α', β', γ', δ', hS'⟩ := hs'
  have hq := congrArg eE h1
  rw [map_add, map_mul, map_mul, hX, hZ, hS, hS', mk_mul_mk, mk_mul_mk, map_one] at hq
  have hre := congrArg QuaternionAlgebra.re hq
  have hi := congrArg QuaternionAlgebra.imI hq
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_one] at hre hi
  have E : ((a + b) * (α + β) - 2 * (b * β) + 2 * (c * γ + d * δ - c * δ + d * γ) +
      ((e + f) * (α' + β') - 2 * (f * β') + 2 * (g * γ' + h * δ' - g * δ' + h * γ')) : ℤ) = 1 := by
    have : (((a + b) * (α + β) - 2 * (b * β) + 2 * (c * γ + d * δ - c * δ + d * γ) +
        ((e + f) * (α' + β') - 2 * (f * β') + 2 * (g * γ' + h * δ' - g * δ' + h * γ')) : ℤ) :
          ℚ) = 1 := by
      push_cast; linear_combination hre + hi
    exact_mod_cast this
  obtain ⟨k, hk'⟩ := sum_even2 h2x
  obtain ⟨l, hl'⟩ := sum_even2 h2z
  rw [hk', hl'] at E
  exact (by norm_num : ¬ (2 : ℤ) ∣ 1)
    ⟨k * (α + β) - b * β + (c * γ + d * δ - c * δ + d * γ) +
      (l * (α' + β') - f * β' + (g * γ' + h * δ' - g * δ' + h * γ')), by linear_combination -E⟩

theorem nq_cj2 (z : H) : nq (cj z) = nq z := by simp [nq, cj]

/-- **`stdO ⊂ Clf(ℚ², x² - 2y²)` is weakly Clifford-Euclidean in the `C^× ∪ {0}` reading**
(`def:clifford-euclidean`, L2959, with `R^mon = 𝒪 ∩ (C^× ∪ {0})` of L404), for the norm
`N(x) = |nrd(x)|`. (It is not Clifford-Euclidean in that reading for any norm:
`EuclideanAnisotropicOrder.not_weak_stdO`.) -/
theorem weakly_stdO2 : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWith stdO N := by
  refine ⟨stdO_starStable, fun x hx _ => ?_, ?_⟩
  · rw [zd_iff' hx]
    obtain ⟨a, b, c, d, h⟩ := hx
    rw [N_of h, h, nq_int, Int.natAbs_eq_zero]
    exact_mod_cast Iff.rfl
  rintro x hx - y hy - hNx - hxyV hspan
  obtain ⟨s, hs, s', hs', h1⟩ := (WeaklyEuclideanOrder.rightSpan_eq_iff hx hy).1 hspan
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
  obtain ⟨t0, t1, t2, hcase⟩ := core2 (nqZ a b c d)
    (a * a' + b * b' - 2 * (c * c') - 2 * (d * d'))
    (a * b' - b * a' + 2 * (c * d') - 2 * (d * c')) (a * c' - c * a' + b * d' - d * b') hn
  set T : Clf qf := eE.symm ⟨t0, t1, t2, 0⟩ with hT
  have hTO : T ∈ stdO := by simpa using symm_mem_stdO t0 t1 t2 0
  have hTV : T ∈ Vec qf := by rw [mem_Vec_iff_imK, hT, eE.apply_symm_apply]
  have hrO : y - x * T ∈ stdO := sub_mem hyO (mul_mem hxO hTO)
  have hR : eE (y - x * T) = ⟨((a' - (a * t0 - b * t1 + 2 * (c * t2)) : ℤ) : ℚ),
      ((b' - (a * t1 + b * t0 + 2 * (d * t2)) : ℤ) : ℚ),
      ((c' - (a * t2 + c * t0 + d * t1) : ℤ) : ℚ),
      ((d' - (d * t0 + b * t2 - c * t1) : ℤ) : ℚ)⟩ := by
    rw [map_sub, map_mul, hX, hY, hT, eE.apply_symm_apply, mk_mul_mk]
    ext <;> simp
  have hQ : nqZ a b c d * nqZ (a' - (a * t0 - b * t1 + 2 * (c * t2)))
      (b' - (a * t1 + b * t0 + 2 * (d * t2))) (c' - (a * t2 + c * t0 + d * t1))
      (d' - (d * t0 + b * t2 - c * t1)) =
      Qf2 (a * a' + b * b' - 2 * (c * c') - 2 * (d * d') - nqZ a b c d * t0)
        (a * b' - b * a' + 2 * (c * d') - 2 * (d * c') - nqZ a b c d * t1)
        (a * c' - c * a' + b * d' - d * b' - nqZ a b c d * t2) := by
    simp only [nqZ, Qf2]
    linear_combination (-2 * (a * d' - d * a' - b * c' + c * b')) * hk
  have hnq : nq (eE x) ≠ 0 := by rw [hX, nq_int]; exact_mod_cast hn
  rcases hcase with ⟨e0, e1, e2⟩ | ⟨hQ0, hQlt⟩ | ⟨h2, hQ0⟩
  · -- `x⁻¹ y ∈ Vec(𝒪)`: remainder `0`
    have e0' : ((a * a' + b * b' - 2 * (c * c') - 2 * (d * d') - nqZ a b c d * t0 : ℤ) : ℚ) = 0 := by
      exact_mod_cast e0
    have e1' : ((a * b' - b * a' + 2 * (c * d') - 2 * (d * c') - nqZ a b c d * t1 : ℤ) : ℚ) = 0 := by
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
      have h0 := eq_zero_of_mul_left (by rw [nq_cj2]; exact hnq) hc
      exact (map_eq_zero_iff eE eE.injective).1 h0
    refine ⟨T, hTO, hTV, y - x * T, hrO, ?_, (add_sub_cancel _ _).symm, ?_⟩
    · rw [hr0]; exact WeakEuclidean.inMon_zero
    · rw [hr0, N_of (show eE 0 = ⟨((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ by
        rw [map_zero]; ext <;> simp), N_of hX]
      have : nqZ 0 0 0 0 = 0 := by simp [nqZ]
      rw [this]; exact hNx
  · -- remainder of nonzero reduced norm, smaller in absolute value
    rw [← hQ] at hQ0 hQlt
    have hm : nqZ (a' - (a * t0 - b * t1 + 2 * (c * t2))) (b' - (a * t1 + b * t0 + 2 * (d * t2)))
        (c' - (a * t2 + c * t0 + d * t1)) (d' - (d * t0 + b * t2 - c * t1)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ0; exact hQ0 rfl
    refine ⟨T, hTO, hTV, y - x * T, hrO, inMon_of_nq ?_, (add_sub_cancel _ _).symm, ?_⟩
    · rw [hR, nq_int]; exact_mod_cast hm
    · rw [N_of hR, N_of hX, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
      have h3 : |nqZ a b c d| * |nqZ (a' - (a * t0 - b * t1 + 2 * (c * t2)))
          (b' - (a * t1 + b * t0 + 2 * (d * t2))) (c' - (a * t2 + c * t0 + d * t1))
          (d' - (d * t0 + b * t2 - c * t1))| < |nqZ a b c d| * |nqZ a b c d| := by
        rw [← abs_mul, abs_mul_abs_self]; exact hQlt
      exact lt_of_mul_lt_mul_left h3 (abs_nonneg _)
  · -- the parity obstruction: impossible for a unimodular pair
    exfalso
    rw [← hQ] at hQ0
    have hm := (mul_eq_zero.1 hQ0).resolve_left hn
    refine not_unimod_of_even2 hX h2 hR (by rw [hm]; exact dvd_zero 2)
      (add_mem hs (mul_mem hTO hs')) hs' ?_
    rw [← h1]; noncomm_ring

/-- Every right unimodular pair of `stdO ⊂ Clf(ℚ², x² - 2y²)` is right quasi-Euclidean. -/
theorem quasiEuclidean_unimodular_stdO2 {a b : Clf qf}
    (h : ∃ c d, IsSL2O qf stdO !![c, d; a, b]) : IsRightQEPair stdO a b :=
  quasiEuclidean_of_weakly ⟨N, weakly_stdO2⟩ h

/-- **C2 in the L2944 reading on `stdO ⊂ Clf(ℚ², x² - 2y²)`, without `hz`.** `stdO` is weakly
Clifford-Euclidean with `R^mon = 𝒪 ∩ cliffordMonoid` (for `N = |nrd|`, `covering_stdO`); for
**every** norm `Nf` making it so, `alg:gcd`'s hypothesis fails (`1 + e₁ + e₂ ≠ 0` lies in
`R^mon` with `Nf = 0`); and every right unimodular pair is right quasi-Euclidean. -/
theorem c2CM_anisotropic :
    WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM qf stdO N ∧
      (∀ Nf : Clf qf → ℕ, WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM qf stdO Nf →
        ¬ ∀ x ∈ stdO, x ∈ cliffordMonoid qf → Nf x = 0 → x = 0) ∧
      ∀ a b : Clf qf, (∃ c d, IsSL2O qf stdO !![c, d; a, b]) → IsRightQEPair stdO a b := by
  refine ⟨WeaklyEuclideanOrder.weaklyCM_of_euclidean qf covering_stdO, fun Nf hE hz => ?_,
    fun a b h => quasiEuclidean_unimodular_stdO2 h⟩
  have hmem : eE.symm ⟨1, 1, 1, 0⟩ ∈ stdO := by simpa using symm_mem_stdO 1 1 1 0
  have hn : nq (eE (eE.symm ⟨1, 1, 1, 0⟩)) = 0 := by
    rw [eE.apply_symm_apply]; simp [nq]; norm_num
  have hzd := (zd_iff hmem).2 hn
  exact split_witness.1 (hz _ hmem (mem_cliffordMonoid _)
    ((hE.2.1 _ hmem (mem_cliffordMonoid _)).2 hzd))

end Anisotropic

end CliffAuto.Orders.QuasiEuclideanUnimodular
