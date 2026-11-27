import CliffAuto.Orders.WeaklyEuclideanOrder

/-!
# Right quasi-Euclidean pairs from Clifford-Euclidean orders (`rem:left-vs-right-division`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`rem:left-vs-right-division` (L2963-2985), item 2 (L2973-2984). NIGHT-QUEUE item 37.

* Definition (L2975-2976): "A pair `(a,b) ∈ R²` is *right quasi-Euclidean* if and only if there
  exists a sequence of elements `(q_1,r_1), (q_2,r_2), …, (q_{n+1},r_{n+1})` such that
  `r_{i-1} = r_i q_{i+1} + r_{i+1}` for `0 ≤ i ≤ n` with `r_{-1} = a`, `r_0 = b`, and
  `r_{n+1} = 0`. If all pairs `(a,b)` are right quasi-Euclidean, then we say `R` is *right
  quasi-Euclidean*."
* (C1) L2977: "If `R` is a right Clifford-Euclidean order in a rational Clifford algebra `K`,
  then every `(a,b) ∈ (R^mon)²` with `b⁻¹a ∈ Vec(K)` is right quasi-Euclidean."
* (C2) L2978: "If `R` is weakly Clifford-Euclidean, then every right unimodular pair `(a,b)` is
  right quasi-Euclidean."
* L2979: "Algorithm `alg:gcd` proves these statements." `alg:gcd` (L2999-3014) assumes "that
  `0` is the only zero-divisor in `R^mon` (for example, `q` positive definite), so that
  `N(r) = 0` forces `r = 0`."

## Definitions (1)

`IsRightQEPair O a b` is inductive: `(a, 0)` is right quasi-Euclidean, and `(a, b)` is if
`a = b t + r` with `t, r ∈ O` and `(b, r)` is. `IsRightQEPairSeq` is the tex's finite sequence,
shifted by one index (`s j = r_{j-1}`, `p j = q_j`), and `isRightQEPair_iff_seq` proves the two
agree for `a, b ∈ O`. (With `n ≥ 0` as in the tex, `(a, 0)` is right quasi-Euclidean through
`n = 1`, `r_1 = a`, `q_2 = 0`.) `IsRightQERing O`: all pairs of `O` are.
`exists_gcd`: a right quasi-Euclidean pair has a right gcd `g` with `a O + b O = g O`.

## Results (2): which reading of `R^mon` makes C1 and C2 true

The division in `def:clifford-euclidean` (L2947-2960) of `a` by `b` (`x = b`, `y = a`) needs
`b a^* ∈ Vec(R)`, keeps `b r^* ∈ Vec` (`rem:still-vec`), and the descent `N(r) < N(b)` on `ℕ`
stops. It stops **at `0`** exactly when no nonzero remainder in `R^mon` has norm `0`.

* L404 reading, `R^mon = 𝒪 ∩ (C^× ∪ {0})` (`InMon`; `WeakEuclidean.IsRightCliffordEuclideanWith`,
  `WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWith`). Nonzero elements of `R^mon` are
  units, so not zero-divisors, so `N > 0` by condition 1. C1 and C2 hold **as printed**, over any
  field, for any `*`-stable subring, with no anisotropy hypothesis:
  `quasiEuclidean_of_euclidean` (C1) and `quasiEuclidean_of_weakly` (C2).
* L2944 reading, `R^mon = 𝒪 ∩ cliffordMonoid` (`defn:CliffordGroup`;
  `CoveringRadius.IsRightCliffordEuclideanWith`, `IsWeaklyRightCliffordEuclideanWithCM`).
  Remainders may be nonzero zero-divisors with `N = 0`, where the algorithm stops. Under the
  hypothesis of `alg:gcd` (`hz`: `N x = 0 ⇒ x = 0` on `R^mon`), C1 and C2 hold:
  `quasiEuclidean_of_euclideanCM` (C1) and `quasiEuclidean_of_weaklyCM` (C2).

## Test on `stdO ⊂ Clf(ℚ², x² - y²) ≅ M₂(ℚ)` (3)

* `euclideanCM_stdO_not_quasiEuclidean`: **C1 is false in the L2944 reading without `hz`.**
  `stdO` is right Clifford-Euclidean in that reading (`covering_stdO`, `N = |nrd|`), and the
  pair `(a, b) = (1 + e₂, 2)` has `a, b ∈ R^mon`, `b` a unit, `b⁻¹a = (1 + e₂)/2 ∈ Vec(K)`, yet it
  is not right quasi-Euclidean, even with arbitrary quotients and remainders in `stdO`
  (`not_isRightQEPair_ex`). Proof: a right quasi-Euclidean pair has a gcd `g` with
  `g ∈ a𝒪 + b𝒪`, `a, b ∈ g𝒪` (`exists_gcd`). Elements of `(1+e₂)𝒪 + 2𝒪` have reduced norm
  divisible by `4` (in `M₂(ℤ)` terms the ideal is `2 M₂(ℤ)`), so `2 = g v` forces
  `nrd(v) = ±1`, then `g = ±2 v̄`, and `1 + e₂ = g u ∈ 2𝒪`, which is false. Here `a = 1 + e₂` is a
  nonzero zero-divisor with `N(a) = 0`, so `a ∉ C^× ∪ {0}`: it is not a counterexample in the
  L404 reading, and `stdO` violates `hz`.
* `quasiEuclidean_unimodular_stdO`: C2 holds for `stdO`: every right unimodular pair is right
  quasi-Euclidean, via `weakly_stdO` (L404 reading) and `quasiEuclidean_of_weakly`. Right
  unimodularity (`def:right-unimodular`, L2883-2885) uses `SL₂(𝒪)`, whose entries lie in
  `C^× ∪ {0}` (eqn:clifford-algebraic), so this conclusion does not depend on the reading of
  `R^mon` in the Euclidean definition; `stdO` is weakly Clifford-Euclidean in both readings.

## Divergences

* "Rational Clifford algebra" and "order" are not needed: any field `K`, any quadratic space
  (`InMon` reading; over `ℚ` for the `cliffordMonoid` reading, as in `CoveringRadius`), any
  `*`-stable subring `𝒪`.
* C1: "`b⁻¹ a ∈ Vec(K)`" is `Ring.inverse b * a ∈ Vec q`; for `b = 0` it is vacuous
  (`Ring.inverse 0 = 0`), which is harmless since `(a, 0)` is right quasi-Euclidean. In the
  `InMon` reading it is equivalent to `b a^* ∈ Vec` (`inverse_mul_mem_Vec_iff`, the Useful
  Lemma). In the `cliffordMonoid` reading the general theorem takes `b a^* ∈ Vec`;
  `quasiEuclidean_of_euclideanCM'` takes `b⁻¹a ∈ Vec` with `b = 0 ∨ IsUnit b`.
* C2, `cliffordMonoid` reading: `quasiEuclidean_of_weaklyCM` takes the conditions that right
  unimodularity gives (`a, b ∈ R^mon`, `b a^* ∈ Vec`, `b𝒪 + a𝒪 = 𝒪`);
  `quasiEuclidean_of_weaklyCM_unimodular` takes right unimodularity itself
  (`InMon ⊆ cliffordMonoid`, `inMon_mem_cliffordMonoid'`).
* The tex's quotients `q_i` and remainders `r_i` lie in `R`; here they lie in `𝒪` (the pair
  itself lies in `𝒪`).
* "Clifford-Euclidean" is the right property of `def:clifford-euclidean`, as in the existing copies
  (norm a total function `Clf → ℕ`; zero-divisor in `𝒪` on either side).

## What stays open

C2 in the `cliffordMonoid` reading **without** `hz` (a weakly Clifford-Euclidean order whose
unimodular descent reaches a nonzero norm-`0` remainder) is neither proved nor refuted here;
`stdO` satisfies C2, so it is not a counterexample.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.QuasiEuclidean

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Orders.WeakEuclidean (rightSpan IsZeroDivisorIn)

/-! ### Right quasi-Euclidean pairs (generic ring) -/

section Generic

variable {A : Type*} [Ring A]

/-- `rem:left-vs-right-division` (L2975): `(a, b)` is right quasi-Euclidean in the subring `O`:
either `b = 0`, or `a = b t + r` with `t, r ∈ O` and `(b, r)` right quasi-Euclidean. -/
inductive IsRightQEPair (O : Subring A) : A → A → Prop
  | zero (a : A) : IsRightQEPair O a 0
  | step {a b t r : A} (ht : t ∈ O) (hr : r ∈ O) (h : a = b * t + r)
      (ih : IsRightQEPair O b r) : IsRightQEPair O a b

/-- The tex's definition (L2975), with indices shifted by one: `s j = r_{j-1}`, `p j = q_j`.
`s 0 = a`, `s 1 = b`, `s (n+2) = r_{n+1} = 0`, and `r_{i-1} = r_i q_{i+1} + r_{i+1}` for
`0 ≤ i ≤ n` is `s i = s (i+1) p (i+1) + s (i+2)`. All terms lie in `O`. -/
def IsRightQEPairSeq (O : Subring A) (a b : A) : Prop :=
  ∃ n : ℕ, ∃ s p : ℕ → A, (∀ j, s j ∈ O) ∧ (∀ j, p j ∈ O) ∧ s 0 = a ∧ s 1 = b ∧
    s (n + 2) = 0 ∧ ∀ i ≤ n, s i = s (i + 1) * p (i + 1) + s (i + 2)

/-- `R` is right quasi-Euclidean (L2976): all pairs are. -/
def IsRightQERing (O : Subring A) : Prop := ∀ a ∈ O, ∀ b ∈ O, IsRightQEPair O a b

theorem seq_of_pair {O : Subring A} {a b : A} (h : IsRightQEPair O a b) :
    a ∈ O → b ∈ O → IsRightQEPairSeq O a b := by
  induction h with
  | zero a =>
    intro ha _
    refine ⟨1, fun j => if j = 0 ∨ j = 2 then a else 0, fun _ => 0, fun j => ?_,
      fun _ => zero_mem _, by simp, by simp, by simp, ?_⟩
    · dsimp only; split_ifs
      · exact ha
      · exact zero_mem _
    · intro i hi
      interval_cases i <;> simp
  | @step a b t r ht hr e _ ih =>
    intro ha hb
    obtain ⟨n, s, p, hs, hp, h0, h1, hn, hrec⟩ := ih hb hr
    refine ⟨n + 1, fun j => match j with | 0 => a | j + 1 => s j,
      fun j => match j with | 0 => 0 | 1 => t | j + 2 => p (j + 1), fun j => ?_, fun j => ?_,
      rfl, h0, hn, fun i hi => ?_⟩
    · rcases j with _ | j
      · exact ha
      · exact hs j
    · rcases j with _ | _ | j
      · exact zero_mem _
      · exact ht
      · exact hp _
    · rcases i with _ | k
      · show a = s 0 * t + s 1
        rw [h0, h1]; exact e
      · show s k = s (k + 1) * p (k + 1) + s (k + 2)
        exact hrec k (by omega)

theorem pair_of_seq {O : Subring A} {a b : A} (h : IsRightQEPairSeq O a b) :
    IsRightQEPair O a b := by
  obtain ⟨n, s, p, hs, hp, h0, h1, hn, hrec⟩ := h
  have key : ∀ m, m ≤ n + 1 → IsRightQEPair O (s (n + 1 - m)) (s (n + 2 - m)) := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, Nat.sub_zero, hn]; exact .zero _
    | succ m ih =>
      intro hm
      have h' := ih (by omega)
      rw [show n + 1 - m = (n - m) + 1 by omega, show n + 2 - m = (n - m) + 2 by omega] at h'
      rw [show n + 1 - (m + 1) = n - m by omega, show n + 2 - (m + 1) = (n - m) + 1 by omega]
      exact .step (hp _) (hs _) (hrec (n - m) (by omega)) h'
  have := key (n + 1) le_rfl
  rw [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega, h0, h1] at this
  exact this

/-- The inductive definition agrees with the tex's sequence definition (L2975). -/
theorem isRightQEPair_iff_seq {O : Subring A} {a b : A} (ha : a ∈ O) (hb : b ∈ O) :
    IsRightQEPair O a b ↔ IsRightQEPairSeq O a b :=
  ⟨fun h => seq_of_pair h ha hb, pair_of_seq⟩

/-- A right quasi-Euclidean pair has a right gcd: `g ∈ a O + b O` and `a, b ∈ g O`, so
`a O + b O = g O`. -/
theorem exists_gcd {O : Subring A} {a b : A} (h : IsRightQEPair O a b) :
    a ∈ O → b ∈ O → ∃ g ∈ O, (∃ x ∈ O, ∃ y ∈ O, g = a * x + b * y) ∧
      (∃ u ∈ O, a = g * u) ∧ (∃ v ∈ O, b = g * v) := by
  induction h with
  | zero a =>
    intro ha _
    exact ⟨a, ha, ⟨1, one_mem _, 0, zero_mem _, by simp⟩, ⟨1, one_mem _, by simp⟩,
      ⟨0, zero_mem _, by simp⟩⟩
  | @step a b t r ht hr e _ ih =>
    intro _ hb
    obtain ⟨g, hg, ⟨x, hx, y, hy, hgxy⟩, ⟨u, hu, hbu⟩, ⟨v, hv, hrv⟩⟩ := ih hb hr
    refine ⟨g, hg, ⟨y, hy, x - t * y, sub_mem hx (mul_mem ht hy), ?_⟩,
      ⟨u * t + v, add_mem (mul_mem hu ht) hv, ?_⟩, ⟨u, hu, hbu⟩⟩
    · rw [hgxy, e]; noncomm_ring
    · rw [e, hbu, hrv]; noncomm_ring

end Generic

/-! ### The `C^× ∪ {0}` reading (L404) -/

section InMonReading

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-- The Useful Lemma for `b ∈ C^× ∪ {0}`: `b⁻¹ a ∈ Vec` iff `b a^* ∈ Vec`. -/
theorem inverse_mul_mem_Vec_iff {a b : Clf q} (hb : InMon q b) :
    Ring.inverse b * a ∈ Vec q ↔ b * transpose q a ∈ Vec q := by
  rcases hb with rfl | ⟨u, hu, rfl⟩
  · simp
  rw [Ring.inverse_unit]
  constructor
  · intro hv
    have e : a = u * (((u⁻¹ : (Clf q)ˣ) : Clf q) * a) := by
      rw [← mul_assoc, u.mul_inv, one_mul]
    rw [e, transpose_mul, ← mul_assoc]
    exact InMon.conj_mem_Vec q (Or.inr ⟨u, hu, rfl⟩) (transpose_mem_Vec q hv)
  · exact inv_mul_mem_Vec hu

/-- `C^× ∪ {0} ⊆ cliffordMonoid`. -/
theorem inMon_mem_cliffordMonoid' {x : Clf q} (hx : InMon q x) : x ∈ cliffordMonoid q := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  · exact para_mem_cliffordMonoid q (Submodule.zero_mem _)
  induction hu using Subgroup.closure_induction'' with
  | mem x hx => exact para_mem_cliffordMonoid q hx
  | inv_mem x hx => exact para_mem_cliffordMonoid q (inv_mem_Vec q hx)
  | one => exact one_mem _
  | mul x y _ _ hx hy => simpa using mul_mem hx hy

/-- Condition 1 of `def:clifford-euclidean` gives `N(x) > 0` for nonzero `x ∈ 𝒪 ∩ InMon`. -/
theorem norm_pos_of {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (h1 : ∀ x ∈ O, InMon q x → (Nf x = 0 ↔ IsZeroDivisorIn O x))
    {x : Clf q} (hxO : x ∈ O) (hx : InMon q x) (hx0 : x ≠ 0) : 0 < Nf x := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨y, -, hy0, hy⟩ := (h1 x hxO hx).1 h0
  rcases hx with rfl | ⟨u, -, rfl⟩
  · exact hx0 rfl
  rcases hy with hy | hy
  · exact hy0 (by rw [← one_mul y, ← u.inv_mul, mul_assoc, hy, mul_zero])
  · exact hy0 (by rw [← mul_one y, ← u.mul_inv, ← mul_assoc, hy, zero_mul])

/-- The descent of `alg:gcd` for a right Clifford-Euclidean `𝒪` (`InMon` reading), by strong
induction on `N(b)`. -/
theorem quasiEuclidean_of_euclideanWith {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeakEuclidean.IsRightCliffordEuclideanWith O Nf) :
    ∀ a b : Clf q, a ∈ O → InMon q a → b ∈ O → InMon q b → b * transpose q a ∈ Vec q →
      IsRightQEPair O a b := by
  suffices key : ∀ n, ∀ a b : Clf q, Nf b = n → a ∈ O → InMon q a → b ∈ O → InMon q b →
      b * transpose q a ∈ Vec q → IsRightQEPair O a b from fun a b => key _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn haO ha hbO hb hba
    by_cases hb0 : b = 0
    · subst hb0; exact .zero a
    have hpos := norm_pos_of hE.2.1 hbO hb hb0
    obtain ⟨t, htO, htV, r, hrO, hr, e, hlt⟩ :=
      hE.2.2 b hbO hb a haO ha hpos (mul_mem hbO (WeakEuclidean.star_mem hE.1 haO)) hba
    have hrb : r * transpose q b ∈ Vec q :=
      mul_star_mem_Vec_of_mem (WeakEuclidean.still_vec hb hba htV e)
    exact .step htO hrO e (ih (Nf r) (hn ▸ hlt) b r rfl hbO hb hrO hr hrb)

/-- **(C1), L404 reading.** `rem:left-vs-right-division` (L2977): "If `R` is a right
Clifford-Euclidean order in a rational Clifford algebra `K`, then every `(a,b) ∈ (R^mon)²` with
`b⁻¹a ∈ Vec(K)` is right quasi-Euclidean." Here `R^mon = 𝒪 ∩ (C^× ∪ {0})` (L404),
`b⁻¹ = Ring.inverse b`; any field, any `*`-stable subring. See the file header. -/
theorem quasiEuclidean_of_euclidean {O : Subring (Clf q)}
    (hE : WeakEuclidean.IsRightCliffordEuclidean O) {a b : Clf q} (haO : a ∈ O)
    (ha : InMon q a) (hbO : b ∈ O) (hb : InMon q b) (hv : Ring.inverse b * a ∈ Vec q) :
    IsRightQEPair O a b := by
  obtain ⟨Nf, hE⟩ := hE
  exact quasiEuclidean_of_euclideanWith hE a b haO ha hbO hb ((inverse_mul_mem_Vec_iff hb).1 hv)

/-- The descent of `alg:gcd` for a weakly Clifford-Euclidean `𝒪` (`InMon` reading): the
conditions `b a^* ∈ Vec` and `b 𝒪 + a 𝒪 = 𝒪` pass from `(a, b)` to `(b, r)`. -/
theorem quasiEuclidean_of_weaklyWith {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWith O Nf) :
    ∀ a b : Clf q, a ∈ O → InMon q a → b ∈ O → InMon q b → b * transpose q a ∈ Vec q →
      rightSpan O b a = (O : Set (Clf q)) → IsRightQEPair O a b := by
  suffices key : ∀ n, ∀ a b : Clf q, Nf b = n → a ∈ O → InMon q a → b ∈ O → InMon q b →
      b * transpose q a ∈ Vec q → rightSpan O b a = (O : Set (Clf q)) → IsRightQEPair O a b from
    fun a b => key _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn haO ha hbO hb hba hspan
    by_cases hb0 : b = 0
    · subst hb0; exact .zero a
    have hpos := norm_pos_of hE.2.1 hbO hb hb0
    obtain ⟨t, htO, htV, r, hrO, hr, e, hlt⟩ :=
      hE.2.2 b hbO hb a haO ha hpos (mul_mem hbO (WeakEuclidean.star_mem hE.1 haO)) hba hspan
    have hrb : r * transpose q b ∈ Vec q :=
      mul_star_mem_Vec_of_mem (WeakEuclidean.still_vec hb hba htV e)
    have hspan' : rightSpan O r b = (O : Set (Clf q)) := by
      obtain ⟨s, hs, s', hs', h1⟩ := (WeaklyEuclideanOrder.rightSpan_eq_iff hbO haO).1 hspan
      refine (WeaklyEuclideanOrder.rightSpan_eq_iff hrO hbO).2
        ⟨s', hs', s + t * s', add_mem hs (mul_mem htO hs'), ?_⟩
      rw [← h1, e]; noncomm_ring
    exact .step htO hrO e (ih (Nf r) (hn ▸ hlt) b r rfl hbO hb hrO hr hrb hspan')

/-- **(C2), L404 reading.** `rem:left-vs-right-division` (L2978): "If `R` is weakly
Clifford-Euclidean, then every right unimodular pair `(a,b)` is right quasi-Euclidean." Right
unimodular (`def:right-unimodular`, L2883-2885): `(* *; a b) ∈ SL_2(𝒪)`. Weakly
Clifford-Euclidean with `R^mon = 𝒪 ∩ (C^× ∪ {0})` (L404, L2959). See the file header. -/
theorem quasiEuclidean_of_weakly {O : Subring (Clf q)}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclidean O) {a b : Clf q}
    (hab : ∃ c d, IsSL2O q O !![c, d; a, b]) : IsRightQEPair O a b := by
  obtain ⟨Nf, hE⟩ := hE
  obtain ⟨c, d, h⟩ := hab
  have hbz := WeakEuclidean.bottom_bezout h
  obtain ⟨⟨-, -, ma, mb⟩, -, -, hab', oc, od, oa, ob⟩ := isSL2O_iff.1 h
  refine quasiEuclidean_of_weaklyWith hE a b oa ma ob mb (mul_star_mem_Vec_of_mem hab') ?_
  refine (WeaklyEuclideanOrder.rightSpan_eq_iff ob oa).2 ⟨transpose q c,
    WeakEuclidean.star_mem hE.1 oc, -transpose q d, neg_mem (WeakEuclidean.star_mem hE.1 od), ?_⟩
  rw [← hbz]; abel

end InMonReading

/-! ### The `cliffordMonoid` reading (L2944), under the hypothesis of `alg:gcd` -/

section CMReading

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

theorem cm_conj {x v : Clf q} (hx : x ∈ cliffordMonoid q) (hv : v ∈ Vec q) :
    x * v * transpose q x ∈ Vec q :=
  (show IsScalar q (nrd q x) ∧ ∀ v ∈ Vec q, x * v * transpose q x ∈ Vec q from hx).2 v hv

/-- `rem:still-vec` for `x ∈ cliffordMonoid`. -/
theorem still_vec_cm {x y t r : Clf q} (hx : x ∈ cliffordMonoid q)
    (hxy : x * transpose q y ∈ Vec q) (ht : t ∈ Vec q) (hy : y = x * t + r) :
    x * transpose q r ∈ Vec q := by
  have hr : r = y - x * t := eq_sub_of_add_eq' hy.symm
  have htt : transpose q t = t := transpose_eq_self_of_mem_Vec q ht
  rw [hr, map_sub, transpose_mul, htt, mul_sub, ← mul_assoc]
  exact sub_mem hxy (cm_conj hx ht)

/-- For a unit `b ∈ cliffordMonoid`, `b⁻¹ a ∈ Vec` gives `b a^* ∈ Vec`. -/
theorem mul_transpose_mem_Vec_of_inverse_cm {a b : Clf q} (hb : b ∈ cliffordMonoid q)
    (hu : b = 0 ∨ IsUnit b) (hv : Ring.inverse b * a ∈ Vec q) : b * transpose q a ∈ Vec q := by
  rcases hu with rfl | ⟨u, rfl⟩
  · simp
  rw [Ring.inverse_unit] at hv
  have e : a = u * (((u⁻¹ : (Clf q)ˣ) : Clf q) * a) := by
    rw [← mul_assoc, u.mul_inv, one_mul]
  rw [e, transpose_mul, ← mul_assoc]
  exact cm_conj hb (transpose_mem_Vec q hv)

/-- **(C1), L2944 reading, with the hypothesis of `alg:gcd`** (`hz`: `0` is the only element
of `R^mon = 𝒪 ∩ cliffordMonoid` of norm `0`), with `b a^* ∈ Vec` (equivalent to `b⁻¹a ∈ Vec`
for `b` in the Clifford group). Without `hz` this fails:
`euclideanCM_stdO_not_quasiEuclidean`. -/
theorem quasiEuclidean_of_euclideanCM {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0) :
    ∀ a b : Clf q, a ∈ O → a ∈ cliffordMonoid q → b ∈ O → b ∈ cliffordMonoid q →
      b * transpose q a ∈ Vec q → IsRightQEPair O a b := by
  suffices key : ∀ n, ∀ a b : Clf q, Nf b = n → a ∈ O → a ∈ cliffordMonoid q → b ∈ O →
      b ∈ cliffordMonoid q → b * transpose q a ∈ Vec q → IsRightQEPair O a b from
    fun a b => key _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn haO ha hbO hb hba
    by_cases hb0 : b = 0
    · subst hb0; exact .zero a
    have hpos : 0 < Nf b := Nat.pos_of_ne_zero fun h => hb0 (hz b hbO hb h)
    obtain ⟨t, ⟨htO, htV⟩, r, hrO, hr, e, hlt⟩ :=
      hE.2.2 b hbO hb a haO ha hpos ⟨mul_mem hbO (hE.1 a haO), hba⟩
    have hrb : r * transpose q b ∈ Vec q :=
      mul_star_mem_Vec_of_mem (still_vec_cm hb hba htV e)
    exact .step htO hrO e (ih (Nf r) (hn ▸ hlt) b r rfl hbO hb hrO hr hrb)

/-- (C1), L2944 reading with `hz`, in the printed form `b⁻¹ a ∈ Vec(K)` (for `b` zero or a
unit). -/
theorem quasiEuclidean_of_euclideanCM' {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0) {a b : Clf q} (haO : a ∈ O)
    (ha : a ∈ cliffordMonoid q) (hbO : b ∈ O) (hb : b ∈ cliffordMonoid q)
    (hu : b = 0 ∨ IsUnit b) (hv : Ring.inverse b * a ∈ Vec q) : IsRightQEPair O a b :=
  quasiEuclidean_of_euclideanCM hE hz a b haO ha hbO hb
    (mul_transpose_mem_Vec_of_inverse_cm hb hu hv)

/-- **(C2), L2944 reading, with the hypothesis of `alg:gcd`** (`hz`), for pairs with
`a, b ∈ R^mon`, `b a^* ∈ Vec` and `b 𝒪 + a 𝒪 = 𝒪`. -/
theorem quasiEuclidean_of_weaklyCM {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0) :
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
    have hpos : 0 < Nf b := Nat.pos_of_ne_zero fun h => hb0 (hz b hbO hb h)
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

/-- (C2), L2944 reading with `hz`, for right unimodular pairs (`def:right-unimodular`). -/
theorem quasiEuclidean_of_weaklyCM_unimodular {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeaklyEuclideanOrder.IsWeaklyRightCliffordEuclideanWithCM q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0) {a b : Clf q}
    (hab : ∃ c d, IsSL2O q O !![c, d; a, b]) : IsRightQEPair O a b := by
  obtain ⟨c, d, h⟩ := hab
  have hbz := WeakEuclidean.bottom_bezout h
  obtain ⟨⟨-, -, ma, mb⟩, -, -, hab', oc, od, oa, ob⟩ := isSL2O_iff.1 h
  refine quasiEuclidean_of_weaklyCM hE hz a b oa (inMon_mem_cliffordMonoid' ma) ob
    (inMon_mem_cliffordMonoid' mb) (mul_star_mem_Vec_of_mem hab') ?_
  refine (WeaklyEuclideanOrder.rightSpan_eq_iff ob oa).2 ⟨transpose q c, hE.1 c oc,
    -transpose q d, neg_mem (hE.1 d od), ?_⟩
  rw [← hbz]; abel

end CMReading

/-! ### The test case `stdO ⊂ Clf(ℚ², x² - y²)` -/

section StdO

open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder

/-- `a = 1 + e₂` (`e₂² = 1`): a nonzero zero-divisor, `nrd(a) = 0`. -/
noncomputable def aEx : Clf qf := eE.symm ⟨1, 0, 1, 0⟩

/-- `b = 2`. -/
noncomputable def bEx : Clf qf := eE.symm ⟨2, 0, 0, 0⟩

theorem aEx_mem : aEx ∈ stdO := by simpa [aEx] using symm_mem_stdO 1 0 1 0

theorem bEx_mem : bEx ∈ stdO := by simpa [bEx] using symm_mem_stdO 2 0 0 0

/-- `b = 2` as a unit, `b⁻¹ = 1/2`. -/
noncomputable def bUnit : (Clf qf)ˣ where
  val := bEx
  inv := eE.symm ⟨1 / 2, 0, 0, 0⟩
  val_inv := by
    apply eE.injective
    rw [map_mul, bEx, eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk, map_one]
    ext <;> norm_num
  inv_val := by
    apply eE.injective
    rw [map_mul, bEx, eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk, map_one]
    ext <;> norm_num

theorem aEx_ne_zero : aEx ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.re (congrArg eE h)
  rw [aEx, eE.apply_symm_apply, map_zero] at this
  norm_num at this

theorem not_inMon_aEx : ¬ InMon qf aEx := by
  intro h
  apply nq_ne_zero aEx_mem h aEx_ne_zero
  rw [aEx, eE.apply_symm_apply]; simp [nq]

theorem central (n : ℚ) (z : H) : (⟨n, 0, 0, 0⟩ : H) * z = z * ⟨n, 0, 0, 0⟩ := by
  rw [scal_mul, mul_scal]

/-- **`(1 + e₂, 2)` is not right quasi-Euclidean in `stdO`**, with any quotients and remainders
in `stdO`. -/
theorem not_isRightQEPair_ex : ¬ IsRightQEPair stdO aEx bEx := by
  intro h
  obtain ⟨g, -, ⟨x, hx, y, hy, hgxy⟩, ⟨u, hu, hau⟩, ⟨v, hv, hbv⟩⟩ := exists_gcd h aEx_mem bEx_mem
  obtain ⟨x0, x1, x2, x3, hX⟩ := hx
  obtain ⟨y0, y1, y2, y3, hY⟩ := hy
  obtain ⟨u0, u1, u2, u3, hU⟩ := hu
  obtain ⟨v0, v1, v2, v3, hV⟩ := hv
  have hG : eE g = ⟨((x0 + x2 + 2 * y0 : ℤ) : ℚ), ((x1 - x3 + 2 * y1 : ℤ) : ℚ),
      ((x0 + x2 + 2 * y2 : ℤ) : ℚ), ((x3 - x1 + 2 * y3 : ℤ) : ℚ)⟩ := by
    rw [hgxy, map_add, map_mul, map_mul, aEx, bEx, eE.apply_symm_apply, eE.apply_symm_apply,
      hX, hY, mk_mul_mk, mk_mul_mk]
    ext <;> simp
    ring
  -- the reduced norm of `g` is divisible by `4`
  set M : ℤ := (x0 + x2) * (y0 - y2) + (y0 * y0 - y2 * y2) + (x1 - x3) * (y1 + y3) +
    (y1 * y1 - y3 * y3) with hM
  have hnqG : nq (eE g) = ((4 * M : ℤ) : ℚ) := by
    rw [hG, hM]; simp only [nq]; push_cast; ring
  have h1 : eE g * eE v = ⟨2, 0, 0, 0⟩ := by rw [← map_mul, ← hbv, bEx, eE.apply_symm_apply]
  have h2 : eE g * eE u = ⟨1, 0, 1, 0⟩ := by rw [← map_mul, ← hau, aEx, eE.apply_symm_apply]
  -- `nrd(v) = ±1`
  have h4 : ((4 : ℤ) : ℚ) = ((4 * M * nqZ v0 v1 v2 v3 : ℤ) : ℚ) := by
    have := congrArg nq h1
    rw [nq_mul, hnqG, hV, nq_int] at this
    push_cast at this ⊢
    rw [this]; simp [nq]; norm_num
  have h4' : (4 : ℤ) = 4 * M * nqZ v0 v1 v2 v3 := by exact_mod_cast h4
  have hMn : nqZ v0 v1 v2 v3 * M = 1 := by linarith
  have hn := Int.eq_one_or_neg_one_of_mul_eq_one hMn
  -- `nrd(v) (1 + e₂) = 2 v̄ u`
  have key : (⟨nq (eE v), 0, 0, 0⟩ : H) * ⟨1, 0, 1, 0⟩ = (⟨2, 0, 0, 0⟩ : H) * cj (eE v) * eE u :=
    calc (⟨nq (eE v), 0, 0, 0⟩ : H) * ⟨1, 0, 1, 0⟩
        = (⟨nq (eE v), 0, 0, 0⟩ : H) * (eE g * eE u) := by rw [h2]
      _ = eE g * ⟨nq (eE v), 0, 0, 0⟩ * eE u := by rw [← mul_assoc, central]
      _ = eE g * (eE v * cj (eE v)) * eE u := by rw [mul_cj_self]
      _ = eE g * eE v * cj (eE v) * eE u := by rw [← mul_assoc]
      _ = (⟨2, 0, 0, 0⟩ : H) * cj (eE v) * eE u := by rw [h1]
  have hre := congrArg QuaternionAlgebra.re key
  rw [hV, hU, nq_int] at hre
  simp only [cj, mk_mul_mk] at hre
  have hZ : (nqZ v0 v1 v2 v3 : ℤ) = 2 * (v0 * u0 + v1 * u1 - v2 * u2 - v3 * u3) := by
    have : ((nqZ v0 v1 v2 v3 : ℤ) : ℚ) = ((2 * (v0 * u0 + v1 * u1 - v2 * u2 - v3 * u3) : ℤ) : ℚ) := by
      push_cast; linear_combination hre
    exact_mod_cast this
  generalize v0 * u0 + v1 * u1 - v2 * u2 - v3 * u3 = k at hZ
  rcases hn with hn | hn <;> omega

/-- **(C1) fails in the L2944 reading without the hypothesis of `alg:gcd`.** `stdO` is right
Clifford-Euclidean with `R^mon = 𝒪 ∩ cliffordMonoid` (`covering_stdO`, `N = |nrd|`), and
`(a, b) = (1 + e₂, 2) ∈ (R^mon)²` has `b` a unit, `b⁻¹ a ∈ Vec(K)` (and `b a^* ∈ Vec`), but is
not right quasi-Euclidean. The element `a` is not in `C^× ∪ {0}` and has `N(a) = 0`, so this is
no counterexample in the L404 reading, and `stdO` violates `hz`. -/
theorem euclideanCM_stdO_not_quasiEuclidean :
    CoveringRadius.IsRightCliffordEuclideanWith qf stdO N ∧
      aEx ∈ stdO ∧ aEx ∈ cliffordMonoid qf ∧ bEx ∈ stdO ∧ bEx ∈ cliffordMonoid qf ∧
      IsUnit bEx ∧ Ring.inverse bEx * aEx ∈ Vec qf ∧ bEx * transpose qf aEx ∈ Vec qf ∧
      ¬ InMon qf aEx ∧ aEx ≠ 0 ∧ N aEx = 0 ∧ ¬ IsRightQEPair stdO aEx bEx := by
  have hv : Ring.inverse bEx * aEx ∈ Vec qf := by
    rw [show bEx = (bUnit : Clf qf) from rfl, Ring.inverse_unit, mem_Vec_iff_imK, map_mul]
    show (eE (eE.symm ⟨1 / 2, 0, 0, 0⟩) * eE aEx).imK = 0
    rw [aEx, eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk]; simp
  refine ⟨covering_stdO, aEx_mem, mem_cliffordMonoid _, bEx_mem, mem_cliffordMonoid _,
    bUnit.isUnit, hv, ?_, not_inMon_aEx, aEx_ne_zero, ?_, not_isRightQEPair_ex⟩
  · rw [mem_Vec_iff_imK, map_mul, eE_transpose, aEx, bEx, eE.apply_symm_apply,
      eE.apply_symm_apply]
    simp [CasesSmall.rev]
  · rw [N_of (a := 1) (b := 0) (c := 1) (d := 0) (by rw [aEx, eE.apply_symm_apply]; simp)]
    simp [nqZ]

/-- **(C2) holds for `stdO`**: every right unimodular pair (`def:right-unimodular`) of `stdO` is
right quasi-Euclidean (from `weakly_stdO`, `quasiEuclidean_of_weakly`). -/
theorem quasiEuclidean_unimodular_stdO {a b : Clf qf}
    (h : ∃ c d, IsSL2O qf stdO !![c, d; a, b]) : IsRightQEPair stdO a b :=
  quasiEuclidean_of_weakly ⟨N, WeaklyEuclideanOrder.weakly_stdO⟩ h

end StdO

end CliffAuto.Orders.QuasiEuclidean
