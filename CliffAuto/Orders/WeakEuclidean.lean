import CliffAuto.Orders.ProperInputs

/-!
# Clifford-Euclidean orders: unimodular rows and cuspidal principality

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`:

* `def:clifford-euclidean` (L3137-3150): `IsRightCliffordEuclideanWith`, `IsRightCliffordEuclidean`;
* `rem:still-vec` (L3276-3285): `still_vec`;
* `prop:weak-euclidean-implies-weak-unimodular` (L3287-3290): `weak_euclidean_implies_weak_unimodular`;
* `def:cpir` (L3315-3320): `IsRightCuspidallyPrincipal`;
* `cor:Euclidean-implies-unimodular` (L3325-3328): `euclidean_implies_unimodular` (any field, with
  a denominator hypothesis) and `euclidean_implies_unimodular_rat` (`ℚ`, for an order).

Paper convention: `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)` (`CliffAuto.Clifford.Clf`).
`SL_2(𝒪)` is `IsSL2O` (`CliffAuto.Orders.ClosedUnderConj`: `eqn:clifford-algebraic` and
`def:clifford-bianchi-groups`), and the Clifford monoid `C^mon = C^× ∪ {0}` is `InMon` (L405).

## Method

Both results come from one reduction (`reduce`), proved by strong induction on the Euclidean norm
as in the proof of the proposition: if `x, y ∈ 𝒪^mon` and `x y^* ∈ Vec`, then there are
`w ∈ C^mon` and `(a b; c d) ∈ SL_2(𝒪)` with `(x, y) = w·(c, d)`. The step `x ≠ 0` divides,
`y = x t + r`, applies the induction hypothesis to the row `(r, -x)` (`rem:still-vec` gives
`r(-x)^* ∈ Vec`), and moves back with `g ↦ g(-S)` (`isSL2O_swap`) and `g ↦ g T_t`
(`isSL2O_mulT`). This is the paper's `(μ,ν) M = (0,u)`, read as `(μ,ν) = u·(bottom row of M⁻¹)`.
For the proposition, `μ𝒪 + ν𝒪 = 𝒪` makes `w` a unit of `𝒪`, and `diag((w^*)^{-1}, w)` (`isSL2O_diag`)
gives the matrix; for the corollary, `v = x⁻¹ y = c⁻¹ d`. The gcd of the printed proof of the
corollary is thereby bypassed: its last step reduces to the proposition, whose proof already
contains the same Euclidean algorithm.

## Fidelity (divergences, common to the file)

* Generality: any field `K` and quadratic space `(W, q)`; the hypothesis `hN`
  (`r² + q(w) = 0 ⇒ r = 0, w = 0`, i.e. the norm form `v v̄` on `Vec` is anisotropic) replaces
  the paper's positive-definite rational form `d_1 x_1² + ⋯` (where it holds since `d_i > 0`).
  It is used only to know that nonzero Clifford vectors (`T_t`, the partial quotients) are
  invertible, so that `a t + b ∈ C^mon`.
* `𝒪` is any `*`-stable subring of `Clf(W,q)`; the order hypothesis is not used by the
  proposition. The corollary uses only that every Clifford vector has a nonzero scalar multiple
  in `𝒪` (`euclidean_implies_unimodular`); `euclidean_implies_unimodular_rat` derives this from
  `IsOrder` over `ℚ`.
* `R^mon` is `𝒪 ∩ C^mon` with `C^mon = C^× ∪ {0}` (`InMon`, L405) rather than the monoid of
  `defn:CliffordGroup`; this is the monoid used by `SL_2(𝒪)` in `IsSL2O`.
* The norm is any `N : Clf → ℕ` (only its values on `𝒪^mon` matter). "`x` is a zero-divisor" is
  read in `𝒪`, on either side (`IsZeroDivisorIn`); only `N(x) = 0 ⇒ x` zero-divisor is used.
* "Clifford-Euclidean" is the right Clifford-Euclidean property of `def:clifford-euclidean`
  (L3186: for `*`-stable orders right and left coincide).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Orders.WeakEuclidean

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-! ### Definitions -/

/-- `x` is a zero-divisor of the subring `𝒪` (on the left or on the right). -/
def IsZeroDivisorIn (O : Subring (Clf q)) (x : Clf q) : Prop :=
  ∃ y ∈ O, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)

/-- `def:clifford-euclidean` (L3137-3150) for a given norm `N`: `𝒪` is `*`-stable, and
1. for `x ∈ 𝒪^mon`, `N(x) = 0` iff `x` is a zero-divisor;
2. for all `x, y ∈ 𝒪^mon` with `N(x) > 0` and `x y^* ∈ Vec(𝒪) = 𝒪 ∩ Vec`, there are `t ∈ Vec(𝒪)`
   and `r ∈ 𝒪^mon` with `y = x t + r` and `N(r) < N(x)`.
Here `𝒪^mon = 𝒪 ∩ C^mon` (`InMon`). -/
def IsRightCliffordEuclideanWith (O : Subring (Clf q)) (N : Clf q → ℕ) : Prop :=
  IsStarStable q O ∧
    (∀ x ∈ O, InMon q x → (N x = 0 ↔ IsZeroDivisorIn O x)) ∧
    (∀ x ∈ O, InMon q x → ∀ y ∈ O, InMon q y → 0 < N x →
      x * transpose q y ∈ O → x * transpose q y ∈ Vec q →
      ∃ t ∈ O, t ∈ Vec q ∧ ∃ r ∈ O, InMon q r ∧ y = x * t + r ∧ N r < N x)

/-- `def:clifford-euclidean`: right Clifford-Euclidean for some norm `N : 𝒪^mon → ℕ`. -/
def IsRightCliffordEuclidean (O : Subring (Clf q)) : Prop :=
  ∃ N : Clf q → ℕ, IsRightCliffordEuclideanWith O N

/-- The right ideal `μ𝒪 + ν𝒪`. -/
def rightSpan (O : Subring (Clf q)) (μ ν : Clf q) : Set (Clf q) :=
  {z | ∃ s ∈ O, ∃ t ∈ O, z = μ * s + ν * t}

/-! ### Auxiliary facts -/

theorem star_mem {O : Subring (Clf q)} (hS : IsStarStable q O) {x : Clf q} (hx : x ∈ O) :
    transpose q x ∈ O := by
  have : transpose q x ∈ transpose q '' (O : Set (Clf q)) := ⟨x, hx, rfl⟩
  rw [hS] at this; exact this

theorem inMon_one : InMon q (1 : Clf q) := Or.inr ⟨1, one_mem _, rfl⟩

theorem inMon_zero : InMon q (0 : Clf q) := Or.inl rfl

theorem inMon_mul {x y : Clf q} (hx : InMon q x) (hy : InMon q y) : InMon q (x * y) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  · left; simp
  · exact inMon_unit_mul hu hy

/-- Under `hN`, every Clifford vector lies in `C^mon`. -/
theorem inMon_of_mem_Vec (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0)
    {v : Clf q} (hv : v ∈ Vec q) : InMon q v := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  obtain ⟨u, rfl⟩ := isUnit_of_mem_Vec_of_ne_zero q hN hv h0
  exact Or.inr ⟨u, Subgroup.subset_closure hv, rfl⟩

/-- If `a, b ∈ C^mon`, `a b^* ∈ Vec` and `t ∈ Vec`, then `a t + b ∈ C^mon`. -/
theorem inMon_mul_add (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0)
    {a b t : Clf q} (ha : InMon q a) (hb : InMon q b) (hab : a * transpose q b ∈ Vec q)
    (ht : t ∈ Vec q) : InMon q (a * t + b) := by
  rcases ha with rfl | ⟨u, hu, rfl⟩
  · simpa using hb
  have hx := inv_mul_mem_Vec hu hab
  have e : (u : Clf q) * t + b = u * (t + ((u⁻¹ : (Clf q)ˣ) : Clf q) * b) := by
    rw [mul_add, ← mul_assoc, u.mul_inv, one_mul]
  rw [e]
  exact inMon_mul (Or.inr ⟨u, hu, rfl⟩) (inMon_of_mem_Vec hN (add_mem ht hx))

/-- The bottom row of `(a b; c d) ∈ SL_2(𝒪)` is right unimodular: `c(-b^*) + d a^* = 1`
(the transpose of `Δ = a d^* - b c^* = 1`). -/
theorem bottom_bezout {O : Subring (Clf q)} {a b c d : Clf q} (h : IsSL2O q O !![a, b; c, d]) :
    c * -transpose q b + d * transpose q a = 1 := by
  obtain ⟨-, hd, -⟩ := isSL2O_iff.1 h
  have := congrArg (transpose q) hd
  rw [map_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    transpose_one'] at this
  rw [← this]; noncomm_ring

/-- `g ↦ g T_t` with `T_t = (1 t; 0 1)`, `t ∈ Vec(𝒪)`, preserves `SL_2(𝒪)`. -/
theorem isSL2O_mulT (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0)
    {O : Subring (Clf q)} {a b c d t : Clf q} (h : IsSL2O q O !![a, b; c, d]) (htO : t ∈ O)
    (htV : t ∈ Vec q) : IsSL2O q O !![a, a * t + b; c, c * t + d] := by
  obtain ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩ := isSL2O_iff.1 h
  have htt : transpose q t = t := transpose_eq_self_of_mem_Vec q htV
  refine isSL2O_iff.2 ⟨⟨ma, inMon_mul_add hN ma mb ht htV, mc, inMon_mul_add hN mc md hb htV⟩,
    ?_, ?_, ?_, oa, add_mem (mul_mem oa htO) ob, oc, add_mem (mul_mem oc htO) od⟩
  · rw [map_add, transpose_mul, htt, ← hd]; noncomm_ring
  · rw [map_add, transpose_mul, htt, mul_add, ← mul_assoc]
    exact add_mem (InMon.conj_mem_Vec q ma htV) ht
  · rw [map_add, transpose_mul, htt, mul_add, ← mul_assoc]
    exact add_mem (InMon.conj_mem_Vec q mc htV) hb

/-- `g ↦ diag((u^*)^{-1}, u) g` preserves `SL_2(𝒪)` for `u ∈ C^×` with `u, u⁻¹ ∈ 𝒪`. -/
theorem isSL2O_diag {O : Subring (Clf q)} (hS : IsStarStable q O) {u : (Clf q)ˣ}
    (hu : u ∈ vecGroup q) (huO : (u : Clf q) ∈ O) (huiO : ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ O)
    {a b c d : Clf q} (h : IsSL2O q O !![a, b; c, d]) :
    IsSL2O q O !![transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * a,
      transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * b; (u : Clf q) * c, u * d] := by
  obtain ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩ := isSL2O_iff.1 h
  have hw : transposeUnit q u⁻¹ ∈ vecGroup q := transposeUnit_mem q (inv_mem hu)
  have hwv : ((transposeUnit q u⁻¹ : (Clf q)ˣ) : Clf q) =
      transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) := rfl
  have hwO : transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ O := star_mem hS huiO
  refine isSL2O_iff.2 ⟨⟨?_, ?_, inMon_unit_mul hu mc, inMon_unit_mul hu md⟩, ?_, ?_, ?_,
    mul_mem hwO oa, mul_mem hwO ob, mul_mem huO oc, mul_mem huO od⟩
  · rw [← hwv]; exact inMon_unit_mul hw ma
  · rw [← hwv]; exact inMon_unit_mul hw mb
  · rw [transpose_mul, transpose_mul,
      show transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * a * (transpose q d * transpose q (u : Clf q)) -
          transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * b * (transpose q c * transpose q (u : Clf q)) =
          transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * (a * transpose q d - b * transpose q c) *
            transpose q (u : Clf q) by noncomm_ring, hd, mul_one, ← transpose_mul, u.mul_inv,
      transpose_one']
  · have := ClosedUnderConj.conj_mem_Vec q hw ht
    rw [hwv] at this
    rw [transpose_mul]; simpa only [mul_assoc] using this
  · have := ClosedUnderConj.conj_mem_Vec q hu hb
    rw [transpose_mul]; simpa only [mul_assoc] using this

theorem isSL2O_one (O : Subring (Clf q)) : IsSL2O q O !![1, 0; 0, 1] :=
  isSL2O_iff.2 ⟨⟨inMon_one, inMon_zero, inMon_zero, inMon_one⟩, by simp,
    by simp, by simp, one_mem _, zero_mem _, zero_mem _, one_mem _⟩

/-- A nonzero element of `C^mon` is not a zero-divisor, so its norm is positive. -/
theorem norm_pos {O : Subring (Clf q)} {N : Clf q → ℕ} (hE : IsRightCliffordEuclideanWith O N)
    {x : Clf q} (hxO : x ∈ O) (hx : InMon q x) (hx0 : x ≠ 0) : 0 < N x := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨y, -, hy0, hy⟩ := ((hE.2.1 x hxO hx).1 h0)
  rcases hx with rfl | ⟨u, -, rfl⟩
  · exact hx0 rfl
  rcases hy with hy | hy
  · exact hy0 (by
      rw [← one_mul y, ← u.inv_mul, mul_assoc, hy, mul_zero])
  · exact hy0 (by
      rw [← mul_one y, ← u.mul_inv, ← mul_assoc, hy, zero_mul])

/-- `rem:still-vec` (L3276-3285), last sentence: if `x y^* ∈ Vec`, `x ∈ C^mon`, `q ∈ Vec` and
`y = x q + r`, then `x r^* ∈ Vec`. -/
theorem still_vec {x y t r : Clf q} (hx : InMon q x) (hxy : x * transpose q y ∈ Vec q)
    (ht : t ∈ Vec q) (hy : y = x * t + r) : x * transpose q r ∈ Vec q := by
  have hr : r = y - x * t := eq_sub_of_add_eq' hy.symm
  have htt : transpose q t = t := transpose_eq_self_of_mem_Vec q ht
  rw [hr, map_sub, transpose_mul, htt, mul_sub, ← mul_assoc]
  exact sub_mem hxy (InMon.conj_mem_Vec q hx ht)

/-! ### The reduction -/

/-- The Euclidean reduction of a row: if `x, y ∈ 𝒪^mon` with `x y^* ∈ Vec`, then
`(x, y) = w·(c, d)` for some `w ∈ C^mon` and some `(a b; c d) ∈ SL_2(𝒪)`. -/
theorem reduce (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0)
    {O : Subring (Clf q)} {N : Clf q → ℕ} (hE : IsRightCliffordEuclideanWith O N) :
    ∀ x y : Clf q, x ∈ O → InMon q x → y ∈ O → InMon q y → x * transpose q y ∈ Vec q →
      ∃ w, InMon q w ∧ ∃ a b c d, IsSL2O q O !![a, b; c, d] ∧ x = w * c ∧ y = w * d := by
  suffices H : ∀ n, ∀ x y : Clf q, N x = n → x ∈ O → InMon q x → y ∈ O → InMon q y →
      x * transpose q y ∈ Vec q →
      ∃ w, InMon q w ∧ ∃ a b c d, IsSL2O q O !![a, b; c, d] ∧ x = w * c ∧ y = w * d from
    fun x y => H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hxO hx hyO hy hxy
    by_cases hx0 : x = 0
    · exact ⟨y, hy, 1, 0, 0, 1, isSL2O_one O, by simp [hx0], by simp⟩
    have hpos := norm_pos hE hxO hx hx0
    obtain ⟨t, htO, htV, r, hrO, hr, hyeq, hlt⟩ :=
      hE.2.2 x hxO hx y hyO hy hpos (mul_mem hxO (star_mem hE.1 hyO)) hxy
    have hrx : r * transpose q (-x) ∈ Vec q := by
      have := mul_star_mem_Vec_of_mem (still_vec hx hxy htV hyeq)
      rw [map_neg, mul_neg]; exact neg_mem this
    obtain ⟨w, hw, a, b, c, d, hg, hrw, hxw⟩ :=
      ih (N r) (hn ▸ hlt) r (-x) rfl hrO hr (neg_mem hxO) (inMon_neg hx) hrx
    refine ⟨w, hw, -b, -b * t + a, -d, -d * t + c, isSL2O_mulT hN (isSL2O_swap hg) htO htV,
      ?_, ?_⟩
    · rw [mul_neg, ← hxw, neg_neg]
    · rw [mul_add, ← mul_assoc, mul_neg, ← hxw, neg_neg, ← hrw]; exact hyeq

/-! ### `prop:weak-euclidean-implies-weak-unimodular` -/

/-- `prop:weak-euclidean-implies-weak-unimodular` (`cliff-revised-revision-01-auto.tex`,
L3287-3290):

"Suppose `𝒪` is a Clifford-Euclidean order stable under `*`. Then `(μ,ν)` is right unimodular
(there exists an element of `(* *; μ ν) ∈ SL_2(𝒪)`) if and only if `μ^{-1}ν` is a Clifford
vector, `μ,ν ∈ 𝒪^mon` and `μ𝒪 + ν𝒪 = 𝒪` as right ideals."

Divergences (besides those in the file header: any field `K` with the anisotropy hypothesis `hN`
replacing positive definiteness over `ℚ`; `𝒪` any `*`-stable subring, the order hypothesis
unused; `𝒪^mon = 𝒪 ∩ (C^× ∪ {0})`):
* `μ^{-1}` is `Ring.inverse μ`. For `μ = 0` the condition "`μ^{-1}ν` is a Clifford vector" is then
  vacuous (`Ring.inverse 0 = 0`); this matches the convention that `(0, 1)` is the unimodular
  pair of the cusp `∞` (after `def:cpir`), and the proof's base case `x = 0`.
* `μ𝒪 + ν𝒪 = 𝒪` is the set equality `rightSpan 𝒪 μ ν = 𝒪`.
* The `*`-stability hypothesis is part of `IsRightCliffordEuclidean` (as in
  `def:clifford-euclidean`). -/
theorem weak_euclidean_implies_weak_unimodular
    (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0) {O : Subring (Clf q)}
    (hE : IsRightCliffordEuclidean O) (μ ν : Clf q) :
    (∃ a b, IsSL2O q O !![a, b; μ, ν]) ↔
      (Ring.inverse μ * ν ∈ Vec q ∧ (μ ∈ O ∧ InMon q μ) ∧ (ν ∈ O ∧ InMon q ν) ∧
        rightSpan O μ ν = (O : Set (Clf q))) := by
  obtain ⟨N, hE⟩ := hE
  have hS := hE.1
  constructor
  · rintro ⟨a, b, h⟩
    have hbz := bottom_bezout h
    obtain ⟨⟨-, -, mμ, mν⟩, -, -, hμν, oa, ob, oμ, oν⟩ := isSL2O_iff.1 h
    refine ⟨?_, ⟨oμ, mμ⟩, ⟨oν, mν⟩, ?_⟩
    · rcases mμ with rfl | ⟨u, hu, rfl⟩
      · simp
      · rw [Ring.inverse_unit]; exact inv_mul_mem_Vec hu hμν
    · ext z
      constructor
      · rintro ⟨s, hs, t, ht, rfl⟩
        exact add_mem (mul_mem oμ hs) (mul_mem oν ht)
      · intro hz
        refine ⟨-(transpose q b * z), neg_mem (mul_mem (star_mem hS ob) hz),
          transpose q a * z, mul_mem (star_mem hS oa) hz, ?_⟩
        calc z = (μ * -transpose q b + ν * transpose q a) * z := by rw [hbz, one_mul]
          _ = _ := by noncomm_ring
  · rintro ⟨hv, ⟨oμ, mμ⟩, ⟨oν, mν⟩, hspan⟩
    have hμν : μ * transpose q ν ∈ Vec q := by
      rcases mμ with rfl | ⟨u, hu, rfl⟩
      · simp
      · rw [Ring.inverse_unit] at hv
        have e : ν = u * (((u⁻¹ : (Clf q)ˣ) : Clf q) * ν) := by
          rw [← mul_assoc, u.mul_inv, one_mul]
        rw [e, transpose_mul, ← mul_assoc]
        exact InMon.conj_mem_Vec q (Or.inr ⟨u, hu, rfl⟩) (transpose_mem_Vec q hv)
    obtain ⟨w, hw, a, b, c, d, hg, hμ, hν⟩ := reduce hN hE μ ν oμ mμ oν mν hμν
    have h1 : (1 : Clf q) ∈ rightSpan O μ ν := by rw [hspan]; exact one_mem O
    obtain ⟨s, hs, t, ht, hst⟩ := h1
    obtain ⟨⟨-, -, -, -⟩, -, -, -, oa, ob, oc, od⟩ := isSL2O_iff.1 hg
    rcases hw with rfl | ⟨u, hu, rfl⟩
    · have : Subsingleton (Clf q) :=
        subsingleton_of_zero_eq_one (by simpa [hμ, hν] using hst.symm)
      exact ⟨a, b, by rwa [Subsingleton.elim μ c, Subsingleton.elim ν d]⟩
    -- `u (c s + d t) = 1`, so `u⁻¹ = c s + d t ∈ 𝒪`; and `u = μ(-b^*) + ν a^* ∈ 𝒪`
    have huiO : ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ O := by
      have e : ((u⁻¹ : (Clf q)ˣ) : Clf q) = c * s + d * t := by
        have h2 : (u : Clf q) * (c * s + d * t) = 1 := by
          rw [hst, hμ, hν]; noncomm_ring
        rw [← one_mul (c * s + d * t), ← u.inv_mul, mul_assoc, h2, mul_one]
      rw [e]; exact add_mem (mul_mem oc hs) (mul_mem od ht)
    have huO : (u : Clf q) ∈ O := by
      have e : (u : Clf q) = μ * -transpose q b + ν * transpose q a := by
        rw [hμ, hν, mul_assoc, mul_assoc, ← mul_add, bottom_bezout hg, mul_one]
      rw [e]
      exact add_mem (mul_mem oμ (neg_mem (star_mem hS ob))) (mul_mem oν (star_mem hS oa))
    rw [hμ, hν]
    exact ⟨_, _, isSL2O_diag hS hu huO huiO hg⟩

/-! ### `def:cpir` and `cor:Euclidean-implies-unimodular` -/

/-- `def:cpir` (L3315-3320): `𝒪` is right cuspidally principal if for every `v ∈ Vec(K)` there is
`(a b; c d) ∈ SL_2(𝒪)` with `c⁻¹ d = v` (`c` invertible, `c⁻¹ = Ring.inverse c`). -/
def IsRightCuspidallyPrincipal (O : Subring (Clf q)) : Prop :=
  ∀ v ∈ Vec q, ∃ g : Matrix (Fin 2) (Fin 2) (Clf q),
    IsSL2O q O g ∧ IsUnit (g 1 0) ∧ Ring.inverse (g 1 0) * g 1 1 = v

/-- `cor:Euclidean-implies-unimodular` (`cliff-revised-revision-01-auto.tex`, L3325-3328), first
sentence, over any field: "If `R` is a right Clifford-Euclidean order then it is right cuspidally
principal."

Divergences (besides those in the file header):
* "Order" is replaced by the only property of orders used: every Clifford vector `v` has a
  nonzero scalar multiple `m v ∈ 𝒪` with `m ∈ 𝒪` (`hden`). For orders over `ℚ` see
  `euclidean_implies_unimodular_rat`.
* The second sentence ("a similar statement holds for left Clifford-Euclidean orders") is not
  formalized: the tex defines only right cuspidal principality.
* The proof does not form the gcd of the printed proof; it applies the Euclidean reduction
  `reduce` (the algorithm of the proof of the proposition) to `(m, m v)`. -/
theorem euclidean_implies_unimodular
    (hN : ∀ (r : K) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0) {O : Subring (Clf q)}
    (hden : ∀ v ∈ Vec q, ∃ m : K, m ≠ 0 ∧ algebraMap K (Clf q) m ∈ O ∧ m • v ∈ O)
    (hE : IsRightCliffordEuclidean O) : IsRightCuspidallyPrincipal O := by
  obtain ⟨N, hE⟩ := hE
  intro v hv
  obtain ⟨m, hm0, hmO, hmvO⟩ := hden v hv
  set x := algebraMap K (Clf q) m with hxdef
  have hyx : m • v = x * v := by rw [hxdef, Algebra.smul_def]
  have hxy : x * transpose q (m • v) ∈ Vec q := by
    rw [hxdef, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (transpose_mem_Vec q (Submodule.smul_mem _ _ hv))
  obtain ⟨w, hw, a, b, c, d, hg, hxw, hyw⟩ :=
    reduce hN hE x (m • v) hmO (inMon_of_mem_Vec hN (algebraMap_mem_Vec q m)) hmvO
      (inMon_of_mem_Vec hN (Submodule.smul_mem _ _ hv)) hxy
  refine ⟨!![a, b; c, d], hg, ?_⟩
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases subsingleton_or_nontrivial (Clf q) with hsub | hnt
  · exact ⟨isUnit_of_subsingleton c, Subsingleton.elim _ _⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have : x * algebraMap K (Clf q) m⁻¹ = 1 := by
      rw [hxdef, ← map_mul, mul_inv_cancel₀ hm0, map_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨⟨-, -, mc, -⟩, -⟩ := isSL2O_iff.1 hg
  rcases hw with rfl | ⟨u, -, rfl⟩
  · exact absurd (by rw [hxw, zero_mul]) hx0
  rcases mc with rfl | ⟨u', -, rfl⟩
  · exact absurd (by rw [hxw, mul_zero]) hx0
  refine ⟨u'.isUnit, ?_⟩
  rw [Ring.inverse_unit]
  -- `u u' v = x v = m v = u d`, so `u' v = d`
  have e : (u : Clf q) * (u' * v) = u * d := by rw [← mul_assoc, ← hxw, ← hyx, hyw]
  have e2 : (u' : Clf q) * v = d := by
    have := congrArg (fun z => ((u⁻¹ : (Clf q)ˣ) : Clf q) * z) e
    simpa only [← mul_assoc, u.inv_mul, one_mul] using this
  rw [← e2, ← mul_assoc, u'.inv_mul, one_mul]

/-- Elements of `A` have a nonzero integer multiple in an order `𝒪` (`adjoin ℚ 𝒪 = A`). -/
theorem exists_nsmul_mem_of_isOrder {A : Type*} [Ring A] [Algebra ℚ A] {O : Subring A}
    (hO : CliffAuto.Orders.IsOrder O) (x : A) : ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ O := by
  have hx : x ∈ Algebra.adjoin ℚ (O : Set A) := by rw [hO.2]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_nz, ?_⟩
    rw [nsmul_eq_mul, ← map_natCast (algebraMap ℚ A), ← map_mul, Rat.den_mul_eq_num,
      map_intCast]
    exact intCast_mem O _
  | add x y _ _ hx hy =>
    obtain ⟨n1, hn1, h1⟩ := hx
    obtain ⟨n2, hn2, h2⟩ := hy
    refine ⟨n1 * n2, mul_ne_zero hn1 hn2, ?_⟩
    rw [smul_add, mul_comm n1, mul_smul, mul_comm n2, mul_smul n1 n2]
    exact add_mem (nsmul_mem h1 _) (nsmul_mem h2 _)
  | mul x y _ _ hx hy =>
    obtain ⟨n1, hn1, h1⟩ := hx
    obtain ⟨n2, hn2, h2⟩ := hy
    refine ⟨n1 * n2, mul_ne_zero hn1 hn2, ?_⟩
    rw [← smul_mul_smul]
    exact mul_mem h1 h2

/-- `cor:Euclidean-implies-unimodular` (L3325-3328), first sentence, for an order
(`CliffAuto.Orders.IsOrder`) in a rational Clifford algebra `Clf(W,q)`, `W` over `ℚ`: a right
Clifford-Euclidean order is right cuspidally principal. The anisotropy hypothesis `hN` holds for
the paper's positive definite forms. Other divergences as in `euclidean_implies_unimodular`. -/
theorem euclidean_implies_unimodular_rat {W : Type*} [AddCommGroup W] [Module ℚ W]
    {q : QuadraticForm ℚ W} (hN : ∀ (r : ℚ) (w : W), r * r + q w = 0 → r = 0 ∧ w = 0)
    {O : Subring (Clf q)} (hO : CliffAuto.Orders.IsOrder O) (hE : IsRightCliffordEuclidean O) :
    IsRightCuspidallyPrincipal O := by
  refine euclidean_implies_unimodular hN (fun v _ => ?_) hE
  obtain ⟨n, hn, hnv⟩ := exists_nsmul_mem_of_isOrder hO v
  refine ⟨n, Nat.cast_ne_zero.mpr hn, by rw [map_natCast]; exact natCast_mem O n, ?_⟩
  rwa [Nat.cast_smul_eq_nsmul]

end CliffAuto.Orders.WeakEuclidean
