import CliffAuto.Algorithms.L5750

/-!
# `prop:copy-contains-s`: crossing into a translate of `D` whose closure contains a cusp

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:copy-contains-s` (L5910-5915, proof L5917-5922), in the subsection "Generators of
`SL_2(O)` (algorithms)". It uses the fundamental domain `D` of `E:fundamental-domain`
(L5047-5049, `T:fundamental-domain` L5123-5129), the bubble domain `B` (`def:bubble-domain`),
`Γ_∞` and the remark before the proposition (L5907-5909): the only point of `Γ·∞` in `D̄` is `∞`.

Main declarations: `copy_contains_s` (the proposition) and `gammaInf_of_inClosure` (its
content: if `M_s(s) = ∞` and `s ∈ g(D)‾`, then `M_s g ∈ Γ_∞`).

Reused: `Algorithms/L5750.lean` (`act`, `act_comp`, `act_inv`, `nval_mul_eq_one`, `isSL2O_mul`,
`isSL2O_adj`, `adj_mul_one`) and `Domains/BubbleDomain.lean` (`bubbleDomain`, `Nval`, `ht`,
`zpart`, `mem_bubble_iff_core`, `row_of_sl2`, `row_facts`, `continuous_Nval`), and `moeb`,
`moeb_none_iff` (`Cusps/Completable.lean`, `Domains/Stabilizer.lean`).

## Conventions

As in `Domains/BubbleDomain.lean` and `Algorithms/L5750.lean`: `C_n = C p`,
`ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `Γ` is represented by the matrices of `SL_2(O)`
(`IsSL2O`), `g(x) = act g x`, `|cx + d|² = Nval c d x`. Further:

* Cusps `V_n ∪ {∞}` are `Option (E p)` (`none = ∞`); a matrix `M` takes `s` to `∞` when
  `moeb (Q p) M (s.map (vec p)) = none`, i.e. `c s + d = 0` (resp. `c = 0` for `s = ∞`).
* `Γ_∞` is `{T ∈ SL_2(O) : T 1 0 = 0}` (the stabilizer of `∞`, `moeb_none_iff`).
* `D = {x ∈ B° : π(x) ∈ F}` is `fundDomain O F`, with `π(x) = (x_0, …, x_{n-1})`.
* A translate of `D` is `D' = g(D) = act g '' D` for `g ∈ SL_2(O)`.
* "The closure of `D'` contains `s`" is `InClosure D' s`: closure is taken in
  `ℋ^{n+1} ∪ V_n ∪ {∞}`, whose topology is the Euclidean one near a point `s ∈ V_n` (so
  `(s, 0) ∈ closure D'` in `V_{n+1}`), and whose neighbourhoods of `∞` are the sets
  `{w : |w| > R}`; so `∞ ∈ D̄'` means `|w|² = |z|² + ζ² = Nval 1 0 w` is unbounded on `D'`.

## Divergences

* `F` is an arbitrary subset of `V_n`: the hypotheses that `F` is an open fundamental domain for
  `Γ_∞` and the interior of a compact convex polytope are not used, so they are dropped (the
  theorem proved is stronger). Only `D ⊆ B` is used.
* "Unimodular" is dropped from the hypotheses on `s` (stronger statement): the proof only uses the
  given matrix `M_s ∈ SL_2(O)` with `M_s(s) = ∞`.
* `O` is a Clifford-stable discrete subring (`IsCliffordStable`, `IsDiscrete`), the standing
  hypotheses of `characterization_of_bubble_domain`.
* Proof route. The printed proof transports the closure statement through `T M_s`, which needs
  the extension of Möbius maps to the boundary, and quotes the remark that `∞` is the only point
  of `Γ·∞` in `D̄` ("every other point of `Γ·∞` is the center of a bubble of positive radius").
  Here: put `h = M_s g` and `T = h^{-1} = Adj(h)`. For `x ∈ D ⊆ B`, `|cx + d| ≥ 1` for the bottom
  row of `h`, so `y = h(x)` satisfies `|c'y + d'| ≤ 1` for the bottom row of `h^{-1}`
  (`nval_mul_eq_one`); if `h ∉ Γ_∞` this confines `y` to a closed bounded bubble
  (`bounded_of_not_inf`). But `s ∈ D̄'` forces points `w = g(x)` with `|c_s w + d_s| → 0`
  (bottom row of `M_s`, as `c_s s + d_s = 0`), i.e. `|c'' y + d''| → ∞` for the bottom row of
  `M_s^{-1}` and `y = M_s(w)`, which is impossible on a bounded set. For `s = ∞` the same
  argument is run with `g` in place of `h`. Then `T ∈ Γ_∞` and `T M_s(g x) = x ∈ D`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Algorithms.L5750

noncomputable section

namespace CliffAuto.Algorithms.CopyContains

variable {p : ℕ}

/-- The projection `π(x) = (x_0, …, x_{n-1})` of `x ∈ V_{n+1}` to `V_n`. -/
def proj (x : E (p + 1)) : E p := (x.1, Fin.init x.2)

/-- The fundamental domain `D = {x ∈ B° : π(x) ∈ F}` (`E:fundamental-domain`, L5047-5049). -/
def fundDomain (O : Subring (C p)) (F : Set (E p)) : Set (E (p + 1)) :=
  {x | x ∈ interior (bubbleDomain O) ∧ proj x ∈ F}

/-- `s ∈ D̄'` for a cusp `s ∈ V_n ∪ {∞}` (`none = ∞`), closure in `ℋ^{n+1} ∪ V_n ∪ {∞}`. -/
def InClosure (S : Set (E (p + 1))) : Option (E p) → Prop
  | some s => stepE p s ∈ closure S
  | none => ∀ R : ℝ, ∃ w ∈ S, R < Nval 1 0 w

/-- `Γ_∞`: the elements of `SL_2(O)` fixing `∞`. -/
def GammaInf (O : Subring (C p)) (T : Matrix (Fin 2) (Fin 2) (C p)) : Prop :=
  IsSL2O (Q p) O T ∧ T 1 0 = 0

theorem bubble_of_mem_fundDomain {O : Subring (C p)} {F : Set (E p)} {x : E (p + 1)}
    (hx : x ∈ fundDomain O F) : x ∈ bubbleDomain O :=
  interior_subset hx.1

theorem ht_pos_of_mem_fundDomain {O : Subring (C p)} {F : Set (E p)} {x : E (p + 1)}
    (hx : x ∈ fundDomain O F) : 0 < ht x :=
  (bubble_of_mem_fundDomain hx).1

theorem zpart_stepE (s : E p) : zpart (stepE p s) = vec p s := by
  simp [zpart, stepE, snocL_apply, Fin.init_snoc]

theorem ht_stepE (s : E p) : ht (stepE p s) = 0 := by
  simp [ht, stepE, snocL_apply]

theorem normSq_neg_gen {ι : Type*} [Fintype ι] [LinearOrder ι] (d : Clf (sumSq ι)) :
    normSq (-d) = normSq d := by
  simp [normSq]

theorem normSq_zero_gen {ι : Type*} [Fintype ι] [LinearOrder ι] :
    normSq (0 : Clf (sumSq ι)) = 0 := by
  simp [normSq]

theorem normSq_add_le_gen {ι : Type*} [Fintype ι] [LinearOrder ι] (a b : Clf (sumSq ι)) :
    normSq (a + b) ≤ 2 * normSq a + 2 * normSq b := by
  have := normSq_sub_le a (-b)
  rwa [sub_neg_eq_add, normSq_neg_gen] at this

theorem normSq_le_gen {ι : Type*} [Fintype ι] [LinearOrder ι] (a b : Clf (sumSq ι)) :
    normSq a ≤ 2 * normSq (a + b) + 2 * normSq b := by
  have := normSq_add_le_gen (a + b) (-b)
  rwa [add_neg_cancel_right, normSq_neg_gen] at this

theorem normSq_neg' (d : C p) : normSq (ι := Fin p) (-d) = normSq (ι := Fin p) d :=
  normSq_neg_gen (ι := Fin p) d

theorem normSq_one' : normSq (ι := Fin p) (1 : C p) = 1 := by
  have := normSq_algebraMap (ι := Fin p) 1
  rw [map_one, one_pow] at this
  exact this

/-- `|cz + d|² ≤ ζ²|c|² + 2|c|²|z|² + 2|d|²`. -/
theorem nval_le {c d : C p} (hc : IsScalar (sumSq (Fin p)) (nrd (sumSq (Fin p)) c))
    (y : E (p + 1)) :
    Nval c d y ≤ ht y ^ 2 * normSq (ι := Fin p) c +
      2 * (normSq (ι := Fin p) c * normSq (ι := Fin p) (zpart y)) + 2 * normSq (ι := Fin p) d := by
  have h1 : normSq (ι := Fin p) (c * zpart y + d) ≤
      2 * normSq (ι := Fin p) (c * zpart y) + 2 * normSq (ι := Fin p) d :=
    normSq_add_le_gen (ι := Fin p) _ _
  have h2 : normSq (ι := Fin p) (c * zpart y) =
      normSq (ι := Fin p) c * normSq (ι := Fin p) (zpart y) :=
    normSq_mul_vec (ι := Fin p) hc (zpart_mem y)
  unfold Nval
  linarith

/-- If `c ≠ 0` and `|cy + d| ≤ 1` then `y` lies in a bounded set. -/
theorem bound_of_nval_le_one {c d : C p} (hc0 : c ≠ 0)
    (hc : IsScalar (sumSq (Fin p)) (nrd (sumSq (Fin p)) c)) {y : E (p + 1)}
    (hy : Nval c d y ≤ 1) :
    ht y ^ 2 ≤ 1 / normSq (ι := Fin p) c ∧
      normSq (ι := Fin p) (zpart y) ≤ 2 * (1 + normSq (ι := Fin p) d) / normSq (ι := Fin p) c := by
  have hcp := normSq_pos (ι := Fin p) hc0
  have hw0 := normSq_nonneg (ι := Fin p) (c * zpart y + d)
  have hN : ht y ^ 2 * normSq (ι := Fin p) c + normSq (ι := Fin p) (c * zpart y + d) ≤ 1 := hy
  have h1 : normSq (ι := Fin p) (c * zpart y) ≤
      2 * normSq (ι := Fin p) (c * zpart y + d) + 2 * normSq (ι := Fin p) d :=
    normSq_le_gen (ι := Fin p) _ _
  have h2 : normSq (ι := Fin p) (c * zpart y) =
      normSq (ι := Fin p) c * normSq (ι := Fin p) (zpart y) :=
    normSq_mul_vec (ι := Fin p) hc (zpart_mem y)
  have h0 := mul_nonneg (sq_nonneg (ht y)) hcp.le
  constructor
  · rw [le_div_iff₀ hcp]; linarith
  · rw [le_div_iff₀ hcp]; nlinarith

/-- For `γ ∈ SL_2(O)` and `x ∈ B`: `|c'γ(x) + d'| ≤ 1` for the bottom row of `γ^{-1}`. -/
theorem nval_adj_le_one {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {γ : Matrix (Fin 2) (Fin 2) (C p)} (hγ : IsSL2O (Q p) O γ) {x : E (p + 1)}
    (hx : x ∈ bubbleDomain O) :
    Nval (cliffordAdj (Q p) γ 1 0) (cliffordAdj (Q p) γ 1 1) (act γ x) ≤ 1 := by
  have hk := isSL2O_adj hO hγ
  have e := nval_mul_eq_one hγ.1 hk.1 (adj_mul_one hγ.1) hx.1
  have h1 : 1 ≤ Nval (γ 1 0) (γ 1 1) x :=
    (mem_bubble_iff_core hO hdisc hx.1).1 hx _ _ (row_of_sl2 hγ)
  have hpos : 0 < Nval (γ 1 0) (γ 1 1) x := by linarith
  set a := Nval (cliffordAdj (Q p) γ 1 0) (cliffordAdj (Q p) γ 1 1) (act γ x)
  by_contra hlt
  push Not at hlt
  nlinarith

theorem adj_one_zero (γ : Matrix (Fin 2) (Fin 2) (C p)) :
    cliffordAdj (Q p) γ 1 0 = -transpose (Q p) (γ 1 0) := by
  simp [cliffordAdj]

theorem adj_one_zero_ne {γ : Matrix (Fin 2) (Fin 2) (C p)} (h : γ 1 0 ≠ 0) :
    cliffordAdj (Q p) γ 1 0 ≠ 0 := by
  rw [adj_one_zero, neg_ne_zero]
  intro h0
  apply h
  have := congrArg (transpose (Q p)) h0
  simpa using this

/-- If `γ ∉ Γ_∞`, then `γ(B)` is bounded: `γ(x)_n² ≤ A` and `|π(γ(x))|² ≤ B'` for `x ∈ B`. -/
theorem bounded_of_not_inf {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {γ : Matrix (Fin 2) (Fin 2) (C p)} (hγ : IsSL2O (Q p) O γ)
    (h0 : γ 1 0 ≠ 0) :
    ∃ A B' : ℝ, ∀ x ∈ bubbleDomain O,
      ht (act γ x) ^ 2 ≤ A ∧ normSq (ι := Fin p) (zpart (act γ x)) ≤ B' := by
  have hk := isSL2O_adj hO hγ
  obtain ⟨-, -, -, -, hS, -⟩ := row_facts (row_of_sl2 hk)
  exact ⟨_, _, fun x hx =>
    bound_of_nval_le_one (adj_one_zero_ne h0) hS (nval_adj_le_one hO hdisc hγ hx)⟩

/-- The content of `prop:copy-contains-s`: if `M(s) = ∞` and `s ∈ g(D)‾`, then the element
`h = M g` of `SL_2(O)` lies in `Γ_∞`. -/
theorem gammaInf_of_inClosure {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) (F : Set (E p)) {g M : Matrix (Fin 2) (Fin 2) (C p)}
    (hg : IsSL2O (Q p) O g) (hM : IsSL2O (Q p) O M) {s : Option (E p)}
    (hs : CliffAuto.Cusps.moeb (Q p) M (s.map (vec p)) = none)
    (hcl : InClosure (act g '' fundDomain O F) s) : (M * g) 1 0 = 0 := by
  cases s with
  | none =>
    have hM0 : M 1 0 = 0 := (CliffAuto.Domains.moeb_none_iff (Q p) M).1 hs
    have hg0 : g 1 0 = 0 := by
      by_contra h0
      obtain ⟨A, B', hb⟩ := bounded_of_not_inf hO hdisc hg h0
      obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := hcl (A + B')
      obtain ⟨h1, h2⟩ := hb x (bubble_of_mem_fundDomain hx)
      have : Nval 1 0 (act g x) = ht (act g x) ^ 2 + normSq (ι := Fin p) (zpart (act g x)) := by
        simp [Nval, normSq_one']
      linarith
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM0, hg0]
  | some s =>
    have hs' : M 1 0 * vec p s + M 1 1 = 0 := by
      simp only [Option.map_some, CliffAuto.Cusps.moeb] at hs
      split_ifs at hs with h
      exact h
    by_contra h0
    have hh := isSL2O_mul hM hg
    obtain ⟨A, B', hb⟩ := bounded_of_not_inf hO hdisc hh h0
    set m := cliffordAdj (Q p) M
    have hm := isSL2O_adj hO hM
    obtain ⟨-, -, -, -, hmS, -⟩ := row_facts (row_of_sl2 hm)
    set K := A * normSq (ι := Fin p) (m 1 0) + 2 * (normSq (ι := Fin p) (m 1 0) * B') +
      2 * normSq (ι := Fin p) (m 1 1) + 1 with hK
    have hKpos : 0 < K := by
      obtain ⟨x0, hx0⟩ : ∃ x, x ∈ act g '' fundDomain O F := by
        by_contra hne
        push Not at hne
        have : act g '' fundDomain O F = ∅ := Set.eq_empty_iff_forall_notMem.2 hne
        rw [InClosure, this, closure_empty] at hcl
        exact hcl
      obtain ⟨x, hx, -⟩ := hx0
      obtain ⟨h1, h2⟩ := hb x (bubble_of_mem_fundDomain hx)
      have := nval_le (d := m 1 1) hmS (act (M * g) x)
      have hA : 0 ≤ ht (act (M * g) x) ^ 2 := sq_nonneg _
      have hB0 := normSq_nonneg (ι := Fin p) (zpart (act (M * g) x))
      have hm0 := normSq_nonneg (ι := Fin p) (m 1 0)
      have hm1 := normSq_nonneg (ι := Fin p) (m 1 1)
      have : 0 ≤ A := hA.trans h1
      have : 0 ≤ B' := hB0.trans h2
      positivity
    have hval : Nval (M 1 0) (M 1 1) (stepE p s) = 0 := by
      have h00 : normSq (ι := Fin p) (0 : C p) = 0 := normSq_zero_gen (ι := Fin p)
      simp only [Nval, ht_stepE, zpart_stepE, hs']
      rw [h00]; ring
    have hU : IsOpen {w : E (p + 1) | Nval (M 1 0) (M 1 1) w < K⁻¹} :=
      isOpen_lt (continuous_Nval _ _) continuous_const
    obtain ⟨w, hwU, x, hx, rfl⟩ := mem_closure_iff.1 hcl _ hU (by
      show Nval (M 1 0) (M 1 1) (stepE p s) < K⁻¹
      rw [hval]; exact inv_pos.2 hKpos)
    have hxh := ht_pos_of_mem_fundDomain hx
    have hwh := (act_spec hg.1 hxh).2.2.2
    have e1 := nval_mul_eq_one hM.1 hm.1 (adj_mul_one hM.1) hwh
    rw [act_comp hM.1 hg.1 hxh] at e1
    obtain ⟨h1, h2⟩ := hb x (bubble_of_mem_fundDomain hx)
    have hle := nval_le (d := m 1 1) hmS (act (M * g) x)
    have hm0 := normSq_nonneg (ι := Fin p) (m 1 0)
    have hNm : Nval (m 1 0) (m 1 1) (act (M * g) x) ≤ K - 1 := by
      have := mul_le_mul_of_nonneg_right h1 hm0
      have := mul_le_mul_of_nonneg_left h2 hm0
      linarith
    have hpos := (act_spec hM.1 hwh).2.2.1
    set a := Nval (m 1 0) (m 1 1) (act (M * g) x)
    set b := Nval (M 1 0) (M 1 1) (act g x)
    have hwU' : b < K⁻¹ := hwU
    have : b * K < 1 := by
      have := mul_lt_mul_of_pos_right hwU' hKpos
      rwa [inv_mul_cancel₀ hKpos.ne'] at this
    nlinarith

/-- **`prop:copy-contains-s`** (auto tex `cliff-revised-revision-01-auto.tex`, line 5910,
§9 "Generators of `SL_2(O)` (algorithms)"):

> Let `s` be a unimodular cusp and let `D'` be a translate of `D` whose closure contains `s`.
> Let `M_s ∈ SL_2(O)` be a matrix taking `s` to `∞`. Fix `P ∈ D'`. Then there exists
> `T ∈ Γ_∞` such that `T M_s(P) ∈ D`.

Here `D = fundDomain O F`, `D' = g(D)` with `g ∈ SL_2(O)`, the cusp `s ∈ V_n ∪ {∞}` is
`s : Option (E p)`, "`M_s(s) = ∞`" is `moeb (Q p) Ms (s.map (vec p)) = none`, "`s ∈ D̄'`" is
`InClosure D' s`, and `T ∈ Γ_∞` is `IsSL2O (Q p) O T ∧ T 1 0 = 0`. Divergences (see the module
docstring): `F` arbitrary, "unimodular" dropped (both make the statement stronger), `O`
Clifford-stable and discrete. `T` is explicit: `T = (M_s g)^{-1} = Adj(M_s g)`. -/
theorem copy_contains_s {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) (F : Set (E p)) {g Ms : Matrix (Fin 2) (Fin 2) (C p)}
    (hg : IsSL2O (Q p) O g) (hMs : IsSL2O (Q p) O Ms) {s : Option (E p)}
    (hs : CliffAuto.Cusps.moeb (Q p) Ms (s.map (vec p)) = none)
    (hcl : InClosure (act g '' fundDomain O F) s)
    {P : E (p + 1)} (hP : P ∈ act g '' fundDomain O F) :
    ∃ T : Matrix (Fin 2) (Fin 2) (C p), GammaInf O T ∧ act T (act Ms P) ∈ fundDomain O F := by
  obtain ⟨x, hx, rfl⟩ := hP
  have hh := isSL2O_mul hMs hg
  have hxh := ht_pos_of_mem_fundDomain hx
  refine ⟨cliffordAdj (Q p) (Ms * g), ⟨isSL2O_adj hO hh, ?_⟩, ?_⟩
  · rw [adj_one_zero, gammaInf_of_inClosure hO hdisc F hg hMs hs hcl, map_zero, neg_zero]
  · rw [act_comp hMs.1 hg.1 hxh, act_inv (isSL2O_adj hO hh).1 hh.1 (adj_mul_one hh.1) hxh]
    exact hx

end CliffAuto.Algorithms.CopyContains
