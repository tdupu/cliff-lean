import CliffAuto.Algorithms.L5750

/-!
# `L5712-lemma`: `g(B_g^-) = B_{g^{-1}}^+`, and the centres of `B_g`, `B_{g^{-1}}`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled lemma
at L5712-5715 (proof L5716-5746), in the subsection "Generators of `SL_2(O)` (theoretical)",
with the notation `B_g = {x : |cx + d| = 1} = B_{1/|c|}(-c^{-1}d)` and `B_g^±`, `B̄_g^±`
(L5704-5710).

Main declarations: `L5712_lemma` (the lemma as printed, together with the closed form
`g(B̄_g^+) = B̄_{g^{-1}}^-` and `g(B_g) = B_{g^{-1}}` that the printed proof establishes), and
`nval_eq_center` / `bubble_eq_sphere` (justifying the name "centre": `B_g` is the Euclidean
hemisphere of radius `1/|c|` about `center g = -c^{-1}d`).

Reused: `act`, `act_spec`, `act_inv`, `nval_mul_eq_one`, `bubble`, `eq_adj_of_mul_eq_one`,
`mul_adj_one`, `isSL2O_adj` (`Algorithms/L5750.lean`); `Nval`, `ht`, `zpart`, `isSL2_glg`,
`normSq_mul_vec`, `inMon_isScalar` (`Domains/BubbleDomain.lean`); `distBdry`
(`Domains/Spheres.lean`); `cinv_d_mem` (`Mobius/Isometries.lean`); `moeb`
(`Cusps/Completable.lean`, the Möbius action on `V_n ∪ {∞}`, `none = ∞`).

## Conventions

As in `Algorithms/L5750.lean`: `C_n = C p`, `ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `g(x)` is
`act g x`, `|cx + d|² = Nval c d x`, and `g^{-1}` is any `h` with `h g = 1` (necessarily
`h = Adj(g)`). For `g = (a b; c d)`:

* `B_g = bubble g = {|cx + d| = 1}`, `B_g^+ = bubbleIn g = {|cx + d| < 1}` (inside),
  `B_g^- = bubbleOut g = {|cx + d| > 1}` (outside), `B̄_g^+ = closedIn g = {|cx + d| ≤ 1}`,
  `B̄_g^- = closedOut g = {|cx + d| ≥ 1}`, all inside `ℋ^{n+1}`.
* `center g = -c^{-1}d` (L5706: `B_g = B(-c^{-1}d)`); `bubble_eq_sphere` shows that for
  `c ≠ 0` this is the Euclidean centre of `B_g`, whose radius is `1/|c|`.
* `g(∞) = moeb (Q p) g none = a c^{-1}` (`def:moebius`).

## Divergences

* `B_g^+` is read as the open inside `{|cx + d| < 1}`. The text says "the interior of the sphere
  including the boundary", but then `g(B_g^-) = B_{g^{-1}}^+` would be false for `c ≠ 0`:
  `g` maps the sphere `B_g` onto `B_{g^{-1}}` (third conjunct), and `B_g` is disjoint from the
  exterior `B_g^-`. The printed proof ("and hence `g(B_g^-) = B_{g^{-1}}^+`", L5744) derives it
  from `g(B̄_g^+) = B̄_{g^{-1}}^-` and `g(B_g) = B_{g^{-1}}` by removing the spheres, which gives
  the open reading. The closed statement is also proved (second conjunct).
* The sets live in `ℋ^{n+1}`, not in the Satake compactification `ℋ^{n+1,Sat}` of L5706; the
  boundary points are not modelled.
* `g` is any element of `SL_2(C_n)` (`IsSL2`), not only of `SL_2(O)`.
* The centre statements carry the hypothesis `c ≠ 0`: for `c = 0`, `B_g = ℋ^{n+1}` has no centre
  and `g^{-1}(∞) = ∞`. The manuscript tacitly assumes `c ≠ 0` (radius `1/|c|`).
* Proof route. The printed proof expands `|-μ(ax + b)(cx + d)^{-1} + λ|` entrywise. Here the
  identity `|c'g(x) + d'| |cx + d| = 1` (`nval_mul_eq_one`, from the height formula
  `g(x)_n = x_n / |cx + d|²`) gives all three image statements at once (`image_nval`). The centre
  statements use the `(1,0)` entries of `g g^{-1} = 1` and `g^{-1} g = 1`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Algorithms.L5750 CliffAuto.Cusps

noncomputable section

namespace CliffAuto.Algorithms.L5712

variable {p : ℕ}

attribute [local instance] normedRingC normedAlgebraC

/-! ### The regions `B_g^±`, `B̄_g^±` and the centre -/

/-- `B_g^+`: the open inside of `B_g`, `{x ∈ ℋ^{n+1} : |cx + d| < 1}`. -/
def bubbleIn (g : Matrix (Fin 2) (Fin 2) (C p)) : Set (E (p + 1)) :=
  {x | 0 < ht x ∧ Nval (g 1 0) (g 1 1) x < 1}

/-- `B_g^-`: the open outside of `B_g`, `{x ∈ ℋ^{n+1} : |cx + d| > 1}`. -/
def bubbleOut (g : Matrix (Fin 2) (Fin 2) (C p)) : Set (E (p + 1)) :=
  {x | 0 < ht x ∧ 1 < Nval (g 1 0) (g 1 1) x}

/-- `B̄_g^+ = {x ∈ ℋ^{n+1} : |cx + d| ≤ 1}` (L5709). -/
def closedIn (g : Matrix (Fin 2) (Fin 2) (C p)) : Set (E (p + 1)) :=
  {x | 0 < ht x ∧ Nval (g 1 0) (g 1 1) x ≤ 1}

/-- `B̄_g^- = {x ∈ ℋ^{n+1} : |cx + d| ≥ 1}` (L5709). -/
def closedOut (g : Matrix (Fin 2) (Fin 2) (C p)) : Set (E (p + 1)) :=
  {x | 0 < ht x ∧ 1 ≤ Nval (g 1 0) (g 1 1) x}

/-- The centre `-c^{-1}d ∈ V_n` of `B_g` (L5706). -/
def center (g : Matrix (Fin 2) (Fin 2) (C p)) : C p :=
  -(Ring.inverse (g 1 0) * g 1 1)

theorem isUnit_of_inMon {x : C p} (hx : InMon (Q p) x) (h0 : x ≠ 0) : IsUnit x := by
  rcases hx with rfl | ⟨u, -, rfl⟩
  · exact absurd rfl h0
  · exact u.isUnit

/-- For `c ≠ 0`: `|cx + d|² = |c|² |x - center g|²`, with `|x - p|` the Euclidean distance
`distBdry`. -/
theorem nval_eq_center {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsSL2 (Q p) g) (hc : g 1 0 ≠ 0)
    (x : E (p + 1)) :
    Nval (g 1 0) (g 1 1) x = normSq (ι := Fin p) (g 1 0) *
      distBdry (ι := Fin p) (zpart x) (ht x) (center g) ^ 2 := by
  have hcu := isUnit_of_inMon (hg.mon 1 0) hc
  have hV := CliffAuto.Mobius.Isometries.cinv_d_mem (isSL2_glg hg) hcu
  set w := zpart x - center g with hw
  have hwV : w ∈ Vec (Q p) := (Vec (Q p)).sub_mem (zpart_mem x) ((Vec (Q p)).neg_mem hV)
  have e : g 1 0 * zpart x + g 1 1 = g 1 0 * w := by
    rw [hw, center, sub_neg_eq_add, mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
  have hN : normSq (ι := Fin p) (g 1 0 * w) =
      normSq (ι := Fin p) (g 1 0) * normSq (ι := Fin p) w :=
    normSq_mul_vec (ι := Fin p) (inMon_isScalar (hg.mon 1 0)) hwV
  have hD : distBdry (ι := Fin p) (zpart x) (ht x) (center g) ^ 2 =
      normSq (ι := Fin p) w + ht x ^ 2 := by
    show Real.sqrt (normSq (ι := Fin p) w + ht x ^ 2) ^ 2 = _
    exact Real.sq_sqrt (add_nonneg (normSq_nonneg (ι := Fin p) _) (sq_nonneg _))
  rw [Nval, e, hN, hD]
  ring

/-- For `c ≠ 0`, `B_g` is the hemisphere of radius `1/|c|` about `center g = -c^{-1}d`
(L5706: `B_g = B_{1/|c|}(-c^{-1}d)`). -/
theorem bubble_eq_sphere {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsSL2 (Q p) g)
    (hc : g 1 0 ≠ 0) :
    bubble g = {x | 0 < ht x ∧ distBdry (ι := Fin p) (zpart x) (ht x) (center g) =
      1 / Real.sqrt (normSq (ι := Fin p) (g 1 0))} := by
  have hNpos : 0 < normSq (ι := Fin p) (g 1 0) := normSq_pos (ι := Fin p) hc
  have hs := Real.sqrt_pos.2 hNpos
  have hss := Real.sq_sqrt hNpos.le
  ext x
  simp only [bubble, Set.mem_ofPred_eq, nval_eq_center hg hc x]
  refine and_congr_right fun _ => ?_
  set D := distBdry (ι := Fin p) (zpart x) (ht x) (center g)
  set s := Real.sqrt (normSq (ι := Fin p) (g 1 0))
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  rw [← hss, eq_div_iff hs.ne']
  constructor
  · intro h
    have h' : (D * s) ^ 2 = 1 := by rw [mul_pow, mul_comm]; exact h
    exact (pow_eq_one_iff_of_nonneg (mul_nonneg hD0 hs.le) two_ne_zero).1 h'
  · intro h
    calc s ^ 2 * D ^ 2 = (D * s) ^ 2 := by ring
      _ = 1 := by rw [h]; ring

/-! ### Images under `g` -/

/-- The image of a level region of `|cx + d|` is a level region of `|c'y + d'|`, using
`|c'g(x) + d'| |cx + d| = 1`. -/
theorem image_nval {g h : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsSL2 (Q p) g)
    (hh : IsSL2 (Q p) h) (hhg : h * g = 1) (hgh : g * h = 1) (P P' : ℝ → Prop)
    (hPP : ∀ a b : ℝ, 0 < a → 0 < b → a * b = 1 → (P b ↔ P' a)) :
    act g '' {x | 0 < ht x ∧ P (Nval (g 1 0) (g 1 1) x)} =
      {y | 0 < ht y ∧ P' (Nval (h 1 0) (h 1 1) y)} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
    obtain ⟨-, -, hN, hpos⟩ := act_spec hg hx
    have h1 := nval_mul_eq_one hg hh hhg hx
    have hN' := (act_spec hh hpos).2.2.1
    exact ⟨hpos, (hPP _ _ hN' hN h1).1 hP⟩
  · rintro ⟨hy, hP'⟩
    obtain ⟨-, -, hN, hpos⟩ := act_spec hh hy
    have h1 := nval_mul_eq_one hh hg hgh hy
    have hN' := (act_spec hg hpos).2.2.1
    refine ⟨act h y, ⟨hpos, (hPP _ _ hN hN' ?_).2 hP'⟩, act_inv hg hh hgh hy⟩
    rw [mul_comm]; exact h1

theorem isCliffordStable_top : IsCliffordStable (Q p) (⊤ : Subring (C p)) := by
  refine ⟨?_, ?_⟩
  · rw [Subring.coe_top, Set.image_univ_of_surjective]
    exact Function.Involutive.surjective (transpose_transpose (Q p))
  · rw [Subring.coe_top, Set.image_univ_of_surjective]
    exact Function.Involutive.surjective (bar_bar (Q p))

/-- A left inverse of `g ∈ SL_2(C_n)` is a two-sided inverse in `SL_2(C_n)`. -/
theorem inv_facts {g h : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsSL2 (Q p) g) (hhg : h * g = 1) :
    IsSL2 (Q p) h ∧ g * h = 1 := by
  have hEq := eq_adj_of_mul_eq_one hg hhg
  refine ⟨?_, ?_⟩
  · rw [hEq]; exact (isSL2O_adj isCliffordStable_top ⟨hg, fun _ _ => trivial⟩).1
  · rw [hEq]; exact mul_adj_one (isSL2_glg hg) hg.det

/-- **`L5712-lemma`** (auto tex `cliff-revised-revision-01-auto.tex`, unlabelled lemma at
line 5712, §9 "Generators of `SL_2(O)` (theoretical)"):

> We have `g(B_g^-) = B_{g^{-1}}^+`. Moreover, `g^{-1}(∞)` is the center of `B_g` and `g(∞)` is
> the center of `B_{g^{-1}}`.

Here `g ∈ SL_2(C_n)`, `g^{-1}` is any `h` with `h g = 1`, `B_g^- = bubbleOut g` and
`B_{g^{-1}}^+ = bubbleIn h` (open outside and inside), `g(x) = act g x`, `g(∞) = moeb (Q p) g none`
and the centre of `B_g` is `center g = -c^{-1}d` (justified by `bubble_eq_sphere`). The second
and third conjuncts, `g(B̄_g^+) = B̄_{g^{-1}}^-` and `g(B_g) = B_{g^{-1}}`, are what the printed
proof establishes. The centre statements assume `c ≠ 0`. See the module docstring for the
conventions and divergences. -/
theorem L5712_lemma {g h : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsSL2 (Q p) g)
    (hhg : h * g = 1) :
    act g '' bubbleOut g = bubbleIn h ∧
      act g '' closedIn g = closedOut h ∧
      act g '' bubble g = bubble h ∧
      (g 1 0 ≠ 0 → moeb (Q p) h none = some (center g) ∧
        moeb (Q p) g none = some (center h)) := by
  obtain ⟨hh, hgh⟩ := inv_facts hg hhg
  refine ⟨image_nval hg hh hhg hgh (fun t => 1 < t) (fun t => t < 1) fun a b ha hb hab => ?_,
    image_nval hg hh hhg hgh (fun t => t ≤ 1) (fun t => 1 ≤ t) fun a b ha hb hab => ?_,
    image_nval hg hh hhg hgh (fun t => t = 1) (fun t => t = 1) fun a b ha hb hab => ?_,
    fun hc => ?_⟩
  · constructor <;> intro H <;> nlinarith
  · constructor <;> intro H <;> nlinarith
  · constructor <;> intro H
    · subst H; linarith
    · subst H; linarith
  · have hcu := isUnit_of_inMon (hg.mon 1 0) hc
    -- `h = Adj(g)`, so `h 1 0 = -c^*` is nonzero
    have hEq := eq_adj_of_mul_eq_one hg hhg
    have hh10 : h 1 0 ≠ 0 := by
      intro H
      rw [hEq] at H
      simp only [cliffordAdj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, neg_eq_zero] at H
      apply hc
      rw [← transpose_transpose (Q p) (g 1 0), H, map_zero]
    have hhu := isUnit_of_inMon (hh.mon 1 0) hh10
    -- the `(1,0)` entries of `g h = 1` and `h g = 1`
    have e1 : g 1 0 * h 0 0 + g 1 1 * h 1 0 = 0 := by
      have := congrFun (congrFun hgh 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have e2 : h 1 0 * g 0 0 + h 1 1 * g 1 0 = 0 := by
      have := congrFun (congrFun hhg 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    refine ⟨?_, ?_⟩
    · simp only [moeb, hh10, ite_false, center, Option.some.injEq]
      calc h 0 0 * Ring.inverse (h 1 0)
          = Ring.inverse (g 1 0) * (g 1 0 * h 0 0) * Ring.inverse (h 1 0) := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hcu, one_mul]
        _ = Ring.inverse (g 1 0) * -(g 1 1 * h 1 0) * Ring.inverse (h 1 0) := by
            rw [eq_neg_of_add_eq_zero_left e1]
        _ = -(Ring.inverse (g 1 0) * g 1 1) := by
            rw [mul_neg, neg_mul, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hhu, mul_one]
    · simp only [moeb, hc, ite_false, center, Option.some.injEq]
      calc g 0 0 * Ring.inverse (g 1 0)
          = Ring.inverse (h 1 0) * (h 1 0 * g 0 0) * Ring.inverse (g 1 0) := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hhu, one_mul]
        _ = Ring.inverse (h 1 0) * -(h 1 1 * g 1 0) * Ring.inverse (g 1 0) := by
            rw [eq_neg_of_add_eq_zero_left e2]
        _ = -(Ring.inverse (h 1 0) * h 1 1) := by
            rw [mul_neg, neg_mul, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hcu, mul_one]

end CliffAuto.Algorithms.L5712
