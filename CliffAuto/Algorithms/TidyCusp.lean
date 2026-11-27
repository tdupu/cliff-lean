import CliffAuto.Mobius.MagicCor
import CliffAuto.Clifford.Norms

/-!
# `prop:cross-tidy-cusp`: the matrix `M_s` of a tidy cusp crosses its hemisphere

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:cross-tidy-cusp`, line 5854 (§`sec:tidy`), with `def:tidy` (line 5819) and
`def:ms-tidy` (line 5841).

Main results: `cross_tidy_cusp` (the proposition), `Ms_eq` (both cases of `def:ms-tidy` are
`M_s = (-ε λ̄, ε c; μ, -λ)`), `Ms_factor` (the factorisation used in the tex proof),
`tidy_dual` (`s^∨` is tidy, with the same `c` and `ε`), and the explicit formula `Ms_act` for
`M_s(P)` at every point `P ≠ s` of `V_{n+1}`.

`cor:tidy-cusp` (line 5885) is NOT formalized here: it speaks of the fundamental domain `D`, its
facets `F` and the copy `D_F` of `D` across `F`, and its proof uses "the second lemma of this
section" (`lem:side-pairing` in revision 02) (`B_g` carries a side of `\overline{B}` ⇒ so does `B_{g^{-1}}`); none of these
(polyhedral fundamental domain, facets, copies across facets, that lemma) exists in `CliffAuto`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Algorithms.TidyCusp

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor

noncomputable section

variable {p : ℕ}

/-! ### Coordinates -/

/-- The squared Euclidean norm `|y|² = y₀² + ⋯ + y_p²` of `y ∈ V_n`. -/
def normSq (y : E p) : ℝ := y.1 ^ 2 + Q p y.2

/-- Clifford conjugation on coordinates of Clifford vectors: `x₀ + x' ↦ x₀ - x'`. On `V_{n+1}` it
changes the sign of the final coordinate, as in the statement of `prop:cross-tidy-cusp`. -/
def conjE (y : E p) : E p := (y.1, -y.2)

/-- The height `x_n` of `x ∈ V_{n+1}`. -/
def height (y : E (p + 1)) : ℝ := y.2 (Fin.last p)

theorem vec_conjE (y : E p) : vec p (conjE y) = bar (Q p) (vec p y) := by
  rw [vec_apply, vec_apply, bar_vec, conjE, map_neg, sub_eq_add_neg]

theorem normSq_conjE (y : E p) : normSq (conjE y) = normSq y := by
  simp [normSq, conjE, QuadraticMap.map_neg]

theorem normSq_smul (a : ℝ) (y : E p) : normSq (a • y) = a ^ 2 * normSq y := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, QuadraticMap.map_smul, smul_eq_mul]
  ring

theorem normSq_neg (y : E p) : normSq (-y) = normSq y := by
  simpa using normSq_smul (-1) y

theorem normSq_nonneg (y : E p) : 0 ≤ normSq y :=
  add_nonneg (sq_nonneg _) (by rw [Q_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem normSq_stepE (y : E p) : normSq (stepE p y) = normSq y := by
  simp [normSq, stepE, snocL_apply, Q_apply, Fin.sum_univ_castSucc]

theorem height_stepE (y : E p) : height (stepE p y) = 0 := by
  simp [height, stepE, snocL_apply]

theorem height_conjE (y : E (p + 1)) : height (conjE y) = -height y := by
  simp [height, conjE]

theorem height_sub (x y : E (p + 1)) : height (x - y) = height x - height y := by
  simp [height]

theorem height_smul (a : ℝ) (x : E (p + 1)) : height (a • x) = a * height x := by
  simp [height]

theorem stepE_conjE (y : E p) : stepE p (conjE y) = conjE (stepE p y) := by
  ext i
  · rfl
  · simp only [stepE, conjE, LinearMap.prodMap_apply, map_neg]

theorem conjE_sub (x y : E p) : conjE (x - y) = conjE x - conjE y := by
  ext <;> simp [conjE, sub_eq_add_neg, add_comm]

theorem conjE_neg (y : E p) : conjE (-y) = -conjE y := by ext <;> simp [conjE]

theorem conjE_conjE (y : E p) : conjE (conjE y) = y := by simp [conjE]

theorem conjE_smul (a : ℝ) (y : E p) : conjE (a • y) = a • conjE y := by
  ext <;> simp [conjE]

/-- A height `t ≠ 0` forces `|y|² > 0`. -/
theorem normSq_pos_of_height {y : E (p + 1)} (h : height y ≠ 0) : 0 < normSq y := by
  have : 0 < Q (p + 1) y.2 := by
    rw [Q_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => y.2 i * y.2 i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ (Fin.last p)))
    exact mul_self_pos.2 h
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) this

/-- For a nonzero Clifford vector `X`, `(μ X)^{-1} = (μ |X|²)^{-1} X̄`. -/
theorem inverse_smul_vec {X : E p} {μ : ℝ} (hμ : μ ≠ 0) (hX : normSq X ≠ 0) :
    Ring.inverse (μ • vec p X) = (μ * normSq X)⁻¹ • bar (Q p) (vec p X) := by
  have h1 : vec p X * bar (Q p) (vec p X) = algebraMap ℝ (C p) (normSq X) := nrd_vec_E X
  have h2 : bar (Q p) (vec p X) * vec p X = algebraMap ℝ (C p) (normSq X) := by
    have := nrd_vec_E (conjE X)
    simp only [nrd, vec_conjE, bar_bar] at this
    rw [this, ← normSq_conjE X]; rfl
  have e1 : μ • vec p X * ((μ * normSq X)⁻¹ • bar (Q p) (vec p X)) = 1 := by
    rw [smul_mul_smul_comm, h1, Algebra.smul_def, ← map_mul,
      show μ * (μ * normSq X)⁻¹ * normSq X = 1 by field_simp, map_one]
  have e2 : (μ * normSq X)⁻¹ • bar (Q p) (vec p X) * (μ • vec p X) = 1 := by
    rw [smul_mul_smul_comm, h2, Algebra.smul_def, ← map_mul,
      show (μ * normSq X)⁻¹ * μ * normSq X = 1 by field_simp, map_one]
  exact (Ring.inverse_unit (⟨_, _, e1, e2⟩ : (C p)ˣ))

theorem barvec_mul_vec (y : E p) :
    bar (Q p) (vec p y) * vec p y = algebraMap ℝ (C p) (normSq y) := by
  have := nrd_vec_E (conjE y)
  simp only [nrd, vec_conjE, bar_bar] at this
  rw [this, ← normSq_conjE y]; rfl

/-! ### Tidy cusps (`def:tidy`, `def:ms-tidy`) -/

/-- The data of `def:tidy`: `λ ∈ V_n`, `μ ≠ 0`, `c`, `ε ∈ {±1}` with `λ̄λ - cμ = ε`. -/
structure Tidy (p : ℕ) where
  lam : E p
  μ : ℝ
  c : ℝ
  ε : ℝ
  hμ : μ ≠ 0
  hε : ε = 1 ∨ ε = -1
  htidy : normSq lam - c * μ = ε

namespace Tidy

variable (T : Tidy p)

theorem ε_sq : T.ε * T.ε = 1 := by rcases T.hε with h | h <;> rw [h] <;> norm_num

theorem hc : T.ε * T.c = (T.ε * normSq T.lam - 1) * T.μ⁻¹ := by
  have h := T.htidy
  have h2 := T.ε_sq
  have hμ := T.hμ
  field_simp
  linear_combination (-T.ε) * h - h2

/-- The cusp `s = λ μ^{-1}`. -/
def s : E p := T.μ⁻¹ • T.lam

/-- The dual cusp `s^∨ = -ε λ̄ μ^{-1}` (`def:ms-tidy`). -/
def sVee : E p := T.μ⁻¹ • ((-T.ε) • conjE T.lam)

/-- The matrix `M_s` of `def:ms-tidy`, with its two cases. -/
def Ms : Matrix (Fin 2) (Fin 2) (C p) := by
  classical
  exact if T.ε = 1 then
    !![-bar (Q p) (vec p T.lam), algebraMap ℝ (C p) T.c; algebraMap ℝ (C p) T.μ, -vec p T.lam]
  else
    !![bar (Q p) (vec p T.lam), -algebraMap ℝ (C p) T.c; algebraMap ℝ (C p) T.μ, -vec p T.lam]

/-- Both cases of `def:ms-tidy`: `M_s = (-ε λ̄, ε c; μ, -λ)`. -/
theorem Ms_eq : T.Ms = !![(-T.ε) • bar (Q p) (vec p T.lam), algebraMap ℝ (C p) (T.ε * T.c);
    algebraMap ℝ (C p) T.μ, -vec p T.lam] := by
  unfold Ms
  rcases T.hε with h | h <;> norm_num [h]

/-- `s^∨` is tidy: `s^∨ = λ^∨ μ^{-1}` with `λ^∨ = -ε λ̄` and `\overline{λ^∨} λ^∨ - c μ = ε`
(the claim "it is also tidy" of `def:ms-tidy`, with the same `c` and `ε`). -/
theorem tidy_dual : T.sVee = T.μ⁻¹ • ((-T.ε) • conjE T.lam) ∧
    normSq ((-T.ε) • conjE T.lam) - T.c * T.μ = T.ε := by
  refine ⟨rfl, ?_⟩
  rw [normSq_smul, normSq_conjE, neg_sq, sq, T.ε_sq, one_mul, T.htidy]

/-- The factorisation in the proof of `prop:cross-tidy-cusp`:
`M_s = (1, s^∨; 0, 1)(0, -μ^{-1}; μ, 0)(1, -λμ^{-1}; 0, 1)`. -/
theorem Ms_factor : T.Ms =
    !![1, vec p T.sVee; 0, 1] * !![0, -algebraMap ℝ (C p) T.μ⁻¹; algebraMap ℝ (C p) T.μ, 0] *
      !![1, -vec p T.s; 0, 1] := by
  have hN := barvec_mul_vec T.lam
  rw [Algebra.algebraMap_eq_smul_one] at hN
  have hc := T.hc
  have hμ := T.hμ
  rw [Ms_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sVee, s, map_smul, vec_conjE,
      Algebra.algebraMap_eq_smul_one, smul_smul, hN, hc]
  all_goals (match_scalars; field_simp; try ring)

/-- The hyperbolic space `ℋ^{n+1} = {x ∈ V_{n+1} : x_n > 0}`. -/
def Hyp (p : ℕ) : Set (E (p + 1)) := {P | 0 < height P}

/-- The hemisphere `H_s` with centre `s ∈ V_n` and radius `r`, inside `ℋ^{n+1}`. -/
def hemi (s : E p) (r : ℝ) : Set (E (p + 1)) := {P | P ∈ Hyp p ∧ normSq (P - stepE p s) = r ^ 2}
/-- The interior of the hemisphere `H_s`. -/
def hemiIn (s : E p) (r : ℝ) : Set (E (p + 1)) := {P | P ∈ Hyp p ∧ normSq (P - stepE p s) < r ^ 2}
/-- The exterior of the hemisphere `H_s`. -/
def hemiOut (s : E p) (r : ℝ) : Set (E (p + 1)) := {P | P ∈ Hyp p ∧ r ^ 2 < normSq (P - stepE p s)}

/-- The action of `M_s ∈ M₂(C_n)` on `V_{n+1}`: `P ↦ (aP + b)(cP + d)^{-1}` in `C_{n+1}`. -/
def act (P : E (p + 1)) : C (p + 1) := gmap (T.Ms.map (step p)) P

/-- `P^∨ = s^∨ - \overline{(P - s)}`. -/
def dualPt (P : E (p + 1)) : E (p + 1) := stepE p T.sVee - conjE (P - stepE p T.s)

/-- The value of `M_s` at any `P ∈ V_{n+1}` with `P ≠ s`:
`M_s(P) = s^∨ - (μ² |P - s|²)^{-1} \overline{(P - s)}`. -/
theorem Ms_act (P : E (p + 1)) (hP : normSq (P - stepE p T.s) ≠ 0) :
    T.act P = vec (p + 1) (stepE p T.sVee -
      (T.μ ^ 2 * normSq (P - stepE p T.s))⁻¹ • conjE (P - stepE p T.s)) := by
  set X := P - stepE p T.s with hXdef
  have hμ := T.hμ
  have hP' : P = X + T.μ⁻¹ • stepE p T.lam := by rw [hXdef, s, map_smul]; abel
  have hvP : vec (p + 1) P = vec (p + 1) X + T.μ⁻¹ • vec (p + 1) (stepE p T.lam) := by
    rw [hP', map_add, map_smul]
  have hL : step p (vec p T.lam) = vec (p + 1) (stepE p T.lam) := step_vec _
  have hLb : step p (bar (Q p) (vec p T.lam)) = bar (Q (p + 1)) (vec (p + 1) (stepE p T.lam)) := by
    rw [step_bar, hL]
  have hN : bar (Q (p + 1)) (vec (p + 1) (stepE p T.lam)) * vec (p + 1) (stepE p T.lam) =
      normSq T.lam • 1 := by
    rw [barvec_mul_vec, normSq_stepE, Algebra.algebraMap_eq_smul_one]
  have hXX : vec (p + 1) X * bar (Q (p + 1)) (vec (p + 1) X) = normSq X • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact nrd_vec_E X
  have hden : step p (T.Ms 1 0) * vec (p + 1) P + step p (T.Ms 1 1) = T.μ • vec (p + 1) X := by
    rw [Ms_eq]
    change step p (algebraMap ℝ (C p) T.μ) * _ + step p (-vec p T.lam) = _
    rw [hvP, AlgHom.commutes, map_neg, hL, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    abel
  have hnum : step p (T.Ms 0 0) * vec (p + 1) P + step p (T.Ms 0 1) =
      (-T.ε) • (bar (Q (p + 1)) (vec (p + 1) (stepE p T.lam)) * vec (p + 1) X) -
        T.μ⁻¹ • (1 : C (p + 1)) := by
    rw [Ms_eq]
    change step p ((-T.ε) • bar (Q p) (vec p T.lam)) * _ +
      step p (algebraMap ℝ (C p) (T.ε * T.c)) = _
    rw [hvP, map_smul, hLb, AlgHom.commutes, T.hc, mul_add, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hN, Algebra.algebraMap_eq_smul_one]
    match_scalars <;> ring
  unfold act gmap
  simp only [Matrix.map_apply]
  have hR : ∀ k : ℝ, vec (p + 1) (stepE p T.sVee - k • conjE X) =
      (T.μ⁻¹ * -T.ε) • bar (Q (p + 1)) (vec (p + 1) (stepE p T.lam)) -
        k • bar (Q (p + 1)) (vec (p + 1) X) := by
    intro k
    simp only [map_sub, map_smul, sVee, stepE_conjE, vec_conjE, smul_smul]
  rw [hnum, hden, inverse_smul_vec hμ hP, hR]
  simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hXX, one_mul, mul_one, smul_smul]
  match_scalars <;> field_simp

/-- **`prop:cross-tidy-cusp`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`prop:cross-tidy-cusp`, line 5854):

> With notation as above, the matrix `M_s` takes `H_s` to `H_{s^∨}` and takes the interior of
> one hemisphere to the exterior of the other. More precisely, if `P` is a point on `H_s`, let
> `P^∨ = s^∨ - \overline{(P - s)}` (where we have extended `\bar{·}` to `ℋ` by letting it change
> the sign of the final coordinate, so that `P^∨` has the same height as `P`); then
> `M_s(P) = P^∨`.

Notation (`def:tidy`, line 5819; `def:ms-tidy`, line 5841): a tidy cusp `s = λμ^{-1}` is
`T : Tidy p` (`λ`, `μ`, `c`, `ε` with `λ̄λ - cμ = ε`, `ε = ±1`); `s^∨ = -ε λ̄ μ^{-1}`;
`H_s` has centre `s` and radius `1/|μ|`; `M_s` is the matrix of `def:ms-tidy` (both cases).
Points of `ℋ^{n+1} ⊂ V_{n+1}` are coordinates `P : E (p + 1)` (`n = p + 1`) with height
`P_n > 0`; `V_n ⊂ V_{n+1}` via `stepE`; the action is `P ↦ (aP + b)(cP + d)^{-1}` computed in
`C_{n+1}` (`MagicCor.gmap` of the entrywise image of `M_s` under `C_n ⊂ C_{n+1}`); the bar on
`V_{n+1}` is Clifford conjugation, which on coordinates is `conjE`.

Statement, in order: (1) for `P ∈ H_s`, `M_s(P) = P^∨`, `P^∨` has the height of `P`, and
`P^∨ ∈ H_{s^∨}`; (2) every point of `H_{s^∨}` is `M_s(P)` for some `P ∈ H_s` (so `M_s` takes
`H_s` onto `H_{s^∨}`); (3) `M_s` takes the interior of `H_s` into the exterior of `H_{s^∨}`,
and (4) the exterior of `H_s` into the interior of `H_{s^∨}`.

Divergences:
* Generalisation: `λ` is any Clifford vector of `V_n` and `μ, c` are any reals with `μ ≠ 0`
  (the tex has `λ ∈ Vec(𝒪)` and `μ, c ∈ ℤ`; `rem:need-integers-for-sl2` notes the
  proposition is purely algebraic). The tex's `K = (-d_1, …, -d_n / ℚ)` is taken inside `C_n`
  through its embedding into `K ⊗ ℝ ≅ C_n`, so `λ̄λ` is the Euclidean norm `normSq λ`.
* `ε` is any element of `{±1}` with `λ̄λ - cμ = ε`; this includes the `ε` that `def:tidy`
  selects (`ε = 1` iff `λ̄λ ≡ 1 mod μ`), and agrees with it except when `μ ∣ 2`, where both
  signs satisfy the congruence.
* `μ ≠ 0` is assumed explicitly (implicit in `μ^{-1}` in the tex).
* The tex's opening sentence about (`E:conditions`) (that `M_s` acts on hyperbolic space) is
  replaced by the explicit formula `Ms_act`; the claim that `M_s` preserves `ℋ^{n+1}` is part of
  (1), (3) and (4). The statement (2) and the converse inclusion (4) are added. -/
theorem cross_tidy_cusp (T : Tidy p) :
    (∀ P ∈ hemi T.s (|T.μ|⁻¹), T.act P = vec (p + 1) (T.dualPt P) ∧
      height (T.dualPt P) = height P ∧ T.dualPt P ∈ hemi T.sVee (|T.μ|⁻¹)) ∧
    (∀ P' ∈ hemi T.sVee (|T.μ|⁻¹), ∃ P ∈ hemi T.s (|T.μ|⁻¹), T.act P = vec (p + 1) P') ∧
    (∀ P ∈ hemiIn T.s (|T.μ|⁻¹), ∃ P' ∈ hemiOut T.sVee (|T.μ|⁻¹), T.act P = vec (p + 1) P') ∧
    (∀ P ∈ hemiOut T.s (|T.μ|⁻¹), ∃ P' ∈ hemiIn T.sVee (|T.μ|⁻¹), T.act P = vec (p + 1) P') := by
  have hμ := T.hμ
  have hr : (|T.μ|⁻¹) ^ 2 = (T.μ ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
  have hμ2 : 0 < T.μ ^ 2 := by positivity
  -- general image point and its properties
  have key : ∀ P ∈ Hyp p, ∃ P', T.act P = vec (p + 1) P' ∧ 0 < height P' ∧
      normSq (P' - stepE p T.sVee) * (T.μ ^ 4 * normSq (P - stepE p T.s)) = 1 := by
    intro P hP
    have hX : 0 < normSq (P - stepE p T.s) := normSq_pos_of_height (by
      rw [height_sub, height_stepE, sub_zero]; exact hP.ne')
    refine ⟨_, T.Ms_act P hX.ne', ?_, ?_⟩
    · rw [height_sub, height_stepE, height_smul, height_conjE, height_sub, height_stepE, sub_zero]
      have : 0 < (T.μ ^ 2 * normSq (P - stepE p T.s))⁻¹ := by positivity
      nlinarith [hP.out]
    · rw [sub_sub_cancel_left, normSq_neg, normSq_smul, normSq_conjE]
      field_simp
  refine ⟨fun P hP => ?_, fun P' hP' => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · have hn := hP.2
    rw [hr] at hn
    have hact := T.Ms_act P (by rw [hn]; positivity)
    rw [hn, mul_inv_cancel₀ hμ2.ne', inv_one, one_smul] at hact
    have hh : height (T.dualPt P) = height P := by
      rw [dualPt, height_sub, height_stepE, height_conjE, height_sub, height_stepE]; ring
    refine ⟨hact, hh, ?_, ?_⟩
    · show 0 < height _; rw [hh]; exact hP.1
    · rw [dualPt, sub_sub_cancel_left, normSq_neg, normSq_conjE, hr, hn]
  · refine ⟨stepE p T.s - conjE (P' - stepE p T.sVee), ⟨?_, ?_⟩, ?_⟩
    · show 0 < height _
      rw [height_sub, height_stepE, height_conjE, height_sub, height_stepE]
      have h0 : 0 < height P' := hP'.1
      linarith
    · rw [sub_sub_cancel_left, normSq_neg, normSq_conjE]; exact hP'.2
    · have hn := hP'.2
      have hact := T.Ms_act (stepE p T.s - conjE (P' - stepE p T.sVee)) (by
        rw [sub_sub_cancel_left, normSq_neg, normSq_conjE, hn]; positivity)
      rw [sub_sub_cancel_left, normSq_neg, normSq_conjE, hn, hr, mul_inv_cancel₀ hμ2.ne',
        inv_one, one_smul] at hact
      simpa only [conjE_neg, conjE_conjE, sub_neg_eq_add, add_sub_cancel] using hact
  · obtain ⟨P', h1, h2, h3⟩ := key P hP.1
    refine ⟨P', ⟨h2, ?_⟩, h1⟩
    have hlt := hP.2
    rw [hr] at hlt ⊢
    have hX0 : 0 < normSq (P - stepE p T.s) := normSq_pos_of_height (by
      rw [height_sub, height_stepE, sub_zero]; exact hP.1.out.ne')
    have hb : 0 < T.μ ^ 4 * normSq (P - stepE p T.s) := by positivity
    rw [eq_inv_of_mul_eq_one_left h3]
    refine (inv_lt_inv₀ hμ2 hb).2 ?_
    have := mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < T.μ ^ 4)
    rwa [(by field_simp : T.μ ^ 4 * (T.μ ^ 2)⁻¹ = T.μ ^ 2)] at this
  · obtain ⟨P', h1, h2, h3⟩ := key P hP.1
    refine ⟨P', ⟨h2, ?_⟩, h1⟩
    have hgt := hP.2
    rw [hr] at hgt ⊢
    have hX0 : 0 < normSq (P - stepE p T.s) := normSq_pos_of_height (by
      rw [height_sub, height_stepE, sub_zero]; exact hP.1.out.ne')
    have hb : 0 < T.μ ^ 4 * normSq (P - stepE p T.s) := by positivity
    rw [eq_inv_of_mul_eq_one_left h3]
    refine (inv_lt_inv₀ hb hμ2).2 ?_
    have := mul_lt_mul_of_pos_left hgt (by positivity : (0:ℝ) < T.μ ^ 4)
    rwa [(by field_simp : T.μ ^ 4 * (T.μ ^ 2)⁻¹ = T.μ ^ 2)] at this

end Tidy

end
end CliffAuto.Algorithms.TidyCusp
