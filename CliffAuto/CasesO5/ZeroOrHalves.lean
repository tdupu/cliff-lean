import CliffAuto.Algorithms.DeepHole

/-!
# `prop:zero-or-halves`: the closed `Γ_∞`-domain of `𝒪_{5,!}` lies under `B(0)` or `B(σ_± / 2)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:zero-or-halves` (L7707-7713, proof L7715-7724), §`sec:c5-oddball`, with the hyperplane
description of the `Γ_∞` fundamental domain in `prop:fd-inf-oddball` (L7663-7673) and
`σ_± = 1 + i_1 + i_2 + i_3 ± i_4` (L7703-7705).

> Every point in the closure of the fundamental domain lies strictly under either the unit
> hemisphere or `B((1+i_1+i_2+i_3±i_4)/2, 1/2)`, except for the equivalent points
> `(1/2,1/2,1/2,0,±1/2)` and `(1/2,1/2,1/2,1/2,0)` which are on two or three of these.

Main declarations: `zero_or_halves` (the main statement), `exceptions_not_under` and
`exceptions_on` (the exceptional points are under none of the three hemispheres and lie on at
least two of them), and the coordinate core `zero_or_halves_coords`.

## Conventions

* `V_5 = Vec(CC_5)` in the coordinates `E 4 = ℝ × ℝ⁴` of `CliffAuto.Mobius.Inverses`:
  `x ↦ vec 4 x = x₀ + x₁ i₁ + ⋯ + x₄ i₄`; here `x₀ = x.1` and `x_{j+1} = x.2 j`. `|·|` is the
  Euclidean norm `eNorm` (`CliffAuto.Mobius.MagicCor`).
* The closure of the fundamental domain of `Γ_∞` (`closedFD`) is the closed region cut out by the
  hyperplanes of `prop:fd-inf-oddball` with `<`, `>` replaced by `≤`, `≥`:
  `x_i ≤ 1/2` (`0 ≤ i ≤ 4`), `x_i ≥ 0` (`0 ≤ i ≤ 3`), `x_4 ≥ -1/2`, `x_i ≥ x_{i+1}`
  (`0 ≤ i ≤ 2`), `x_2 ≥ x_4`, `x_2 ≥ -x_4`. As instructed, it is defined directly by these
  hyperplanes; `prop:fd-inf-oddball` itself (that this region is a fundamental domain) is not
  used or imported.
* `σ_+ / 2 = sigmaHalf true = (1/2, …, 1/2)` (this is `DeepHole.deepHole 4`) and
  `σ_- / 2 = sigmaHalf false = (1/2,1/2,1/2,1/2,-1/2)`; `vec_sigmaHalf` checks these are the printed
  elements `(1 + i_1 + i_2 + i_3 ± i_4)/2`.
* A point `x ∈ V_5` (on the boundary of `ℋ^6`) "lies strictly under" the hemisphere `B(c, ρ)` iff
  `|x - c| < ρ` (`StrictlyUnder`), i.e. the vertical geodesic over `x` meets `B(c, ρ)` at a
  positive height; "lies on" it iff `|x - c| = ρ` (`OnSphere`). The unit hemisphere is `B(0, 1)`.

## Divergences

* "Equivalent points" (that the three exceptions are `Γ`-equivalent) is descriptive and not
  formalized. "On two or three of these" is formalized as `exceptions_on`: each exception lies
  on `B(0,1)` and on at least one of `B(σ_± / 2, 1/2)` (the third on both), and
  `exceptions_not_under`: none is strictly under any of the three.
* Proof route as printed: by the symmetry `x_4 ↦ -x_4` (which preserves the region and swaps
  `σ_+` and `σ_-`) take `x_4 ≥ 0`; adding `|x|² ≥ 1` and `|x - σ_+ / 2|² ≥ 1/4` and using
  `(t - 1/2)² + t² ≤ 1/4` on `[0, 1/2]` (`DeepHole.pointwise`, the inequality of
  `lem:deephole`) forces every `x_i ∈ {0, 1/2}`; the "simple check" is a finite case split.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor

noncomputable section

namespace CliffAuto.CasesO5.ZeroOrHalves

/-! ### The data -/

/-- The closure of the `Γ_∞` fundamental domain for `𝒪_{5,!}`, by the hyperplanes of
`prop:fd-inf-oddball` (L7663-7673), with `x₀ = x.1`, `x_{j+1} = x.2 j`. -/
def closedFD : Set (E 4) :=
  {x | x.1 ≤ 1 / 2 ∧ x.2 0 ≤ 1 / 2 ∧ x.2 1 ≤ 1 / 2 ∧ x.2 2 ≤ 1 / 2 ∧ x.2 3 ≤ 1 / 2 ∧
    0 ≤ x.1 ∧ 0 ≤ x.2 0 ∧ 0 ≤ x.2 1 ∧ 0 ≤ x.2 2 ∧
    -1 / 2 ≤ x.2 3 ∧
    x.2 0 ≤ x.1 ∧ x.2 1 ≤ x.2 0 ∧ x.2 2 ≤ x.2 1 ∧
    x.2 3 ≤ x.2 1 ∧ -x.2 3 ≤ x.2 1}

/-- `σ_± / 2`: `sigmaHalf true = σ_+ / 2`, `sigmaHalf false = σ_- / 2`. -/
def sigmaHalf (s : Bool) : E 4 := (1 / 2, ![1 / 2, 1 / 2, 1 / 2, if s then 1 / 2 else -1 / 2])

/-- The four generators `i_1, …, i_4` of `CC_5`. -/
def gen (j : Fin 4) : C 4 := clfι (Q 4) (Pi.single j 1)

/-- `sigmaHalf s` is the printed element `(1 + i_1 + i_2 + i_3 ± i_4)/2`. -/
theorem vec_sigmaHalf (s : Bool) :
    vec 4 (sigmaHalf s) = (1 / 2 : ℝ) • (1 + gen 0 + gen 1 + gen 2 +
      (if s then gen 3 else -gen 3)) := by
  have hw : (sigmaHalf s).2 = (1 / 2 : ℝ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 +
      (if s then (1 : ℝ) else -1) • Pi.single (3 : Fin 4) (1 : ℝ)) := by
    funext i; fin_cases i <;> cases s <;> norm_num [sigmaHalf]
  rw [vec_apply, hw, map_smul, map_add, map_add, map_add, map_smul]
  simp only [gen, Algebra.algebraMap_eq_smul_one, sigmaHalf]
  cases s <;> simp [smul_add] <;> abel

/-- `σ_+ / 2` is the deep hole `(1 + i_1 + ⋯ + i_4)/2` of `lem:deephole`. -/
theorem sigmaHalf_true : sigmaHalf true = CliffAuto.Algorithms.DeepHole.deepHole 4 := by
  ext i
  · rfl
  · fin_cases i <;> simp [sigmaHalf, CliffAuto.Algorithms.DeepHole.deepHole]

/-- `x` lies strictly under the hemisphere `B(c, ρ)`. -/
def StrictlyUnder (x c : E 4) (ρ : ℝ) : Prop := eNorm (x - c) < ρ

/-- `x` lies on the hemisphere `B(c, ρ)` (on its boundary circle in `V_5`). -/
def OnSphere (x c : E 4) (ρ : ℝ) : Prop := eNorm (x - c) = ρ

/-- The three exceptional points `(1/2,1/2,1/2,0,±1/2)` and `(1/2,1/2,1/2,1/2,0)`. -/
def exceptions : Set (E 4) :=
  {(1 / 2, ![1 / 2, 1 / 2, 0, 1 / 2]), (1 / 2, ![1 / 2, 1 / 2, 0, -1 / 2]),
    (1 / 2, ![1 / 2, 1 / 2, 1 / 2, 0])}

/-! ### The coordinate core -/

/-- Half of the proof: with `x_4 ≥ 0`, both `|x|² ≥ 1` and `|x - σ_+ / 2|² ≥ 1/4` force
`x` to be one of `(1/2,1/2,1/2,0,1/2)`, `(1/2,1/2,1/2,1/2,0)`. -/
theorem core_nonneg {a b c d e : ℝ}
    (ha1 : a ≤ 1 / 2) (hb1 : b ≤ 1 / 2) (hc1 : c ≤ 1 / 2) (hd1 : d ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hec : e ≤ c) (he0 : 0 ≤ e)
    (h0 : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)
    (hp : 1 / 4 ≤ (a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 + (c - 1 / 2) ^ 2 + (d - 1 / 2) ^ 2 +
      (e - 1 / 2) ^ 2) :
    (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 0 ∧ e = 1 / 2) ∨
    (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 0) := by
  open CliffAuto.Algorithms.DeepHole in
  have pa := pointwise (by linarith) ha1
  have pb := pointwise hb0 hb1
  have pc := pointwise (by linarith) hc1
  have pd := pointwise hd0 hd1
  have pe := pointwise he0 (by linarith)
  -- each pointwise inequality is an equality, so each coordinate is `0` or `1/2`
  have two : ∀ t : ℝ, (t - 1 / 2) ^ 2 + t ^ 2 = 1 / 4 → t = 0 ∨ t = 1 / 2 := by
    intro t ht
    have : t * (2 * t - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have ea := two a (by linarith)
  have eb := two b (by linarith)
  have ec := two c (by linarith)
  have ed := two d (by linarith)
  have ee := two e (by linarith)
  rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ec with rfl | rfl <;>
    rcases ed with rfl | rfl <;> rcases ee with rfl | rfl <;> norm_num at *

/-- `prop:zero-or-halves` in plain coordinates `(a, b, c, d, e) = (x₀, …, x₄)`. -/
theorem zero_or_halves_coords {a b c d e : ℝ}
    (ha1 : a ≤ 1 / 2) (hb1 : b ≤ 1 / 2) (hc1 : c ≤ 1 / 2) (hd1 : d ≤ 1 / 2) (_he1 : e ≤ 1 / 2)
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (_hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (he2 : -1 / 2 ≤ e)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hec : e ≤ c) (hec' : -e ≤ c)
    (hx : ¬ ((a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 0 ∧ e = 1 / 2) ∨
      (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 0 ∧ e = -1 / 2) ∨
      (a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 0))) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 < 1 ∨
    (a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 + (c - 1 / 2) ^ 2 + (d - 1 / 2) ^ 2 + (e - 1 / 2) ^ 2
      < 1 / 4 ∨
    (a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 + (c - 1 / 2) ^ 2 + (d - 1 / 2) ^ 2 + (e + 1 / 2) ^ 2
      < 1 / 4 := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h0, hp, hm⟩ := hcon
  rcases le_total 0 e with he | he
  · rcases core_nonneg ha1 hb1 hc1 hd1 hb0 hd0 hba hcb hdc hec he h0 hp with h | h
    · exact hx (Or.inl h)
    · exact hx (Or.inr (Or.inr h))
  · -- the symmetry `x_4 ↦ -x_4` swaps `σ_+` and `σ_-`
    have h0' : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + (-e) ^ 2 := by simpa using h0
    have hm' : 1 / 4 ≤ (a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 + (c - 1 / 2) ^ 2 + (d - 1 / 2) ^ 2 +
        (-e - 1 / 2) ^ 2 := by nlinarith
    rcases core_nonneg ha1 hb1 hc1 hd1 hb0 hd0 hba hcb hdc hec' (by linarith) h0' hm' with
      h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact hx (Or.inr (Or.inl ⟨h1, h2, h3, h4, by linarith⟩))
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact hx (Or.inr (Or.inr ⟨h1, h2, h3, h4, by linarith⟩))

/-! ### Translation to `V_5` -/

theorem eNorm_sq (y : E 4) :
    eNorm y ^ 2 = y.1 ^ 2 + y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2 + y.2 3 ^ 2 := by
  have hnn : 0 ≤ y.1 ^ 2 + Q 4 y.2 := by
    rw [Q_apply]; exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [eNorm, Real.sq_sqrt hnn, Q_apply, Fin.sum_univ_four]; ring

theorem eNorm_lt_iff {y : E 4} {ρ : ℝ} (hρ : 0 < ρ) :
    eNorm y < ρ ↔ y.1 ^ 2 + y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2 + y.2 3 ^ 2 < ρ ^ 2 := by
  rw [← eNorm_sq]
  exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) hρ.le two_ne_zero).symm

/-- **`prop:zero-or-halves`** (`cliff-revised-revision-01-auto.tex`, L7707-7713). Every point
`x` in the closure `closedFD` of the `Γ_∞` fundamental domain of `𝒪_{5,!}` (hyperplanes of
`prop:fd-inf-oddball`, L7663-7673) lies strictly under the unit hemisphere `B(0, 1)` or under
`B(σ_± / 2, 1/2)`, unless `x` is one of the three exceptional points `(1/2,1/2,1/2,0,±1/2)`,
`(1/2,1/2,1/2,1/2,0)`.

Divergences (see the module docstring): "lies strictly under `B(c, ρ)`" is `|x - c| < ρ` for
`x ∈ V_5`; the closure is the region given by the closed hyperplanes of `prop:fd-inf-oddball`
(taken as stated, not proved here); "equivalent" is not formalized; "on two or three of these"
is `exceptions_on`. -/
theorem zero_or_halves {x : E 4} (hx : x ∈ closedFD) (hxe : x ∉ exceptions) :
    StrictlyUnder x 0 1 ∨ StrictlyUnder x (sigmaHalf true) (1 / 2) ∨
      StrictlyUnder x (sigmaHalf false) (1 / 2) := by
  obtain ⟨x0, x2⟩ := x
  obtain ⟨ha1, hb1, hc1, hd1, he1, ha0, hb0, hc0, hd0, he2, hba, hcb, hdc, hec, hec'⟩ := hx
  simp only [StrictlyUnder, eNorm_lt_iff one_pos, eNorm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  have key := zero_or_halves_coords ha1 hb1 hc1 hd1 he1 ha0 hb0 hc0 hd0 he2 hba hcb hdc hec hec'
    (by
      rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩) <;>
      · apply hxe
        simp only at h1 h2 h3 h4 h5
        subst h1
        have hx2 : x2 = ![x2 0, x2 1, x2 2, x2 3] := by
          ext i; fin_cases i <;> rfl
        rw [hx2, h2, h3, h4, h5]
        simp [exceptions])
  simp only [sigmaHalf, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ite_true, Bool.false_eq_true,
    ite_false]
  norm_num
  rcases key with h | h | h
  · left; linarith
  · right; left; nlinarith
  · right; right; nlinarith

/-- The exceptional points lie in the closed domain and are strictly under none of the three
hemispheres. -/
theorem exceptions_not_under {x : E 4} (hx : x ∈ exceptions) :
    x ∈ closedFD ∧ ¬ StrictlyUnder x 0 1 ∧ ¬ StrictlyUnder x (sigmaHalf true) (1 / 2) ∧
      ¬ StrictlyUnder x (sigmaHalf false) (1 / 2) := by
  simp only [StrictlyUnder, eNorm_lt_iff one_pos, eNorm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [exceptions, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp [closedFD, sigmaHalf] <;> norm_num

/-- "Which are on two or three of these": each exceptional point lies on the unit hemisphere
and on `B(σ_+ / 2, 1/2)` or `B(σ_- / 2, 1/2)`; `(1/2,1/2,1/2,1/2,0)` lies on all three. -/
theorem exceptions_on :
    (OnSphere (1 / 2, ![1 / 2, 1 / 2, 0, 1 / 2]) 0 1 ∧
      OnSphere (1 / 2, ![1 / 2, 1 / 2, 0, 1 / 2]) (sigmaHalf true) (1 / 2)) ∧
    (OnSphere (1 / 2, ![1 / 2, 1 / 2, 0, -1 / 2]) 0 1 ∧
      OnSphere (1 / 2, ![1 / 2, 1 / 2, 0, -1 / 2]) (sigmaHalf false) (1 / 2)) ∧
    (OnSphere (1 / 2, ![1 / 2, 1 / 2, 1 / 2, 0]) 0 1 ∧
      OnSphere (1 / 2, ![1 / 2, 1 / 2, 1 / 2, 0]) (sigmaHalf true) (1 / 2) ∧
      OnSphere (1 / 2, ![1 / 2, 1 / 2, 1 / 2, 0]) (sigmaHalf false) (1 / 2)) := by
  have h : ∀ (y : E 4) (ρ : ℝ), 0 ≤ ρ →
      y.1 ^ 2 + y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2 + y.2 3 ^ 2 = ρ ^ 2 → eNorm y = ρ := by
    intro y ρ hρ hy
    rw [← eNorm_sq] at hy
    exact (pow_left_inj₀ (Real.sqrt_nonneg _) hρ two_ne_zero).mp hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (apply h _ _ (by norm_num); norm_num [sigmaHalf])

end CliffAuto.CasesO5.ZeroOrHalves

