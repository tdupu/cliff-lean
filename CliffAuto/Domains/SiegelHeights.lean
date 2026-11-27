import CliffAuto.Domains.BubbleDomain

/-!
# `T:siegel-heights`: heights in a `Γ`-orbit are bounded and the bound is attained

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`T:siegel-heights` (L5101-5103, proof L5104-5120), in the setting of §7 (standing hypotheses
L4594-4597).

Main declarations: `heightSet` (the set `{γ(x)_n : γ ∈ Γ}`) and `siegel_heights`.

Auxiliary: `exists_min_row` (the positive definite form `(c, d) ↦ |cx + d|²` attains its minimum
on the right unimodular pairs), `nval_zero_one` (`|0·x + 1|² = 1`).

Reused from `CliffAuto.Domains.BubbleDomain`: `Nval`, `ht`, `zpart`, `RightUnimodular`,
`IsDiscrete`, `moebius_data` (the Magic Formula `γ(x)_n = x_n / |cx+d|²`, via
`CliffAuto.Mobius.MagicCor`), `data_row`, `row_of_sl2`, `row_facts`, `vec_injective`,
`normSq_le_add`, `normSq_mul_vec`, `rightUnimodular_zero_one`.

## Conventions

Those of `CliffAuto.Domains.BubbleDomain`: `C_n = C p` (`n = p + 1`), `x ∈ ℋ^{n+1}` is
`x : E (p + 1)` with `0 < ht x`, `γ ∈ Γ = PSL_2(O)` is represented by a matrix with
`IsSL2O (Q p) O γ` (`±γ` act identically, so the set of heights is the same), `γ(x)` is
`gmap (γ.map (incl p 1)) x` and `γ(x)_n` is `ht y` for the (unique, `vec_injective`) `y` with
`vec (p + 1) y = γ(x)`.

"`sup{γ(x)_n : γ ∈ Γ} < ∞` and the supremum is achieved" is
`BddAbove (heightSet O x) ∧ sSup (heightSet O x) ∈ heightSet O x`.

## Divergences

* Hypotheses on `O`. The section assumes `O` is a Clifford-stable order in
  `(-d_1,…,-d_{n-1} / ℚ) ⊂ CC_n`. Here `O` is any subring of `CC_n` which is *discrete*
  (`IsDiscrete`: `{z ∈ O : |z|² ≤ R}` is finite for every `R`), the formal content of the
  printed step "`O ⊂ CC_n` is a lattice". Discreteness of an order is not derived here (as in
  `BubbleDomain`). Clifford-stability is not needed.
* Proof route. As printed: `γ(x)_n = x_n |cx+d|^{-2}` and only finitely many right unimodular
  `(c, d) ∈ O²` have `|cx+d|² ≤ 1` (from `|cx+d|² = x_n²|c|² + |cz+d|²`, these have
  `|c|² ≤ x_n^{-2}` and `|d|² ≤ 2 + 2|c|²|z|²`); the bound `1` is the value at `(0,1)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains.BubbleDomain

noncomputable section

namespace CliffAuto.Domains.SiegelHeights

variable {p : ℕ}

/-- The heights `{γ(x)_n : γ ∈ Γ}` of the orbit of `x`. -/
def heightSet (O : Subring (C p)) (x : E (p + 1)) : Set ℝ :=
  {h | ∃ γ : Matrix (Fin 2) (Fin 2) (C p), IsSL2O (Q p) O γ ∧
    ∃ y : E (p + 1), vec (p + 1) y = gmap (γ.map (incl p 1)) x ∧ ht y = h}

theorem nval_zero_one (x : E (p + 1)) : Nval (0 : C p) 1 x = 1 := by
  have h1 : normSq (1 : Clf (sumSq (Fin p))) = 1 := by
    simpa using normSq_algebraMap (ι := Fin p) 1
  exact (nval_zero_aux (ι := Fin p) (ht x) (zpart x) 1).trans h1

/-- `|cx + d|²` attains its minimum over the right unimodular pairs `(c, d)`. -/
theorem exists_min_row {O : Subring (C p)} (hdisc : IsDiscrete O) (x : E (p + 1))
    (hx : 0 < ht x) :
    ∃ μ ν : C p, RightUnimodular O μ ν ∧
      ∀ μ' ν' : C p, RightUnimodular O μ' ν' → Nval μ ν x ≤ Nval μ' ν' x := by
  set ζ := ht x
  set M := {μ : C p | μ ∈ O ∧ normSq (ι := Fin p) μ ≤ 1 / ζ ^ 2}
  set V := {ν : C p | ν ∈ O ∧
    normSq (ι := Fin p) ν ≤ 2 + 2 * (1 / ζ ^ 2) * normSq (ι := Fin p) (zpart x)}
  set P := {w : C p × C p | RightUnimodular O w.1 w.2 ∧ Nval w.1 w.2 x ≤ 1}
  have hsub : P ⊆ M ×ˢ V := by
    rintro ⟨μ, ν⟩ ⟨h, hle⟩
    obtain ⟨-, -, hμO, hνO, hμS, -⟩ := row_facts h
    have hm0 := normSq_nonneg (ι := Fin p) μ
    have hw0 := normSq_nonneg (ι := Fin p) (μ * zpart x + ν)
    have hz0 := normSq_nonneg (ι := Fin p) (zpart x)
    have hN : ζ ^ 2 * normSq (ι := Fin p) μ + normSq (ι := Fin p) (μ * zpart x + ν) ≤ 1 := hle
    have hζ2 : 0 < ζ ^ 2 := by positivity
    have hμ : normSq (ι := Fin p) μ ≤ 1 / ζ ^ 2 := by
      rw [le_div_iff₀ hζ2]; nlinarith
    refine ⟨⟨hμO, hμ⟩, hνO, ?_⟩
    have h1 : normSq (ι := Fin p) ν ≤ 2 * normSq (ι := Fin p) (μ * zpart x + ν) +
        2 * normSq (ι := Fin p) (μ * zpart x) := normSq_le_add (ι := Fin p) _ _
    have h2 : normSq (ι := Fin p) (μ * zpart x) =
        normSq (ι := Fin p) μ * normSq (ι := Fin p) (zpart x) :=
      normSq_mul_vec (ι := Fin p) hμS (zpart_mem x)
    have h3 : normSq (ι := Fin p) μ * normSq (ι := Fin p) (zpart x) ≤
        1 / ζ ^ 2 * normSq (ι := Fin p) (zpart x) :=
      mul_le_mul_of_nonneg_right hμ hz0
    have h4 := mul_nonneg hζ2.le hm0
    show normSq (ι := Fin p) ν ≤ 2 + 2 * (1 / ζ ^ 2) * normSq (ι := Fin p) (zpart x)
    nlinarith
  have hP : P.Finite := ((hdisc _).prod (hdisc _)).subset hsub
  have h01 : ((0 : C p), (1 : C p)) ∈ P :=
    ⟨rightUnimodular_zero_one O, (nval_zero_one x).le⟩
  obtain ⟨w, hwP, hwmin⟩ :=
    hP.toFinset.exists_min_image (fun w => Nval w.1 w.2 x) ⟨_, hP.mem_toFinset.2 h01⟩
  rw [Set.Finite.mem_toFinset] at hwP
  refine ⟨w.1, w.2, hwP.1, fun μ' ν' h' => ?_⟩
  by_cases hle : Nval μ' ν' x ≤ 1
  · exact hwmin (μ', ν') (hP.mem_toFinset.2 ⟨h', hle⟩)
  · exact hwP.2.trans (le_of_lt (not_le.1 hle))

/-- **`T:siegel-heights`** (Bounded Heights; auto tex `cliff-revised-revision-01-auto.tex`,
label `T:siegel-heights`, line 5101):

> For every `x ∈ ℋ^{n+1}` we have `sup{γ(x)_n : γ ∈ Γ} < ∞`, and the supremum is achieved.

Conventions as in the module docstring: `Γ = PSL_2(O)` is represented by the matrices of
`SL_2(O)` (`IsSL2O`), `x ∈ ℋ^{n+1}` is `x : E (p + 1)` with `0 < ht x`. Divergence: `O` is any
discrete subring of `C_n` (`IsDiscrete`, which an order of the section is; not derived here) in
place of a Clifford-stable order. -/
theorem siegel_heights {O : Subring (C p)} (hdisc : IsDiscrete O) (x : E (p + 1))
    (hx : 0 < ht x) :
    BddAbove (heightSet O x) ∧ sSup (heightSet O x) ∈ heightSet O x := by
  obtain ⟨μ, ν, h, hmin⟩ := exists_min_row hdisc x hx
  obtain ⟨γ₀, hγ₀, hN0, ⟨y₀, hy₀, hyn₀⟩, -⟩ := data_row h x hx
  have hmem : ht y₀ ∈ heightSet O x := ⟨γ₀, hγ₀, y₀, hy₀, rfl⟩
  have hub : ∀ t ∈ heightSet O x, t ≤ ht y₀ := by
    rintro t ⟨γ, hγ, y, hy, rfl⟩
    obtain ⟨hN, ⟨y', hy', hyn⟩, -⟩ := moebius_data hγ.1 x hx
    have : y = y' := vec_injective _ (hy.trans hy'.symm)
    subst this
    rw [hyn, hyn₀]
    have hle := hmin _ _ (row_of_sl2 hγ)
    have : (Nval (γ 1 0) (γ 1 1) x)⁻¹ ≤ (Nval μ ν x)⁻¹ := inv_anti₀ hN0 hle
    exact mul_le_mul_of_nonneg_right this hx.le
  have hbdd : BddAbove (heightSet O x) := ⟨ht y₀, hub⟩
  refine ⟨hbdd, ?_⟩
  have : sSup (heightSet O x) = ht y₀ :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup hbdd hmem)
  rw [this]; exact hmem

end CliffAuto.Domains.SiegelHeights
