import CliffAuto.Mobius.Inverses

/-!
# `lem:poles`: the poles of a Möbius matrix

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`lem:poles`, line 3956 (§`sec:mobius`):

> If `x ∈ V_n` and `cx+d` is not invertible, then `g_n(x) = ∞`. In particular, if
> `g_n(∞) = ∞`, then `D_n = V_n`.

Here `g = (a b; c d) ∈ M₂(C_n)` is as in `def:moebius`, in the weakest sense fixed before
`lem:inverses` (`IsMoebiusMatrix`, from `CliffAuto/Mobius/Inverses.lean`), and `g_n` is the
induced homeomorphism of `S^n`.

Main results: `poles` (first sentence), `poles_of_infty` (second sentence).

The proof follows the tex. `lem:inverses` gives the second-row identity
`(a^* - c^* y)(cx + d) = Δ` for `x ∈ D_n`, `y = g_n(x)` (`row_identity`). If `x₀ ∉ D_n` had
`g_n(x₀) = y₀ ∈ V_n`, we approach `x₀` along the line from a point of `D_n` (on which only
finitely many points lie outside `D_n`, `finite_nonunit`), pass to the limit using the module
topology on `C_n` (`identity_closed`), and obtain a left inverse of `cx₀ + d`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.Poles

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses Filter Topology OnePoint

noncomputable section

variable {p : ℕ}

/-- The second row of `g₁ g (x; 1) = Δ (x; 1)`: for `x ∈ D_n` with `y = g_n(x)`,
`(a^* - c^* y)(cx + d) = Δ`. -/
theorem row_identity {a b c d X Y : C p} {Δ : ℝ} (hca : reverse c * a = reverse a * c)
    (hΔ : reverse a * d - reverse c * b = algebraMap ℝ (C p) Δ) (hX : IsUnit (c * X + d))
    (hY : Y = (a * X + b) * Ring.inverse (c * X + d)) :
    (reverse a - reverse c * Y) * (c * X + d) = algebraMap ℝ (C p) Δ := by
  have h1 : Y * (c * X + d) = a * X + b := by
    rw [hY, mul_assoc, Ring.inverse_mul_cancel _ hX, mul_one]
  rw [sub_mul, mul_assoc, h1, ← hΔ]
  calc reverse a * (c * X + d) - reverse c * (a * X + b)
      = (reverse a * c - reverse c * a) * X + (reverse a * d - reverse c * b) := by noncomm_ring
    _ = reverse a * d - reverse c * b := by rw [hca, sub_self, zero_mul, zero_add]

/-- The closedness step: the set where `(A - B y)(c x + d) = z` is closed in `V_n × V_n`
(for the module topology on `C_n`). Stated as: a limit of solutions is a solution. -/
theorem identity_closed {ι : Type*} {l : Filter ι} [l.NeBot] {A B c d z : C p}
    {xs ys : ι → E p} {x0 y0 : E p} (hx : Tendsto xs l (𝓝 x0)) (hy : Tendsto ys l (𝓝 y0))
    (h : ∀ᶠ i in l, (A - B * vec p (ys i)) * (c * vec p (xs i) + d) = z) :
    (A - B * vec p y0) * (c * vec p x0 + d) = z := by
  let _ : TopologicalSpace (C p) := moduleTopology ℝ (C p)
  have : IsModuleTopology ℝ (C p) := ⟨rfl⟩
  have : IsTopologicalRing (C p) := IsModuleTopology.isTopologicalRing ℝ (C p)
  have hvec : Continuous (vec p) := IsModuleTopology.continuous_of_linearMap (vec p)
  have hF : Continuous fun q : E p × E p => (A - B * vec p q.2) * (c * vec p q.1 + d) := by
    have h1 : Continuous fun q : E p × E p => vec p q.1 := hvec.comp continuous_fst
    have h2 : Continuous fun q : E p × E p => vec p q.2 := hvec.comp continuous_snd
    exact (continuous_const.sub (continuous_const.mul h2)).mul
      ((continuous_const.mul h1).add continuous_const)
  let e := (Module.finBasis ℝ (C p)).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hlim := (he.comp hF).continuousAt.tendsto.comp (hx.prodMk_nhds hy)
  have hconst : Tendsto (fun i => e ((A - B * vec p (ys i)) * (c * vec p (xs i) + d))) l
      (𝓝 (e z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi
    rw [hi]
  exact e.injective (tendsto_nhds_unique hlim hconst)

/-- **`lem:poles`**, first sentence (auto tex `cliff-revised-revision-01-auto.tex`, label
`lem:poles`, line 3956): if `x ∈ V_n` and `cx + d` is not invertible, then `g_n(x) = ∞`.

Conventions and divergences:
* Conventions as in `CliffAuto.Mobius.Inverses.inverses`: `C_n = C p` with `p = n - 1`,
  `V_n` parametrised by `E p` via `vec`, `S^n = OnePoint (E p)`, `x^* = reverse`.
* "`g` as in `def:moebius`" is `IsMoebiusMatrix p g` (the weakest sense stated before
  `lem:inverses`), and `g_n` is any homeomorphism `G` of `S^n` that agrees with
  `x ↦ (ax+b)(cx+d)^{-1}` on `D_n` (the `k = 0` clause of `IsMoebiusMatrix.homeo`). The tex
  speaks of *the* induced homeomorphism; the result is proved for every such `G`, which is
  at least as strong. -/
theorem poles {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g)
    (G : OnePoint (E p) ≃ₜ OnePoint (E p))
    (hG : ∀ x ∈ Dset p 0 (g 1 0) (g 1 1), ∃ y : E p, G x = y ∧
      vec (p + 0) y = (incl p 0 (g 0 0) * vec (p + 0) x + incl p 0 (g 0 1)) *
        Ring.inverse (incl p 0 (g 1 0) * vec (p + 0) x + incl p 0 (g 1 1)))
    (x0 : E p) (hx0 : ¬ IsUnit (g 1 0 * vec p x0 + g 1 1)) :
    G x0 = ∞ := by
  set a := g 0 0 with ha; set b := g 0 1 with hb; set c := g 1 0 with hc; set d := g 1 1 with hd
  have hG' : ∀ x : E p, IsUnit (c * vec p x + d) → ∃ y : E p, G x = y ∧
      vec p y = (a * vec p x + b) * Ring.inverse (c * vec p x + d) := fun x hx => hG x hx
  obtain ⟨Δ, hΔ0, -, -, hca, -, -, -, hΔ1, -⟩ := inverses_relations hg
  have hΔ : reverse a * d - reverse c * b = algebraMap ℝ (C p) Δ := by
    have := congrArg reverse hΔ1
    simpa only [map_sub, reverse.map_mul, reverse_reverse, reverse.commutes] using this
  -- Suppose `g_n(x₀) = y₀ ∈ V_n`.
  match hGx0 : G x0 with
  | ∞ => rfl
  | (y0 : E p) =>
  exfalso
  obtain ⟨x1, hx1⟩ := hg.nonempty
  change IsUnit (c * vec p x1 + d) at hx1
  -- The line `ℓ(s) = x₁ + s (x₀ - x₁)`, with `ℓ(1) = x₀`.
  set ℓ : ℝ → E p := fun s => x1 + s • (x0 - x1) with hℓ
  have hℓw : ∀ s, c * vec p (ℓ s) + d = (c * vec p x1 + d) + s • (c * vec p (x0 - x1)) := by
    intro s; simp only [hℓ, map_add, _root_.map_smul, mul_add, mul_smul_comm]; abel
  set S := {s : ℝ | ¬ IsUnit (c * vec p (ℓ s) + d)} with hS
  have hSfin : S.Finite := by
    have := finite_nonunit (z := c * vec p (x0 - x1)) hx1
    simpa only [hS, hℓw] using this
  have hSc : Sᶜ ∈ 𝓝[≠] (1 : ℝ) := by
    have hopen : IsOpen (S \ {1})ᶜ := (hSfin.subset Set.sdiff_subset).isClosed.isOpen_compl
    have h1 : (S \ {1})ᶜ ∈ 𝓝 (1 : ℝ) := hopen.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs1
    intro hsS
    exact hs ⟨hsS, hs1⟩
  -- Choose `Y s = g_n(ℓ s)` for `s ∉ S`.
  classical
  let Y : ℝ → E p := fun s =>
    if h : IsUnit (c * vec p (ℓ s) + d) then Classical.choose (hG' _ h) else y0
  have hY : ∀ s ∈ Sᶜ, G (ℓ s) = (Y s : OnePoint (E p)) ∧
      vec p (Y s) = (a * vec p (ℓ s) + b) * Ring.inverse (c * vec p (ℓ s) + d) := by
    intro s hs
    have hu : IsUnit (c * vec p (ℓ s) + d) := not_not.mp hs
    simp only [Y, hu, ↓reduceDIte]
    exact Classical.choose_spec (hG' _ hu)
  have hℓ1 : ℓ 1 = x0 := by simp [hℓ]
  have hℓlim : Tendsto ℓ (𝓝[≠] (1 : ℝ)) (𝓝 x0) := by
    have hc : Continuous ℓ := by fun_prop
    rw [← hℓ1]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hYlim : Tendsto Y (𝓝[≠] (1 : ℝ)) (𝓝 y0) := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff]
    have hGlim : Tendsto (fun s => G (ℓ s)) (𝓝[≠] (1 : ℝ)) (𝓝 (G x0)) :=
      G.continuous.continuousAt.tendsto.comp
        (OnePoint.continuous_coe.continuousAt.tendsto.comp hℓlim)
    rw [hGx0] at hGlim
    refine hGlim.congr' ?_
    filter_upwards [hSc] with s hs
    exact (hY s hs).1
  have hlimit := identity_closed (A := reverse a) (B := reverse c) (c := c) (d := d)
    (z := algebraMap ℝ (C p) Δ) hℓlim hYlim (by
      filter_upwards [hSc] with s hs
      exact row_identity hca hΔ (not_not.mp hs) (hY s hs).2)
  -- So `cx₀ + d` has a left inverse.
  have hleft : (Δ⁻¹ • (reverse a - reverse c * vec p y0)) * (c * vec p x0 + d) = 1 := by
    rw [smul_mul_assoc, hlimit, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hΔ0, map_one]
  exact hx0 ⟨⟨_, _, mul_eq_one_symm_of_finite (R := ℝ) hleft, hleft⟩, rfl⟩

/-- **`lem:poles`**, second sentence (auto tex line 3957): if `g_n(∞) = ∞`, then `D_n = V_n`.
Same conventions as `poles`. -/
theorem poles_of_infty {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g)
    (G : OnePoint (E p) ≃ₜ OnePoint (E p))
    (hG : ∀ x ∈ Dset p 0 (g 1 0) (g 1 1), ∃ y : E p, G x = y ∧
      vec (p + 0) y = (incl p 0 (g 0 0) * vec (p + 0) x + incl p 0 (g 0 1)) *
        Ring.inverse (incl p 0 (g 1 0) * vec (p + 0) x + incl p 0 (g 1 1)))
    (hinf : G ∞ = ∞) : Dset p 0 (g 1 0) (g 1 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_contra hx
  have h := poles hg G hG x hx
  rw [← hinf] at h
  exact OnePoint.coe_ne_infty x (G.injective h)

end
end CliffAuto.Mobius.Poles
