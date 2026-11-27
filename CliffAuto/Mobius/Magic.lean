import CliffAuto.Mobius.Inverses
import CliffAuto.Clifford.GLGroup

/-!
# `thm:magic`: Ahlfors's Magic Formula

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label `thm:magic`,
line 4033 (§`sec:mobius`):

> If `g = (a b; c d) ∈ GL₂(C_n)`, `m ≥ n`, and `x, y ∈ V_m` are such that `cx+d` and `cy+d` are
> invertible, then `g(x) - g(y)^* = Δ(g) (yc^* + d^*)^{-1} (x - y) (cx + d)^{-1}`.

Main result: `magic`. The algebraic core is `magic_core`, an identity in any ring.

The proof is the direct computation: write the left side as
`(yc^*+d^*)^{-1} [(yc^*+d^*)(ax+b) - (ya^*+b^*)(cx+d)] (cx+d)^{-1}` and expand the bracket with
the relations `c^*a = a^*c`, `d^*b = b^*d`, `d^*a - b^*c = a^*d - c^*b = Δ` coming from
`Adj(g) g = Δ I₂` (`glg_inv_spec`, the two-sidedness part of `lem:gl-is-group`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.Magic

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses

noncomputable section

/-- The algebraic core of the Magic Formula, in an arbitrary ring. `As, Bs, Cs, Ds` play the
role of `a^*, b^*, c^*, d^*`, and `v = YCs + Ds`, `w = CX + D` are units. -/
theorem magic_core {S : Type*} [Ring S] {A B C D As Bs Cs Ds X Y Δ : S}
    (hΔ : ∀ z : S, Δ * z = z * Δ)
    (h1 : Cs * A = As * C) (h2 : Ds * B = Bs * D) (h3 : Ds * A - Bs * C = Δ)
    (h4 : As * D - Cs * B = Δ) (v w : Sˣ) (hv : (v : S) = Y * Cs + Ds) (hw : (w : S) = C * X + D) :
    (A * X + B) * ↑w⁻¹ - ↑v⁻¹ * (Y * As + Bs) = Δ * ↑v⁻¹ * (X - Y) * ↑w⁻¹ := by
  have key : (v : S) * (A * X + B) - (Y * As + Bs) * w = Δ * (X - Y) := by
    rw [hv, hw]
    have e : (Y * Cs + Ds) * (A * X + B) - (Y * As + Bs) * (C * X + D) =
        Y * (Cs * A - As * C) * X - Y * (As * D - Cs * B) + (Ds * A - Bs * C) * X +
          (Ds * B - Bs * D) := by noncomm_ring
    rw [e, h1, h2, h3, h4, sub_self, sub_self, mul_zero, zero_mul, zero_sub, add_zero, mul_sub,
      ← hΔ Y]
    abel
  have e1 : ↑v⁻¹ * ((v : S) * (A * X + B) - (Y * As + Bs) * w) * ↑w⁻¹ =
      (A * X + B) * ↑w⁻¹ - ↑v⁻¹ * (Y * As + Bs) := by
    rw [mul_sub, sub_mul, Units.inv_mul_cancel_left, ← mul_assoc (↑v⁻¹ : S) _ (w : S),
      Units.mul_inv_cancel_right]
  rw [← e1, key, ← mul_assoc, ← hΔ]

theorem incl_reverse {p : ℕ} (k : ℕ) (y : C p) : incl p k (reverse y) = reverse (incl p k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (p + k) (incl p k (reverse y)) = reverse (step (p + k) (incl p k y))
    rw [ih, step_reverse]

theorem reverse_ringInverse {p : ℕ} {u : C p} (hu : IsUnit u) :
    reverse (Ring.inverse u) = Ring.inverse (reverse u) := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : reverse (u : C p) * reverse (↑u⁻¹ : C p) = 1 := by
    rw [← reverse.map_mul, Units.inv_mul, reverse.map_one]
  have h2 : reverse (↑u⁻¹ : C p) * reverse (u : C p) = 1 := by
    rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (⟨_, _, h1, h2⟩ : (C p)ˣ)).symm

/-- The relations used by the Magic Formula: for `g ∈ GL₂(C_n)` with `Δ = Δ(g) ∈ ℝ^×`,
`c^*a = a^*c`, `d^*b = b^*d`, `d^*a - b^*c = Δ`, `a^*d - c^*b = Δ` (from `Adj(g) g = Δ I₂`). -/
theorem gl2_relations {p : ℕ} {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    reverse (g 1 0) * g 0 0 = reverse (g 0 0) * g 1 0 ∧
      reverse (g 1 1) * g 0 1 = reverse (g 0 1) * g 1 1 ∧
      reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0 = pseudodet (Q p) g ∧
      reverse (g 0 0) * g 1 1 - reverse (g 1 0) * g 0 1 = pseudodet (Q p) g := by
  obtain ⟨u, hu⟩ := ((glgGL2_iff (Q p) g).1 hg).1
  obtain ⟨-, hl, -⟩ := glg_inv_spec (Q p) hg hu
  have hl' : cliffordAdj (Q p) g * g = (u : ℝ) • 1 := by
    have := congrArg (fun A => (u : ℝ) • A) hl
    simpa only [smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] using this
  have hr' : g * cliffordAdj (Q p) g = (u : ℝ) • 1 := by
    rw [hu, Algebra.algebraMap_eq_smul_one]
  obtain ⟨h1, h2, -, -, h5, h6⟩ := (adj_mul_eq_iff g (u : ℝ)).1 ⟨hl', hr'⟩
  have hpd : pseudodet (Q p) g = algebraMap ℝ (C p) u := by
    rw [pseudodet]; exact h6
  have h5' := congrArg reverse h5
  simp only [map_sub, reverse.map_mul, reverse_reverse, reverse.commutes] at h5'
  exact ⟨h1, h2.symm, by rw [h5, hpd], by rw [h5', hpd]⟩

/-- **`thm:magic`, Ahlfors's Magic Formula** (auto tex `cliff-revised-revision-01-auto.tex`,
label `thm:magic`, line 4033; the tex cites Ahlfors 1984 (7.2) and Waterman 1993 Theorem 7(i),
which were not consulted for this file):

> If `g = (a b; c d) ∈ GL₂(C_n)`, `m ≥ n`, and `x, y ∈ V_m` are such that `cx+d` and `cy+d`
> are invertible, then `g(x) - g(y)^* = Δ(g) (yc^* + d^*)^{-1} (x - y) (cx + d)^{-1}`.

Conventions:
* `C_n` is `C p = Clf (Q p)` with `p = n - 1`; `x^*` is `CliffordAlgebra.reverse`;
  `GL₂(C_n)` is `glgGL2 (Q p)` (`def:gl2`); `Δ(g)` is `pseudodet (Q p) g = ad^* - bc^*`.
* `m = n + k`, `V_m` is parametrised by `E (p + k)` via `vec`, and the entries of `g` act on
  `V_m` through the inclusion `incl p k : C_n → C_m` (as in `lem:inverses`).
* `g(x)` is the formula `(ax + b)(cx + d)^{-1}`, with `(·)^{-1}` written `Ring.inverse`;
  `Δ(g)` and `c^*, d^*` are transported to `C_m` by `incl p k`.

Divergences: none in the statement. -/
theorem magic {p : ℕ} {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) (k : ℕ)
    (x y : E (p + k))
    (hx : IsUnit (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)))
    (hy : IsUnit (incl p k (g 1 0) * vec (p + k) y + incl p k (g 1 1))) :
    (incl p k (g 0 0) * vec (p + k) x + incl p k (g 0 1)) *
        Ring.inverse (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) -
      reverse ((incl p k (g 0 0) * vec (p + k) y + incl p k (g 0 1)) *
        Ring.inverse (incl p k (g 1 0) * vec (p + k) y + incl p k (g 1 1))) =
      incl p k (pseudodet (Q p) g) *
        Ring.inverse (vec (p + k) y * incl p k (reverse (g 1 0)) + incl p k (reverse (g 1 1))) *
        (vec (p + k) x - vec (p + k) y) *
        Ring.inverse (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := gl2_relations hg
  set ι := incl p k
  set X := vec (p + k) x
  set Y := vec (p + k) y
  have hX : reverse X = X := reverse_vec x
  have hY : reverse Y = Y := reverse_vec y
  -- the reverse of `cy + d` is `yc^* + d^*`
  have hrv : reverse (ι (g 1 0) * Y + ι (g 1 1)) = Y * ι (reverse (g 1 0)) + ι (reverse (g 1 1)) := by
    rw [map_add, reverse.map_mul, hY, incl_reverse, incl_reverse]
  have hv : IsUnit (Y * ι (reverse (g 1 0)) + ι (reverse (g 1 1))) := by
    rw [← hrv]
    obtain ⟨u, hu⟩ := hy
    rw [← hu]
    exact ⟨⟨reverse (u : C (p + k)), reverse (↑u⁻¹ : C (p + k)),
      by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one],
      by rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]⟩, rfl⟩
  rw [reverse.map_mul, reverse_ringInverse hy, hrv, map_add, reverse.map_mul, hY,
    ← incl_reverse, ← incl_reverse]
  obtain ⟨w, hw⟩ := hx
  obtain ⟨v, hv'⟩ := hv
  rw [← hw, ← hv', Ring.inverse_unit, Ring.inverse_unit]
  refine magic_core (A := ι (g 0 0)) (B := ι (g 0 1)) (C := ι (g 1 0)) (D := ι (g 1 1))
    (As := ι (reverse (g 0 0))) (Bs := ι (reverse (g 0 1))) (Cs := ι (reverse (g 1 0)))
    (Ds := ι (reverse (g 1 1))) ?_ ?_ ?_ ?_ ?_ v w hv' hw
  · obtain ⟨u, hu⟩ := ((glgGL2_iff (Q p) g).1 hg).1
    have hpd : pseudodet (Q p) g = algebraMap ℝ (C p) u := by
      have := glg_pseudodet_eq (Q p) g
      rw [this, hu]; simp [Algebra.algebraMap_eq_smul_one]
    intro z; rw [hpd, AlgHom.commutes]; exact Algebra.commutes _ _
  · rw [← map_mul, ← map_mul, h1]
  · rw [← map_mul, ← map_mul, h2]
  · rw [← map_mul, ← map_mul, ← map_sub, h3]
  · rw [← map_mul, ← map_mul, ← map_sub, h4]

end
end CliffAuto.Mobius.Magic
