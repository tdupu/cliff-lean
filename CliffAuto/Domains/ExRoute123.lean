import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Example: the route `123` (`sec:finite-relations`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, second example of
§`sec:finite-relations` (L5193-5201):

> Consider the route 123. Then one has `α₁ = γ₁` first, then `α₂ = conj_{α₁}(γ₂)`, then
> `α₃ = conj_{α₂α₁}(γ₃)`. [...] Writing this out gives
> `α₃α₂α₁ = conj_{α₂α₁}(γ₃) conj_{α₁}(γ₂) α₁
>   = γ₁γ₂γ₃(γ₂γ₁)⁻¹ · γ₁γ₂γ₁⁻¹ · γ₁ = γ₁γ₂γ₃.`

Main declarations: `CliffAuto.Domains.ExRoute123.route123` (the final identity, together with
the first and a corrected second printed step), `printed_middle_false` (the printed middle
expression is not equal to `γ₁γ₂γ₃` in general).

## Divergence (printed typo)

The printed middle expression `γ₁γ₂γ₃(γ₂γ₁)⁻¹ · γ₁γ₂γ₁⁻¹ · γ₁` is wrong: since
`α₂α₁ = γ₁γ₂` (route 12), `conj_{α₂α₁}(γ₃) = γ₁γ₂γ₃(γ₁γ₂)⁻¹`, not `γ₁γ₂γ₃(γ₂γ₁)⁻¹`. The printed
expression simplifies to `γ₁γ₂γ₃ · γ₁⁻¹γ₂⁻¹γ₁γ₂`, which equals `γ₁γ₂γ₃` only when `γ₁` and `γ₂`
commute. `printed_middle_false` gives the counterexample `γ₁ = (0 1)`, `γ₂ = (1 2)`, `γ₃ = 1` in
`S₃`. `route123` proves the chain with `(γ₁γ₂)⁻¹` in place of `(γ₂γ₁)⁻¹`; the first and last
members of the printed chain (`α₃α₂α₁ = conj_{α₂α₁}(γ₃) conj_{α₁}(γ₂) α₁ = γ₁γ₂γ₃`) are as printed.

`conj_g(x) = g x g⁻¹` is Mathlib's `MulAut.conj g x`, written `conj g x` below via a local
notation; it agrees with `CliffAuto.Domains.Route.conj` of `ExRoute12.lean` by
`Route.conj_eq_mulAut` (this file does not import `ExRoute12.lean`, so it can be checked on its
own). The setting is an arbitrary group (generalizing `Γ`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains.ExRoute123

local notation "conj" => MulAut.conj

theorem conj_apply' {G : Type*} [Group G] (g x : G) : conj g x = g * x * g⁻¹ := rfl

variable {G : Type*} [Group G]

/-- **Route 123** (`cliff-revised-revision-01-auto.tex`, L5193-5201). With `α₁ = γ₁`,
`α₂ = conj_{α₁}(γ₂)` and `α₃ = conj_{α₂α₁}(γ₃)`:
`α₃α₂α₁ = conj_{α₂α₁}(γ₃) conj_{α₁}(γ₂) α₁`, which equals
`γ₁γ₂γ₃(γ₁γ₂)⁻¹ · γ₁γ₂γ₁⁻¹ · γ₁` (DIVERGENCE: printed with `(γ₂γ₁)⁻¹`, a typo, see
`printed_middle_false`), which equals `γ₁γ₂γ₃`. -/
theorem route123 (γ₁ γ₂ γ₃ α₁ α₂ α₃ : G) (h₁ : α₁ = γ₁) (h₂ : α₂ = conj α₁ γ₂)
    (h₃ : α₃ = conj (α₂ * α₁) γ₃) :
    α₃ * α₂ * α₁ = conj (α₂ * α₁) γ₃ * conj α₁ γ₂ * α₁ ∧
    conj (α₂ * α₁) γ₃ * conj α₁ γ₂ * α₁ =
      γ₁ * γ₂ * γ₃ * (γ₁ * γ₂)⁻¹ * (γ₁ * γ₂ * γ₁⁻¹) * γ₁ ∧
    γ₁ * γ₂ * γ₃ * (γ₁ * γ₂)⁻¹ * (γ₁ * γ₂ * γ₁⁻¹) * γ₁ = γ₁ * γ₂ * γ₃ := by
  subst h₁ h₂ h₃
  refine ⟨rfl, ?_, by group⟩
  simp only [conj_apply']
  group

/-- The final identity of route 123 alone: `α₃α₂α₁ = γ₁γ₂γ₃`. -/
theorem route123_prod (γ₁ γ₂ γ₃ : G) :
    conj (conj γ₁ γ₂ * γ₁) γ₃ * conj γ₁ γ₂ * γ₁ = γ₁ * γ₂ * γ₃ := by
  obtain ⟨h1, h2, h3⟩ := route123 γ₁ γ₂ γ₃ _ _ _ rfl rfl rfl
  exact h1.trans (h2.trans h3)

/-- The printed middle expression `γ₁γ₂γ₃(γ₂γ₁)⁻¹ · γ₁γ₂γ₁⁻¹ · γ₁` simplifies to
`γ₁γ₂γ₃ · γ₁⁻¹γ₂⁻¹γ₁γ₂` in any group. -/
theorem printed_middle_eq (γ₁ γ₂ γ₃ : G) :
    γ₁ * γ₂ * γ₃ * (γ₂ * γ₁)⁻¹ * (γ₁ * γ₂ * γ₁⁻¹) * γ₁ =
      γ₁ * γ₂ * γ₃ * (γ₁⁻¹ * γ₂⁻¹ * γ₁ * γ₂) := by
  group

/-- The printed middle expression is NOT equal to `γ₁γ₂γ₃` in general: counterexample in `S₃`
with `γ₁ = (0 1)`, `γ₂ = (1 2)`, `γ₃ = 1`. -/
theorem printed_middle_false :
    ∃ γ₁ γ₂ γ₃ : Equiv.Perm (Fin 3),
      γ₁ * γ₂ * γ₃ * (γ₂ * γ₁)⁻¹ * (γ₁ * γ₂ * γ₁⁻¹) * γ₁ ≠ γ₁ * γ₂ * γ₃ :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, 1, by decide⟩

end CliffAuto.Domains.ExRoute123
