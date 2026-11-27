import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Example: the route `12` (`sec:finite-relations`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, first example of
§`sec:finite-relations` (L5189-5191):

> The route 12 first applies `α₁ = γ₁` then applies `α₂ = conj_{α₁}(γ₂)` which gives
> `α₂α₁ = γ₁γ₂γ₁⁻¹ · γ₁ = γ₁γ₂`.

Main declarations: `CliffAuto.Domains.Route.conj`, `CliffAuto.Domains.ExRoute12.route12`.

## Conventions and divergences

* `\conj` is only a macro in the tex (L169); its meaning is read off this very example
  (`conj_{α₁}(γ₂) = γ₁γ₂γ₁⁻¹`), i.e. `conj_g(x) = g x g⁻¹`, which is Mathlib's `MulAut.conj`.
  `conj_eq_mulAut` records the agreement.
* The example lives in `Γ = PSL₂(O)`; it is pure group algebra, so it is stated in an arbitrary
  group `G`. This is a generalization, not a weakening.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains.Route

variable {G : Type*} [Group G]

/-- The paper's `conj_g(x) = g x g⁻¹` (convention read off the route-12 example, L5190). -/
def conj (g x : G) : G := g * x * g⁻¹

theorem conj_eq_mulAut (g x : G) : conj g x = MulAut.conj g x := rfl

theorem conj_apply (g x : G) : conj g x = g * x * g⁻¹ := rfl

end CliffAuto.Domains.Route

namespace CliffAuto.Domains.ExRoute12

open CliffAuto.Domains.Route

variable {G : Type*} [Group G]

/-- **Route 12** (`cliff-revised-revision-01-auto.tex`, L5189-5191). With `α₁ = γ₁` and
`α₂ = conj_{α₁}(γ₂)`, one has `α₂ = γ₁γ₂γ₁⁻¹`, `α₂α₁ = γ₁γ₂γ₁⁻¹ · γ₁` and
`γ₁γ₂γ₁⁻¹ · γ₁ = γ₁γ₂` (the printed chain of equalities). Stated in an arbitrary group. -/
theorem route12 (γ₁ γ₂ α₁ α₂ : G) (h₁ : α₁ = γ₁) (h₂ : α₂ = conj α₁ γ₂) :
    α₂ * α₁ = γ₁ * γ₂ * γ₁⁻¹ * γ₁ ∧ γ₁ * γ₂ * γ₁⁻¹ * γ₁ = γ₁ * γ₂ := by
  subst h₁ h₂
  exact ⟨rfl, by group⟩

/-- The final identity of route 12 alone: `α₂α₁ = γ₁γ₂`. -/
theorem route12_prod (γ₁ γ₂ : G) : conj γ₁ γ₂ * γ₁ = γ₁ * γ₂ :=
  ((route12 γ₁ γ₂ _ _ rfl rfl).1).trans (route12 γ₁ γ₂ _ _ rfl rfl).2

end CliffAuto.Domains.ExRoute12
