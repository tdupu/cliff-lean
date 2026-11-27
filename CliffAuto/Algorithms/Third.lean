import Mathlib.GroupTheory.Index

/-!
# `lem:third`: cosets of `H` versus cosets of `H/K` in `G/K`

Formalizes `lem:third` (line 6145 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code) on 2026-11-10, working for Taylor Dupuy. The Lean statements and
proofs are AI-generated and checked by the Lean kernel; the fidelity of the statement to
the manuscript is the agent's reading and has not been reviewed by a human.
-/

namespace CliffAuto

open QuotientGroup

variable {G : Type*} [Group G]

/-- The image `H/K` of `H` in `G/K`. -/
abbrev quotSub (H K : Subgroup G) [K.Normal] : Subgroup (G ⧸ K) :=
  H.map (QuotientGroup.mk' K)

/-- **`lem:third`** (auto tex, line 6145):
"Let `G` be a group with subgroups `H, K` such that `K ⊆ H` and `K` is normal in `G`.
Then there is a canonical bijection `G/H ↔ (G/K)/(H/K)`."

Here `G/H` and `(G/K)/(H/K)` are left coset spaces (`G ⧸ H`), and `H/K` is the image
`H.map (mk' K)` of `H` in `G/K`. The bijection is the one in the proof, `aH ↦ a(H/K)`;
canonicity is recorded by `thirdEquiv_mk`.

Divergences: none. -/
noncomputable def thirdEquiv (H K : Subgroup G) [K.Normal] (hKH : K ≤ H) :
    G ⧸ H ≃ (G ⧸ K) ⧸ quotSub H K :=
  Equiv.ofBijective
    (Quotient.map' (fun a : G => (a : G ⧸ K)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact ⟨a⁻¹ * b, hab, by simp⟩))
    (by
      constructor
      · intro x y hxy
        induction x using QuotientGroup.induction_on with | H a => ?_
        induction y using QuotientGroup.induction_on with | H b => ?_
        change ((a : G ⧸ K) : (G ⧸ K) ⧸ quotSub H K) = ((b : G ⧸ K) : _) at hxy
        rw [QuotientGroup.eq] at hxy ⊢
        obtain ⟨h, hh, hhe⟩ := hxy
        have hk : h⁻¹ * (a⁻¹ * b) ∈ K := by
          rw [← QuotientGroup.eq]
          simpa using hhe
        have := H.mul_mem hh (hKH hk)
        simpa using this
      · intro z
        induction z using QuotientGroup.induction_on with | H y => ?_
        induction y using QuotientGroup.induction_on with | H a => ?_
        exact ⟨(a : G ⧸ H), rfl⟩)

/-- The bijection of `lem:third` sends `aH` to `a(H/K)` (the proof of `lem:third`). -/
@[simp] theorem thirdEquiv_mk (H K : Subgroup G) [K.Normal] (hKH : K ≤ H) (a : G) :
    thirdEquiv H K hKH (a : G ⧸ H) = ((a : G ⧸ K) : (G ⧸ K) ⧸ quotSub H K) := rfl

/-- Consequence used after `lem:third` in the manuscript: `[G : H] = [G/K : H/K]`. -/
theorem index_eq_index_quotSub (H K : Subgroup G) [K.Normal] (hKH : K ≤ H) :
    H.index = (quotSub H K).index := by
  simp only [Subgroup.index]
  exact Nat.card_congr (thirdEquiv H K hKH)

end CliffAuto
