import CliffAuto.CasesLarge.C111
import CliffAuto.CasesSmall.Ex579.O4
import CliffAuto.Orders.OrderNotionsBridge

/-!
# Sorry-free replacements for the maximality statements of `CasesLarge/C111.lean`

NIGHT-QUEUE item 6. `CasesLarge/C111.lean` states two maximality claims with `sorry`:

* `CliffCases.C111.O4_maximal` (C111.lean L228): `𝒪₄` is a maximal order;
* `CliffCases.C111.O4_unique_maximal` (C111.lean L232): every maximal order containing
  `ℤ[i₁,i₂,i₃]` is `𝒪₄`.

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `sec:1-1-1`
(L6613–6616): "the integral Clifford algebra `ℤ[i₁,i₂,i₃]` is contained in a unique maximal
order `𝒪₄`". This file proves both statements exactly as stated in `C111.lean` (same
declarations `CliffCases.C111.O4`, `CliffCases.C111.Λ₀`, same model notion
`CliffCases.IsMaximalOrder`), under the names `O4_maximal'` and `O4_unique_maximal'`.

## Proof

Transport. `CliffAuto.CasesSmall.Ex579.O4_maximal` and `O4_unique` prove the statement for the
subring `𝒪₄ ⊂ K = Clf (sumSq 3)` with the order notion of `Orders/Basic`.
`OrderNotionsBridge.isMaximalOrder_iff_model_Φ` and `model_isMaximalOrder_iff` identify the two
maximality notions through `Φ : K ≃ₐ[ℚ] A`, and `OrderNotionsBridge.mapE_O4` identifies the
image of `𝒪₄` with the model lattice `O4L`, which is `C111.O4` by `rfl`
(`SL2ModelBridgeC111.c111_O4_eq`).

`C111.lean` contains `sorry`; it is imported only for the statement's declarations, and
`#print axioms` shows that no `sorryAx` is used.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-12, working for Taylor Dupuy. The proofs are AI-generated and
checked by the Lean kernel; no human has reviewed this file.
-/

namespace CliffAuto.CasesLarge.C111Fixed

open CliffAuto.Orders CliffAuto.Orders.OrderNotionsBridge
open CliffAuto.CasesO4.O4Euclidean (K Φ e O4L mem_O4_iff Φh_e0 Φh_e1 Φh_e2 Φ_apply)

theorem c111_O4_eq : CliffCases.C111.O4 = O4L := rfl

/-- **`O4_maximal`** (C111.lean L228; auto tex `sec:1-1-1`, L6614): `𝒪₄` is a maximal order,
in the model notion `CliffCases.IsMaximalOrder`. -/
theorem O4_maximal' : CliffCases.IsMaximalOrder CliffCases.C111.O4 := by
  have h := (isMaximalOrder_iff_model_Φ CliffAuto.CasesO4.O4Euclidean.O4).1
    CliffAuto.CasesSmall.Ex579.O4_maximal
  rw [mapE_O4] at h
  exact h

theorem Φ_e_mem_Λ₀ (j : Fin 3) : Φ (e j) ∈ CliffCases.C111.Λ₀ := by
  rw [CliffCases.C111.Λ₀,
    ← CliffCases.latCheck_iff 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1), Φ_apply]
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, Φh_e0]; decide +kernel
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, Φh_e1]; decide +kernel
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, Φh_e2]; decide +kernel

/-- **`O4_unique_maximal`** (C111.lean L232; auto tex `sec:1-1-1`, L6614): every maximal order
of the model containing `ℤ[i₁,i₂,i₃]` is `𝒪₄`. -/
theorem O4_unique_maximal' :
    ∀ L : AddSubgroup CliffCases.C111.A, CliffCases.IsMaximalOrder L →
      CliffCases.C111.Λ₀ ≤ L → L = CliffCases.C111.O4 := by
  intro L hL hΛ
  obtain ⟨S, rfl, hS⟩ := (model_isMaximalOrder_iff L).1 hL
  have hT : IsMaximalOrder (mapE Φ.symm S) := isMaximalOrder_mapE Φ.symm hS
  have hmemT : ∀ x : K, x ∈ mapE Φ.symm S ↔ Φ x ∈ S := by
    intro x; rw [mem_mapE, AlgEquiv.symm_symm]
  have hΛ3 : CliffAuto.CasesSmall.Ex579.Λ3 ≤ mapE Φ.symm S := by
    rw [CliffAuto.CasesSmall.Ex579.Λ3, Subring.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, hmemT]
    rcases hx with rfl | rfl | rfl
    · exact hΛ (Φ_e_mem_Λ₀ 0)
    · exact hΛ (Φ_e_mem_Λ₀ 1)
    · exact hΛ (Φ_e_mem_Λ₀ 2)
  have hEq := CliffAuto.CasesSmall.Ex579.O4_unique _ hT hΛ3
  ext y
  change y ∈ S ↔ y ∈ O4L
  have h1 : y ∈ S ↔ Φ.symm y ∈ mapE Φ.symm S := by
    rw [hmemT, AlgEquiv.apply_symm_apply]
  rw [h1, hEq, mem_O4_iff, AlgEquiv.apply_symm_apply]

end CliffAuto.CasesLarge.C111Fixed

