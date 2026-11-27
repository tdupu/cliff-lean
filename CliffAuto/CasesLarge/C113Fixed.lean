import CliffAuto.CasesLarge.C113
import CliffAuto.CasesSmall.Ex113.Maximal
import CliffAuto.Orders.OrderNotionsBridge

/-!
# Partial sorry-free replacement for `CasesLarge/C113.lean`, `maximal_orders_113`

NIGHT-QUEUE item 6. `CliffCases.C113.maximal_orders_113` (C113.lean L465) states, with `sorry`,
that the four orders `B₀, B₁, B₂, A` of `(-1,-1,-3 / ℚ)` are maximal **and** that they are all
the maximal orders containing `ℤ[i₁,i₂,a₃]`
(auto tex `sec:1-1-3`, L7187–7190: "`ℤ[i₁,i₂,a₃]` ... is contained in `4` maximal orders").

This file proves the first four conjuncts exactly as stated there (model notion
`CliffCases.IsMaximalOrder`, declarations `CliffCases.C113.B0`, `B1`, `B2`, `AA`):
`maximal_four`. The fifth conjunct (no other maximal order contains `ℤ[i₁,i₂,a₃]`) is **not**
proved here or anywhere in the workspace; the manuscript gives no proof (it is the output of a
`magma` computation).

## Proof

Transport from `CliffAuto.CasesSmall.Ex113.{B0K,B1K,B2K,AK}_maximal` (subrings of
`K = Clf(ℚ³, x₁²+x₂²+3x₃²)`, `Orders/Basic` notion) through `Ex113.Φ : K ≃ₐ[ℚ] A`.
The model-side lemmas `model_fg_iff'`, `model_isOrder_iff'` are copies of the corresponding
lemmas of `Orders/OrderNotionsBridge.lean` (stated there only for the `(-1,-1,-1)` model);
`OrderNotionsBridge.isMaximalOrder_iff_maximal_fg` and `isMaximalOrder_mapE` are used as is.
The lattices of `Ex113/Orders.lean` are verbatim copies of those of `C113.lean`, so the
identifications are `rfl`.

`C113.lean` contains `sorry`; it is imported only for the statement's declarations, and
`#print axioms` shows that no `sorryAx` is used.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-12, working for Taylor Dupuy. The proofs are AI-generated and
checked by the Lean kernel; no human has reviewed this file.
-/

namespace CliffAuto.CasesLarge.C113Fixed

open CliffAuto.Orders CliffAuto.Orders.OrderNotionsBridge
open CliffAuto.CasesSmall.Ex113 (K Φ B0K B1K B2K AK mem_B0K mem_B1K mem_B2K mem_AK
  B0K_maximal B1K_maximal B2K_maximal AK_maximal)

local notation "A3" => CliffAuto.CasesSmall.Ex113.A

/-- Copy of `OrderNotionsBridge.model_fg_iff` for the `(-1,-1,-3)` model. -/
theorem model_fg_iff' (L : AddSubgroup A3) :
    (∃ (n : ℕ) (v : Fin n → A3), L = AddSubgroup.closure (Set.range v)) ↔ L.FG := by
  rw [AddSubgroup.fg_iff]
  constructor
  · rintro ⟨n, v, rfl⟩
    exact ⟨_, rfl, Set.finite_range v⟩
  · rintro ⟨S, hS, hfin⟩
    obtain ⟨n, f, hf⟩ := hfin.fin_embedding
    exact ⟨n, f, by rw [hf, hS]⟩

/-- Copy of `OrderNotionsBridge.model_isOrder_iff` for the `(-1,-1,-3)` model. -/
theorem model_isOrder_iff' (L : AddSubgroup A3) :
    CliffCases.IsOrder L ↔ ∃ S : Subring A3, S.toAddSubgroup = L ∧ S.toAddSubgroup.FG := by
  constructor
  · intro h
    refine ⟨{ L with
      mul_mem' := fun {x y} hx hy => h.mul_mem x y hx hy
      one_mem' := h.one_mem }, rfl, ?_⟩
    exact (model_fg_iff' L).1 h.fg
  · rintro ⟨S, rfl, hS⟩
    exact ⟨(model_fg_iff' _).2 hS, S.one_mem, fun x y hx hy => S.mul_mem hx hy⟩

/-- A maximal order (`Orders/Basic`) of the model is a model maximal order. -/
theorem model_isMaximalOrder_of (S : Subring A3) (hS : IsMaximalOrder S) :
    CliffCases.IsMaximalOrder S.toAddSubgroup := by
  have hfg := (isMaximalOrder_iff_maximal_fg hS.1 S).1 hS
  refine ⟨(model_isOrder_iff' _).2 ⟨S, rfl, hfg.1⟩, fun L' hL' hle => ?_⟩
  obtain ⟨S', rfl, hS'⟩ := (model_isOrder_iff' L').1 hL'
  rw [hfg.2 S' hS' hle]

theorem toAdd_mapE {O : Subring K} {B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ}
    (h : ∀ x, x ∈ O ↔ Φ x ∈ (CliffCases.lat B : AddSubgroup A3)) :
    (mapE Φ O).toAddSubgroup = CliffCases.lat B := by
  ext y
  change y ∈ mapE Φ O ↔ _
  rw [mem_mapE, h, AlgEquiv.apply_symm_apply]

theorem model_max {O : Subring K} {B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ}
    (h : ∀ x, x ∈ O ↔ Φ x ∈ (CliffCases.lat B : AddSubgroup A3)) (hO : IsMaximalOrder O) :
    CliffCases.IsMaximalOrder (CliffCases.lat B : AddSubgroup A3) := by
  have := model_isMaximalOrder_of _ (isMaximalOrder_mapE Φ hO)
  rwa [toAdd_mapE h] at this

/-- **First four conjuncts of `C113.maximal_orders_113`** (C113.lean L465; auto tex
`sec:1-1-3`, L7187–7190): `B₀`, `B₁`, `B₂` and `A` are maximal orders. -/
theorem maximal_four :
    CliffCases.IsMaximalOrder CliffCases.C113.B0 ∧ CliffCases.IsMaximalOrder CliffCases.C113.B1 ∧
      CliffCases.IsMaximalOrder CliffCases.C113.B2 ∧ CliffCases.IsMaximalOrder CliffCases.C113.AA :=
  ⟨model_max mem_B0K B0K_maximal, model_max mem_B1K B1K_maximal, model_max mem_B2K B2K_maximal,
    model_max mem_AK AK_maximal⟩

end CliffAuto.CasesLarge.C113Fixed

