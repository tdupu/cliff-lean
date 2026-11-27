import CliffAuto.Clifford.SL2ModelBridge
import CliffAuto.CasesSmall.Hamilton
import CliffAuto.CasesSmall.Quat13

/-!
# The listed `SL₂` generators satisfy the exact `SL₂` condition `glgSL2`

NIGHT-QUEUE item 23 (AUDIT-2026-11-13 §6 gap 3). Target:
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`.

The three lemmas `generators_mem_SL2` in `CasesSmall/Hamilton.lean` (namespaces `Lipschitz` and
`Hurwitz`) and `CasesSmall/Quat13.lean` state membership in `CasesSmall.IsCliffordSL2`
(`Δ = 1`, `a^* c, b^* d ∈ V`). That predicate is strictly weaker than the `SL₂` of
`eqn:clifford-algebraic` / `def:gl2`
(`Clifford/SL2ModelBridge.not_isSL2_of_isCliffordSL2`). The theorems here prove the exact
condition: for every listed generator `g`, the Clifford-side matrix `toMatC g` (entries moved
along `E : Clf (qH c₁ c₃) ≃ₐ ℍ[ℚ,c₁,0,c₃]`) lies in `glgSL2 (qH c₁ c₃)` (`def:gl2`, auto-tex
L1636). The proofs go through `SL2QuatBridge.glgSL2_toMatC_iff_hamilton` /
`glgSL2_toMatC_iff_quat13` with `O = ⊤`; the missing hypotheses are the row conditions
`a b^*, c d^* ∈ V`, checked here by computation. **No generator fails.**

These theorems supersede the weaker `generators_mem_SL2` lemmas, which are kept unchanged.

## Manuscript statements

* Lipschitz `ℤ[i,j]`: `sec:lipschitz-generators` (auto-tex L6403–6447), the list
  `τ_1, τ_1^{-1}, γ_3, γ_4 = π_i, γ_5, π_j, S`.
* Hurwitz `𝒪₃`: `S:hurwitz`, Generators (auto-tex L6395–6398),
  `S, τ_1, τ_i, τ_j, π_ζ, π_i, π_j`. (`π_ζ` is the referee S11-07 matrix
  `diag(ζ, (ζ^*)^{-1})` of `Hamilton.lean`; the printed list names it without a matrix.)
* `(-1,-3/ℚ)`: `S:quat13`, Generators (auto-tex L6548–6570), `S, τ_J, τ_i, τ_1, π_ζ, π_J`.

## Divergences

* The Lipschitz matrices of `Hamilton.lean` are over `ℍ[ℤ]`; they are moved to `ℍ[ℚ]` by the
  coordinatewise cast `castQ` before applying `toMatC` (the bridge lives over the field `ℚ`).
* Only the `SL₂(C)` condition is stated. Integrality of the entries is the existing
  `generators_integral` / order-membership lemmas in the source files; the `O = ⊤` instance of
  the bridge is used.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-13, working for Taylor Dupuy. Statements and proofs are AI-generated and checked by the
Lean kernel. No human has reviewed this file yet.
-/

namespace CliffAuto.CasesSmall.GeneratorsExactSL2

open CliffAuto.Clifford CliffAuto.Clifford.SL2QuatBridge
open scoped Quaternion

/-- Exact criterion used below: `IsCliffordSL2` plus the two row conditions give `glgSL2`. -/
theorem glgSL2_of_rows {c₁ c₃ : ℚ} (h1 : c₁ < 0) (h3 : c₃ < 0)
    (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ,c₁,0,c₃]) (hC : _root_.CasesSmall.IsCliffordSL2 g)
    (ht : _root_.CasesSmall.IsVec (g 0 0 * _root_.CasesSmall.rev (g 0 1)))
    (hb : _root_.CasesSmall.IsVec (g 1 0 * _root_.CasesSmall.rev (g 1 1))) :
    toMatC g ∈ glgSL2 (qH c₁ c₃) :=
  ((glgSL2_toMatC_iff_of_neg (O := ⊤) h1 h3 g).2
    ⟨hC, ht, hb, fun _ _ => Subring.mem_top _⟩).1

/-! ### Lipschitz order `ℤ[i,j]` -/

section Lipschitz

open _root_.CasesSmall.Hamilton.Lipschitz

/-- Coordinatewise cast `ℍ[ℤ] → ℍ[ℚ,-1,0,-1]`. -/
def castQ (x : ℍ[ℤ]) : ℍ[ℚ,-1,0,-1] := ⟨x.re, x.imI, x.imJ, x.imK⟩

/-- **Exact `SL₂`** for the seven Lipschitz generators `τ_1, τ_1^{-1}, γ_3, π_i, γ_5, π_j, S`
of `sec:lipschitz-generators` (auto-tex L6403–6447): each lies in `glgSL2` (`def:gl2`, L1636)
of `Clf(ℚ², x² + y²)`. Supersedes `Hamilton.Lipschitz.generators_mem_SL2`. -/
theorem lipschitz_generators_mem_glgSL2 :
    toMatC (τ1.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (τ1inv.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (γ3.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (πi.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (γ5.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (πj.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (S.map castQ) ∈ glgSL2 (qH (-1 : ℚ) (-1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine glgSL2_of_rows (by norm_num) (by norm_num) _ ⟨?_, ?_, ?_⟩ ?_ ?_ <;>
      quat_mat [Matrix.map_apply, castQ, τ1, τ1inv, γ3, πi, γ5, πj, S, qi, qj]

end Lipschitz

/-! ### Hurwitz order `𝒪₃` -/

section Hurwitz

open _root_.CasesSmall.Hamilton.Hurwitz

/-- **Exact `SL₂`** for the seven Hurwitz generators `S, τ_1, τ_i, τ_j, π_ζ, π_i, π_j` of
`S:hurwitz` (auto-tex L6395–6398): each lies in `glgSL2` (`def:gl2`, L1636) of
`Clf(ℚ², x² + y²)`. Supersedes `Hamilton.Hurwitz.generators_mem_SL2`. -/
theorem hurwitz_generators_mem_glgSL2 :
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) S ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) τ1 ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) τi ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) τj ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) πζ ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) πi ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧
    toMatC (c₁ := (-1 : ℚ)) (c₃ := -1) πj ∈ glgSL2 (qH (-1 : ℚ) (-1)) := by
  obtain ⟨hS, h1, hi, hj, hζ, hπi, hπj⟩ := _root_.CasesSmall.Hamilton.Hurwitz.generators_mem_SL2
  refine ⟨glgSL2_of_rows (by norm_num) (by norm_num) _ hS ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ h1 ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hi ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hj ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hζ ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hπi ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hπj ?_ ?_⟩ <;>
    quat_mat [S, τ1, τi, τj, πζ, πi, πj, ζ]

end Hurwitz

/-! ### `(-1,-3/ℚ)` -/

section Quat13

open _root_.CasesSmall.Quat13

/-- **Exact `SL₂`** for the six generators `S, τ_J, τ_i, τ_1, π_ζ, π_J` of `S:quat13`
(auto-tex L6548–6570): each lies in `glgSL2` (`def:gl2`, L1636) of `Clf(ℚ², x² + 3y²)`.
Supersedes `Quat13.generators_mem_SL2`. -/
theorem quat13_generators_mem_glgSL2 :
    toMatC S ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧ toMatC τJ ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧
    toMatC τi ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧ toMatC τ1 ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧
    toMatC πζ ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧ toMatC πJ ∈ glgSL2 (qH (-1 : ℚ) (-3)) := by
  obtain ⟨hS, hJ, hi, h1, hζ, hπJ⟩ := _root_.CasesSmall.Quat13.generators_mem_SL2
  refine ⟨glgSL2_of_rows (by norm_num) (by norm_num) _ hS ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hJ ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hi ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ h1 ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hζ ?_ ?_,
    glgSL2_of_rows (by norm_num) (by norm_num) _ hπJ ?_ ?_⟩ <;>
    quat_mat [S, τJ, τi, τ1, πζ, πJ, J, ζ, qi]

end Quat13


end CliffAuto.CasesSmall.GeneratorsExactSL2
