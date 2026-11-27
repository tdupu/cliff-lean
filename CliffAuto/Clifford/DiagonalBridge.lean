import CliffAuto.CasesLarge.BladeModelBridge

/-!
# Every Clifford algebra of a finite-dimensional form is a diagonal model

NIGHT-QUEUE item 19 (AUDIT-2026-11-13 §6 gap 7, last piece). `Clifford/GLGroup.lean` and
`Representability/GroupSchemes.lean` work with Mathlib's raw `CliffordAlgebra Qm` for an
arbitrary `Qm`; the rest of the workspace uses the diagonal model `Clf (wSumSq d)` over `ℚ`
(`Clifford/NormsOverQ.lean`) and the blade model `Cl m g` (`CasesLarge/Model.lean`). This file
bridges them over any field of characteristic `≠ 2`, and specialises to `ℚ` and `ℝ`.

**Sign convention.** The paper's `Clf(W, q)` (`defn:CliffordAlgebra`, auto-tex L1036–1045) has
`v² = -q(v)` and is `Clf q = CliffordAlgebra (-q)` (`Clifford/Basic.lean`). In
`Clf (weightedSumSquares K d)` the generator `γ_j = clfι _ (Pi.single j 1)` has `γ_j² = -d j`.
A raw Mathlib `CliffordAlgebra Qm` (`v² = Qm v`) is the paper's `Clf (-Qm)`; so if
`Qm ≅ Σ w_j y_j²` then `CliffordAlgebra Qm ≃ Clf (Σ (-w_j) y_j²)`: the weights flip sign.

**Hypotheses.** `K` a field with `Invertible (2 : K)` (char `≠ 2`), `V` finite-dimensional;
no nondegeneracy is needed (zero weights are allowed). Over `ℚ` the weights can moreover be
taken in `ℤ` (rescale by squares of denominators), which reaches the blade model `Cl n g`
through `CliffCases.BladeModelBridge.bladeEquiv`. Over `ℝ` (Sylvester) the weights can be taken
in `{-1, 0, 1}`; the target there is `Clf (weightedSumSquares ℝ w)`, since `wSumSq` and the blade
model exist only over `ℚ`. The `ℝ` and `ℚ` bridges are separate: no base change between them is
proved here.

Main declarations:
- `clf_equiv_weightedSumSquares`, `cliffordAlgebra_equiv_weightedSumSquares` (any field);
- `clf_equiv_wSumSq`, `cliffordAlgebra_equiv_wSumSq` (over `ℚ`);
- `clf_equiv_wSumSq_int`, `clf_equiv_blade`, `cliffordAlgebra_equiv_blade` (over `ℚ`, integer
  weights, blade model);
- `clf_equiv_sylvester`, `cliffordAlgebra_equiv_sylvester` (over `ℝ`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 19). No human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.DiagonalBridge

open CliffordAlgebra CliffAuto.Clifford QuadraticMap QuadraticForm Module

section General

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Negating both forms preserves an isometry. -/
def negIsometryEquiv {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) :
    (-Q₁).IsometryEquiv (-Q₂) :=
  { e.toLinearEquiv with
    map_app' := fun x => by
      simp only [neg_apply, neg_inj]
      exact e.map_app x }

theorem neg_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → K) :
    -(weightedSumSquares K w) = weightedSumSquares K (-w) := by
  ext x
  simp [weightedSumSquares_apply, Finset.sum_neg_distrib]

/-- `Clf` transports along an isometry. -/
noncomputable def clfEquivOfIsometry {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂} (e : Q₁.IsometryEquiv Q₂) :
    Clf Q₁ ≃ₐ[K] Clf Q₂ :=
  CliffordAlgebra.equivOfIsometry (negIsometryEquiv e)

/-- A raw Mathlib Clifford algebra is the paper's `Clf` of the negated form. -/
noncomputable def cliffordAlgebraEquivClfNeg (Q : QuadraticForm K V) :
    CliffordAlgebra Q ≃ₐ[K] Clf (-Q) :=
  CliffordAlgebra.equivOfIsometry
    { LinearEquiv.refl K V with map_app' := fun x => by simp }

variable [Invertible (2 : K)] [FiniteDimensional K V]

/-- **Diagonal model, paper convention.** For a finite-dimensional `V` over a field with
`2` invertible and any `Q`, there are weights `d` with `Clf Q ≃ₐ Clf (Σ d_j y_j²)`, where
`Clf q = CliffordAlgebra (-q)` (`v² = -q v`). Route: `QuadraticForm.equivalent_weightedSumSquares`
then `CliffordAlgebra.equivOfIsometry`. -/
theorem clf_equiv_weightedSumSquares (Q : QuadraticForm K V) :
    ∃ d : Fin (finrank K V) → K, Nonempty (Clf Q ≃ₐ[K] Clf (weightedSumSquares K d)) := by
  obtain ⟨d, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  exact ⟨d, ⟨clfEquivOfIsometry e⟩⟩

/-- **Diagonal model, raw Mathlib convention.** `CliffordAlgebra Q` (`v² = Q v`) is
`Clf (Σ d_j y_j²)` (`γ_j² = -d_j`) with `d = -w` where `Q ≅ Σ w_j y_j²`. -/
theorem cliffordAlgebra_equiv_weightedSumSquares (Q : QuadraticForm K V) :
    ∃ d : Fin (finrank K V) → K,
      Nonempty (CliffordAlgebra Q ≃ₐ[K] Clf (weightedSumSquares K d)) := by
  obtain ⟨d, ⟨f⟩⟩ := clf_equiv_weightedSumSquares (-Q)
  exact ⟨d, ⟨(cliffordAlgebraEquivClfNeg Q).trans f⟩⟩

end General

section Rat

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Over `ℚ`: every paper Clifford algebra `Clf Q` (`v² = -Q v`) of an `n`-dimensional space is
a workspace diagonal model `Clf (wSumSq d)`**, `d : Fin n → ℚ`. -/
theorem clf_equiv_wSumSq {n : ℕ} (hn : finrank ℚ V = n) (Q : QuadraticForm ℚ V) :
    ∃ d : Fin n → ℚ, Nonempty (Clf Q ≃ₐ[ℚ] Clf (wSumSq d)) := by
  subst hn
  exact clf_equiv_weightedSumSquares Q

/-- **Over `ℚ`, raw convention**: `CliffordAlgebra Q` (`v² = Q v`, as in `Clifford/GLGroup.lean`
and `Representability/GroupSchemes.lean`) is `Clf (wSumSq d)` for some `d : Fin n → ℚ`
(`d = -w` if `Q ≅ Σ w_j y_j²`). -/
theorem cliffordAlgebra_equiv_wSumSq {n : ℕ} (hn : finrank ℚ V = n) (Q : QuadraticForm ℚ V) :
    ∃ d : Fin n → ℚ, Nonempty (CliffordAlgebra Q ≃ₐ[ℚ] Clf (wSumSq d)) := by
  obtain ⟨d, ⟨f⟩⟩ := clf_equiv_wSumSq hn (-Q)
  exact ⟨d, ⟨(cliffordAlgebraEquivClfNeg Q).trans f⟩⟩

/-- Rational weights can be made integral: `Σ d_j y_j² ≅ Σ (num d_j · den d_j) y_j²`
(rescale `y_j` by `den d_j`). -/
theorem wSumSq_equivalent_int {n : ℕ} (d : Fin n → ℚ) :
    (wSumSq d).Equivalent (wSumSq fun j => (((d j).num * (d j).den : ℤ) : ℚ)) := by
  refine ⟨isometryEquivWeightedSumSquaresWeightedSumSquares
    (S := ℚ) (fun j => Units.mk0 ((d j).den : ℚ)⁻¹ (by positivity)) fun j => ?_⟩
  have hden : ((d j).den : ℚ) ≠ 0 := by positivity
  simp only [Units.val_mk0]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp

/-- **Over `ℚ`, integer weights**: `Clf Q ≃ₐ Clf (wSumSq k)` with `k : Fin n → ℤ`. -/
theorem clf_equiv_wSumSq_int {n : ℕ} (hn : finrank ℚ V = n) (Q : QuadraticForm ℚ V) :
    ∃ k : Fin n → ℤ, Nonempty (Clf Q ≃ₐ[ℚ] Clf (wSumSq fun j => (k j : ℚ))) := by
  obtain ⟨d, ⟨f⟩⟩ := clf_equiv_wSumSq hn Q
  obtain ⟨e⟩ := wSumSq_equivalent_int d
  exact ⟨fun j => (d j).num * (d j).den, ⟨f.trans (clfEquivOfIsometry e)⟩⟩

/-- **Every `Clf Q` over `ℚ` reaches the blade model.** For `Q` on an `n`-dimensional
`ℚ`-space there is `g : Fin n → ℤ` with `Clf Q ≃ₐ[ℚ] Cl n g` (`e_j² = g j`), composing
`clf_equiv_wSumSq_int` with `CliffCases.BladeModelBridge.bladeEquiv` (`g = -k`). -/
theorem clf_equiv_blade {n : ℕ} (hn : finrank ℚ V = n) (Q : QuadraticForm ℚ V) :
    ∃ g : Fin n → ℤ, Nonempty (Clf Q ≃ₐ[ℚ] CliffCases.Cl n g) := by
  obtain ⟨k, ⟨f⟩⟩ := clf_equiv_wSumSq_int hn Q
  refine ⟨-k, ⟨f.trans (CliffCases.BladeModelBridge.bladeEquiv (-k) (fun j => (k j : ℚ))
    fun j => by simp).symm⟩⟩

/-- Blade-model corollary in the raw convention: `CliffordAlgebra Q ≃ₐ[ℚ] Cl n g`. -/
theorem cliffordAlgebra_equiv_blade {n : ℕ} (hn : finrank ℚ V = n) (Q : QuadraticForm ℚ V) :
    ∃ g : Fin n → ℤ, Nonempty (CliffordAlgebra Q ≃ₐ[ℚ] CliffCases.Cl n g) := by
  obtain ⟨g, ⟨f⟩⟩ := clf_equiv_blade hn (-Q)
  exact ⟨g, ⟨(cliffordAlgebraEquivClfNeg Q).trans f⟩⟩

/-- Integer-weight blade corollary given directly integer weights: if `d = (k : ℚ)` then
`Clf (wSumSq d) ≃ₐ Cl n (-k)`. -/
noncomputable def wSumSqIntBladeEquiv {n : ℕ} (k : Fin n → ℤ) :
    Clf (wSumSq fun j => (k j : ℚ)) ≃ₐ[ℚ] CliffCases.Cl n (-k) :=
  (CliffCases.BladeModelBridge.bladeEquiv (-k) (fun j => (k j : ℚ)) fun j => by simp).symm

end Rat

section Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Over `ℝ` (Sylvester)**: `Clf Q ≃ₐ[ℝ] Clf (Σ w_j y_j²)` with every `w_j ∈ {-1, 0, 1}`
(paper convention `v² = -Q v`). There is no `wSumSq`/blade model over `ℝ` in the workspace, so
the target is Mathlib's `weightedSumSquares ℝ w`. -/
theorem clf_equiv_sylvester {n : ℕ} (hn : finrank ℝ V = n) (Q : QuadraticForm ℝ V) :
    ∃ w : Fin n → ℝ, (∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1) ∧
      Nonempty (Clf Q ≃ₐ[ℝ] Clf (weightedSumSquares ℝ w)) := by
  subst hn
  obtain ⟨w, hw, ⟨e⟩⟩ := Q.equivalent_one_zero_neg_one_weighted_sum_squared
  exact ⟨w, hw, ⟨clfEquivOfIsometry e⟩⟩

/-- **Over `ℝ`, raw convention** (`v² = Q v`, e.g. `CliffordAlgebra (glgQ q)` over `ℝ` in
`Representability/SymSpace`): `CliffordAlgebra Q ≃ₐ[ℝ] Clf (Σ w_j y_j²)`, `w_j ∈ {-1, 0, 1}`. -/
theorem cliffordAlgebra_equiv_sylvester {n : ℕ} (hn : finrank ℝ V = n) (Q : QuadraticForm ℝ V) :
    ∃ w : Fin n → ℝ, (∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1) ∧
      Nonempty (CliffordAlgebra Q ≃ₐ[ℝ] Clf (weightedSumSquares ℝ w)) := by
  obtain ⟨w, hw, ⟨f⟩⟩ := clf_equiv_sylvester hn (-Q)
  exact ⟨w, hw, ⟨(cliffordAlgebraEquivClfNeg Q).trans f⟩⟩

end Real

end CliffAuto.Clifford.DiagonalBridge
