import CliffAuto.Clifford.NormsOverQ

/-!
# Hamilton's quaternions as the paper's two-generator Clifford algebra

The manuscript's sign convention is `v² = -q(v)` (`defn:CliffordAlgebra`, auto-tex
L1036–1045), so the paper's `Clf(W, q)` is Mathlib's `CliffordAlgebra (-q)`
(`CliffAuto.Clifford.Clf`). For `q = wSumSq (fun _ => 1) = x₀² + x₁²` on `ℚ²` the
generators `γⱼ = ι(eⱼ)` satisfy `γⱼ² = -1` and anticommute, so `Clf (wSumSq 1)` is the
paper's `(-1,-1 / ℚ)`.

Mathlib's `CliffordAlgebraQuaternion.equiv` identifies `CliffordAlgebra (Q c₁ c₂)`
(`Q c₁ c₂ (a, b) = c₁ a² + c₂ b²` on `ℚ × ℚ`) with `ℍ[ℚ, c₁, 0, c₂]`; for
`c₁ = c₂ = -1` this is `ℍ[ℚ]`. We transport it along the isometry
`(ℚ^{Fin 2}, -(x₀² + x₁²)) ≅ (ℚ × ℚ, Q (-1) (-1))`, `v ↦ (v 0, v 1)`.

The equivalence sends `γ₀ ↦ i`, `γ₁ ↦ j` (and hence `γ₀γ₁ ↦ k`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 16(b)). No human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.QuaternionBridge

open CliffAuto.Clifford Quaternion

/-- The form `x₀² + x₁²` on `ℚ²`; `Clf q2` is the paper's `(-1,-1 / ℚ)`. -/
noncomputable abbrev q2 : QuadraticForm ℚ (Fin 2 → ℚ) := wSumSq (fun _ : Fin 2 => (1 : ℚ))

/-- The isometry `(ℚ^{Fin 2}, -(x₀² + x₁²)) ≅ (ℚ × ℚ, Q (-1) (-1))`. -/
noncomputable def isoForm :
    (-q2).IsometryEquiv (CliffordAlgebraQuaternion.Q (-1 : ℚ) (-1)) where
  toLinearEquiv := LinearEquiv.finTwoArrow ℚ ℚ
  map_app' v := by
    simp [CliffordAlgebraQuaternion.Q_apply, QuadraticMap.weightedSumSquares_apply,
      Fin.sum_univ_two]
    ring

/-- `ℍ[ℚ] ≃ₐ[ℚ] Clf (x₀² + x₁²)`, the paper's `(-1,-1 / ℚ)` (sign convention `v² = -q(v)`,
`defn:CliffordAlgebra`, auto-tex L1036–1045). Sends `i ↦ γ₀`, `j ↦ γ₁`. -/
noncomputable def quatEquiv : ℍ[ℚ] ≃ₐ[ℚ] Clf q2 :=
  ((CliffordAlgebra.equivOfIsometry isoForm).trans CliffordAlgebraQuaternion.equiv).symm

theorem quatEquiv_symm_clfι (v : Fin 2 → ℚ) :
    quatEquiv.symm (clfι q2 v) = (⟨0, v 0, v 1, 0⟩ : ℍ[ℚ]) := by
  simp only [quatEquiv, AlgEquiv.symm_symm, AlgEquiv.trans_apply]
  rw [clfι, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  exact CliffordAlgebraQuaternion.toQuaternion_ι (v 0, v 1)

@[simp] theorem quatEquiv_symm_γ0 :
    quatEquiv.symm (clfι q2 (Pi.single 0 1)) = (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) := by
  rw [quatEquiv_symm_clfι]; simp

@[simp] theorem quatEquiv_symm_γ1 :
    quatEquiv.symm (clfι q2 (Pi.single 1 1)) = (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) := by
  rw [quatEquiv_symm_clfι]; simp

@[simp] theorem quatEquiv_i : quatEquiv (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) = clfι q2 (Pi.single 0 1) := by
  rw [← quatEquiv_symm_γ0, AlgEquiv.apply_symm_apply]

@[simp] theorem quatEquiv_j : quatEquiv (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) = clfι q2 (Pi.single 1 1) := by
  rw [← quatEquiv_symm_γ1, AlgEquiv.apply_symm_apply]

@[simp] theorem quatEquiv_k : quatEquiv (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) =
    clfι q2 (Pi.single 0 1) * clfι q2 (Pi.single 1 1) := by
  have : (⟨0, 0, 0, 1⟩ : ℍ[ℚ]) = (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) * ⟨0, 0, 1, 0⟩ := by
    ext <;> simp
  rw [this, map_mul, quatEquiv_i, quatEquiv_j]


end CliffAuto.Clifford.QuaternionBridge
