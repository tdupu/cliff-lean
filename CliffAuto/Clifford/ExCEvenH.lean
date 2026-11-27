import CliffAuto.Intro.ExCliffordNumbers

/-!
# Example `ℂ ≅ ℍ_+` (`cliff-revised-revision-01-auto.tex` L2107-2110)

> We have `ℂ ≅ ℍ_+` since
> `Clf(ℝ, x^2) = ℂ ≅ Clf(ℝ^2, x^2+y^2)_+ = ℍ_+ = ℝ[k]` where `k = ij`.

Main declarations:
* `ClfR` (`Clf(ℝ, x^2)`) and `clfR_equiv : Clf(ℝ, x^2) ≃ₐ[ℝ] ℂ` (Mathlib's
  `CliffordAlgebraComplex.equiv`);
* `hk = ij` (`hk_eq`), the quaternion `k`;
* `even_map_eq` : the image of `Clf(ℝ^2, x^2+y^2)_+` under `Clf(ℝ^2, x^2+y^2) ≅ ℍ`
  (`cliffNum_three_equiv`, `i_1 ↦ i`, `i_2 ↦ j`) is `ℝ[k]`, and `adjoin_k_toSubmodule`:
  `ℝ[k] = ℝ + ℝk`;
* `complexEquivAdjoin : ℂ ≃ₐ[ℝ] ℝ[k]` (`i ↦ k`) and `evenEquivAdjoin : Clf(ℝ^2, x^2+y^2)_+ ≃ₐ[ℝ] ℝ[k]`;
* main result `clfR_equiv_even : Clf(ℝ, x^2) ≃ₐ[ℝ] Clf(ℝ^2, x^2+y^2)_+`, with
  `clfR_equiv_even_ι` (the generator `e` of `Clf(ℝ,x^2)` goes to `i_1 i_2`), bundled in
  `exCEvenH`.

## Conventions and divergences
* The paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)` (`Clf q`);
  `Clf(ℝ^2, x^2+y^2)` is `𝒞_3 = CliffNum 3` of `ExCliffordNumbers.lean`, and its even part
  `Clf(…)_+` is Mathlib's `CliffordAlgebra.even (-(fForm 2))`.
* `ℍ_+` is read as the image of `Clf(ℝ^2, x^2+y^2)_+` in `ℍ` under the isomorphism
  `𝒞_3 ≅ ℍ` of the paper (`i_1 ↦ i, i_2 ↦ j`), and `ℝ[k]` as `Algebra.adjoin ℝ {k}`.
* The equality signs `Clf(ℝ,x^2) = ℂ` and `Clf(…)_+ = ℍ_+` are formalized as isomorphisms.

## AI statement
Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as a
lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. Statements and proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.ExCEvenH

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Intro.CliffordNumbers
open scoped Quaternion

/-- `Clf(ℝ, x^2)` (paper convention: the generator squares to `-1`). -/
abbrev ClfR : Type := Clf (QuadraticMap.sq : QuadraticForm ℝ ℝ)

/-- **`Clf(ℝ, x^2) = ℂ`** (Mathlib's `CliffordAlgebraComplex.equiv`). -/
noncomputable def clfR_equiv : ClfR ≃ₐ[ℝ] ℂ := CliffordAlgebraComplex.equiv

theorem clfR_equiv_ι (r : ℝ) : clfR_equiv (clfι _ r) = r • Complex.I :=
  CliffordAlgebraComplex.toComplex_ι r

/-- The quaternion `k`. -/
def hk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- `k = ij`. -/
theorem hk_eq : hk = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [hk]

theorem hk_mul_hk : hk * hk = -1 := by
  ext <;> simp [hk]

/-- The isomorphism `𝒞_3 = Clf(ℝ^2, x^2+y^2) ≅ ℍ` sends `v = (a,b)` to `a i + b j`. -/
theorem three_equiv_ι (v : Fin 2 → ℝ) :
    cliffNum_three_equiv (clfι (fForm (3 - 1)) v) = (⟨0, v 0, v 1, 0⟩ : ℍ[ℝ]) := by
  simp [cliffNum_three_equiv, CliffordAlgebra.equivOfIsometry, LinearEquiv.piFinTwo]
  exact ⟨rfl, rfl⟩

theorem three_equiv_gen0 : cliffNum_three_equiv (gen 3 0) = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
  rw [gen, three_equiv_ι]; ext <;> simp

theorem three_equiv_gen1 : cliffNum_three_equiv (gen 3 1) = (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
  rw [gen, three_equiv_ι]; ext <;> simp

theorem mem_even_iff {x : CliffNum 3} : x ∈ even (-(fForm 2)) ↔ x ∈ evenOdd (-(fForm 2)) 0 := by
  rw [← even_toSubmodule]; rfl

/-- **`Clf(ℝ^2, x^2+y^2)_+ = ℍ_+ = ℝ[k]`**: the image of the even part in `ℍ` is `ℝ[k]`. -/
theorem even_map_eq :
    (even (-(fForm 2))).map (cliffNum_three_equiv : CliffNum 3 →ₐ[ℝ] ℍ[ℝ]) =
      Algebra.adjoin ℝ {hk} := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ evenOdd (-(fForm 2)) 0 := mem_even_iff.mp hx
    clear hx
    change cliffNum_three_equiv x ∈ _
    induction x, hx' using even_induction with
    | algebraMap r =>
      simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℝ {hk}) r
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy
    | ι_mul_ι_mul m₁ m₂ x _ ih =>
      rw [map_mul, map_mul]
      refine mul_mem ?_ ih
      have h : cliffNum_three_equiv (clfι (fForm (3 - 1)) m₁) *
          cliffNum_three_equiv (clfι (fForm (3 - 1)) m₂) =
          algebraMap ℝ ℍ[ℝ] (-(m₁ 0 * m₂ 0 + m₁ 1 * m₂ 1)) +
            (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) • hk := by
        rw [three_equiv_ι, three_equiv_ι]
        ext <;> simp [hk]
        ring
      change cliffNum_three_equiv (clfι (fForm (3 - 1)) m₁) *
          cliffNum_three_equiv (clfι (fForm (3 - 1)) m₂) ∈ _
      rw [h]
      exact add_mem (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  · refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨gen 3 0 * gen 3 1, ?_, ?_⟩)
    · exact mem_even_iff.mpr (ι_mul_ι_mem_evenOdd_zero _ _ _)
    · change cliffNum_three_equiv (gen 3 0 * gen 3 1) = hk
      rw [map_mul, three_equiv_gen0, three_equiv_gen1]
      exact hk_eq.symm

/-- `ℝ[k] = ℝ + ℝk`. -/
theorem adjoin_k_toSubmodule :
    Subalgebra.toSubmodule (Algebra.adjoin ℝ {hk}) = Submodule.span ℝ {1, hk} := by
  apply le_antisymm
  · rw [← Complex.range_liftAux hk hk_mul_hk]
    rintro _ ⟨z, rfl⟩
    change Complex.liftAux hk hk_mul_hk z ∈ _
    rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact (Algebra.adjoin ℝ {hk}).one_mem
    · exact Algebra.subset_adjoin rfl

/-- `ℂ ≅ ℝ[k]`, `i ↦ k`. -/
noncomputable def complexEquivAdjoin : ℂ ≃ₐ[ℝ] Algebra.adjoin ℝ {hk} :=
  (AlgEquiv.ofInjective (Complex.liftAux hk hk_mul_hk)
      (Complex.liftAux hk hk_mul_hk).toRingHom.injective).trans
    (Subalgebra.equivOfEq _ _ (Complex.range_liftAux hk hk_mul_hk))

/-- `Clf(ℝ^2, x^2+y^2)_+ ≅ ℍ_+ = ℝ[k]`. -/
noncomputable def evenEquivAdjoin : even (-(fForm 2)) ≃ₐ[ℝ] Algebra.adjoin ℝ {hk} :=
  (cliffNum_three_equiv.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ even_map_eq)

/-- **`Clf(ℝ, x^2) = ℂ ≅ Clf(ℝ^2, x^2+y^2)_+`** (L2107-2110). -/
noncomputable def clfR_equiv_even : ClfR ≃ₐ[ℝ] even (-(fForm 2)) :=
  clfR_equiv.trans (complexEquivAdjoin.trans evenEquivAdjoin.symm)

theorem complexEquivAdjoin_I : (complexEquivAdjoin Complex.I : ℍ[ℝ]) = hk := by
  show Complex.liftAux hk hk_mul_hk Complex.I = hk
  exact Complex.liftAux_apply_I _ _

/-- The generator of `Clf(ℝ, x^2)` goes to `i_1 i_2`. -/
theorem clfR_equiv_even_ι :
    (clfR_equiv_even (clfι _ 1) : CliffNum 3) = gen 3 0 * gen 3 1 := by
  apply cliffNum_three_equiv.injective
  rw [map_mul, three_equiv_gen0, three_equiv_gen1, ← hk_eq]
  have h1 : (evenEquivAdjoin (clfR_equiv_even (clfι _ 1)) : ℍ[ℝ]) =
      cliffNum_three_equiv (clfR_equiv_even (clfι _ 1)) := rfl
  rw [← h1]
  have h2 : evenEquivAdjoin (clfR_equiv_even (clfι _ 1)) = complexEquivAdjoin Complex.I := by
    rw [clfR_equiv_even, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
      clfR_equiv_ι, one_smul]
  rw [h2, complexEquivAdjoin_I]
/-- **Example L2107-2110**, bundled: `Clf(ℝ,x^2) ≅ ℂ`, `ℂ ≅ Clf(ℝ^2,x^2+y^2)_+`, the image of
`Clf(ℝ^2,x^2+y^2)_+` in `ℍ` is `ℝ[k] = ℝ + ℝk` with `k = ij`, and `ℂ ≅ ℝ[k]`. -/
theorem exCEvenH :
    Nonempty (ClfR ≃ₐ[ℝ] ℂ) ∧ Nonempty (ℂ ≃ₐ[ℝ] even (-(fForm 2))) ∧
    (even (-(fForm 2))).map (cliffNum_three_equiv : CliffNum 3 →ₐ[ℝ] ℍ[ℝ]) =
      Algebra.adjoin ℝ {hk} ∧
    Subalgebra.toSubmodule (Algebra.adjoin ℝ {hk}) = Submodule.span ℝ {1, hk} ∧
    hk = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ ∧
    Nonempty (ℂ ≃ₐ[ℝ] Algebra.adjoin ℝ {hk}) :=
  ⟨⟨clfR_equiv⟩, ⟨clfR_equiv.symm.trans clfR_equiv_even⟩, even_map_eq, adjoin_k_toSubmodule,
    hk_eq, ⟨complexEquivAdjoin⟩⟩

end CliffAuto.Clifford.ExCEvenH
