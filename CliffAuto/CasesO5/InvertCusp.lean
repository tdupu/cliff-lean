import CliffAuto.Algorithms.TidyCusp
import CliffAuto.Algorithms.L5750
import CliffAuto.CasesSmall.L6395
import CliffAuto.Clifford.GL2Short

/-!
# `invert-cusp-o5`: the tidy cusp `σ/2` of `O_{5,!}` and the generator `γ₁`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`invert-cusp-o5`, line 7737 (§`sec:c5-oddball`, "Generators"), with `def:tidy` (line 5819),
`def:ms-tidy` (line 5841) and `prop:cross-tidy-cusp` (line 5854).

Main declarations:
* `IntTidy`: the integral `def:tidy` (`λ ∈ Vec(O)`, `μ ∈ ℤ`, `λ̄λ = N ∈ ℤ`,
  `N mod μ ∈ {±1}`), with `IntTidy.ε` (the mod-`μ` rule), `IntTidy.c` (`λ̄λ - cμ = ε`,
  `IntTidy.N_sub_c_mul`, unique by `IntTidy.c_unique`), and `IntTidy.toTidy` / `IntTidy.tidy`:
  the integral notion implies the real relaxation `TidyCusp.Tidy`.
* `Ms_isSL2` (`M_s ∈ SL_2(C_n)` for every real tidy cusp) and `IntTidy.Ms_isSL2O`
  (`rem:need-integers-for-sl2`: `M_s ∈ SL_2(O)` when `s` is integrally tidy and `λ̄ ∈ O`).
* `invert_cusp_o5`: the proposition.

Reused: `Algorithms/TidyCusp.lean` (`Tidy`, `Tidy.Ms_eq`, `Tidy.cross_tidy_cusp`, `Tidy.hemi`),
`Algorithms/L5750.lean` (`act`, `act_eq_of_vec`, `act_comp`, `isSL2O_mul`),
`Orders/ClosedUnderConj.lean` (`IsSL2`, `IsSL2O`), `CasesSmall/L6395.lean` (`inMon_vec`) and
`Clifford/GL2.lean` (`mul_algebraMap_eq_smul`). `Clifford/GL2Short.lean` is imported but none of
its results is needed: the matrices here are checked directly against `eqn:clifford-algebraic`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.CasesO5.InvertCusp

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Algorithms.TidyCusp CliffAuto.Domains.BubbleDomain

noncomputable section

/-! ### The integral `def:tidy` -/

/-- `def:tidy` (line 5819) with its integrality: `λ ∈ Vec(O)`, `μ ∈ ℤ` (nonzero), and
`λ̄λ = N ∈ ℤ` with `N mod μ ∈ {±1}`. -/
structure IntTidy {p : ℕ} (O : Subring (C p)) where
  lam : E p
  lam_mem : vec p lam ∈ O
  μ : ℤ
  hμ : μ ≠ 0
  N : ℤ
  hN : normSq lam = N
  hmod : N ≡ 1 [ZMOD μ] ∨ N ≡ -1 [ZMOD μ]

namespace IntTidy

variable {p : ℕ} {O : Subring (C p)} (T : IntTidy O)

open Classical in
/-- `ε = 1` if `λ̄λ ≡ 1 mod μ` and `ε = -1` otherwise (`def:tidy`). -/
def ε : ℤ := if T.N ≡ 1 [ZMOD T.μ] then 1 else -1

/-- The integer `c` with `λ̄λ - cμ = ε` (`def:tidy`). -/
def c : ℤ := (T.N - T.ε) / T.μ

theorem ε_cases : T.ε = 1 ∨ T.ε = -1 := by
  unfold ε; split_ifs <;> simp

theorem dvd_N_sub_ε : T.μ ∣ T.N - T.ε := by
  unfold ε
  split_ifs with h
  · exact h.symm.dvd
  · exact (T.hmod.resolve_left h).symm.dvd

theorem N_sub_c_mul : T.N - T.c * T.μ = T.ε := by
  rw [c, Int.ediv_mul_cancel T.dvd_N_sub_ε]; ring

/-- `c` is the unique integer with `λ̄λ - cμ = ε`. -/
theorem c_unique {c' : ℤ} (h : T.N - c' * T.μ = T.ε) : c' = T.c := by
  have h2 := T.N_sub_c_mul
  have : (c' - T.c) * T.μ = 0 := by linear_combination h2 - h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right T.hμ)

/-- An integral tidy cusp gives the real data `Tidy` of `TidyCusp.lean`, with the same `λ`,
`μ`, and with the `c` and `ε` of `def:tidy`. -/
def toTidy : Tidy p where
  lam := T.lam
  μ := T.μ
  c := T.c
  ε := T.ε
  hμ := by exact_mod_cast T.hμ
  hε := by rcases T.ε_cases with h | h <;> simp [h]
  htidy := by rw [T.hN]; exact_mod_cast T.N_sub_c_mul

/-- The integral `def:tidy` implies the real relaxation `Tidy`. -/
theorem tidy : ∃ T' : Tidy p, T'.lam = T.lam ∧ T'.μ = T.μ ∧ T'.c = T.c ∧ T'.ε = T.ε :=
  ⟨T.toTidy, rfl, rfl, rfl, rfl⟩

end IntTidy

/-! ### `M_s` of a tidy cusp is in `SL_2` (and in `SL_2(O)` in the integral case) -/

local notation "gact" => CliffAuto.Algorithms.L5750.act

theorem inMon_algebraMap {p : ℕ} (r : ℝ) : InMon (Q p) (algebraMap ℝ (C p) r) := by
  simpa [vec_apply] using CliffAuto.CasesSmall.L6395.inMon_vec (p := p) (r, 0)

theorem algebraMap_mem_Vec {p : ℕ} (r : ℝ) : algebraMap ℝ (C p) r ∈ Vec (Q p) := by
  simpa [vec_apply] using CliffAuto.Mobius.AffineMoebius.vec_mem_Vec (p := p) (r, 0)

/-- `M_s ∈ SL_2(C_n)` for every (real) tidy cusp. -/
theorem Ms_isSL2 {p : ℕ} (T : Tidy p) : IsSL2 (Q p) T.Ms := by
  have hb : bar (Q p) (vec p T.lam) = vec p (conjE T.lam) := (vec_conjE _).symm
  have hN := barvec_mul_vec T.lam
  have hε := T.ε_sq
  have ht := T.htidy
  rw [Tidy.Ms_eq]
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [hb, ← map_smul]; exact CliffAuto.CasesSmall.L6395.inMon_vec _
    · simpa using inMon_algebraMap (p := p) (T.ε * T.c)
    · simpa using inMon_algebraMap (p := p) T.μ
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [← map_neg]; exact CliffAuto.CasesSmall.L6395.inMon_vec _
  · simp only [pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      transpose, map_neg, reverse_vec, reverse.commutes]
    rw [smul_mul_assoc, mul_neg, hN, ← map_mul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_neg, neg_smul, neg_neg, smul_smul, ← sub_smul]
    rw [show T.ε * normSq T.lam - T.ε * T.c * T.μ = 1 by linear_combination T.ε * ht + hε,
      one_smul]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      transpose, reverse.commutes, mul_algebraMap_eq_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (CliffAuto.Mobius.AffineMoebius.vec_mem_Vec _))
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      transpose, map_neg, reverse_vec, algebraMap_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _
      (CliffAuto.Mobius.AffineMoebius.vec_mem_Vec _))

/-- `rem:need-integers-for-sl2`: for an integral tidy cusp with `λ̄ ∈ O`, `M_s ∈ SL_2(O)`. -/
theorem IntTidy.Ms_isSL2O {p : ℕ} {O : Subring (C p)} (T : IntTidy O)
    (hbar : bar (Q p) (vec p T.lam) ∈ O) : IsSL2O (Q p) O T.toTidy.Ms := by
  refine ⟨Ms_isSL2 _, fun i j => ?_⟩
  rw [Tidy.Ms_eq]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    change (-(T.ε : ℝ)) • _ ∈ O
    rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; exact zsmul_mem hbar _
  · change algebraMap ℝ (C p) ((T.ε : ℝ) * (T.c : ℝ)) ∈ O
    rw [← Int.cast_mul, map_intCast]; exact intCast_mem _ _
  · change algebraMap ℝ (C p) (T.μ : ℝ) ∈ O
    rw [map_intCast]; exact intCast_mem _ _
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact neg_mem T.lam_mem

/-! ### The oddball case: `σ = 1 + i₁ + i₂ + i₃ + i₄`, `s = σ/2` -/

/-- `σ = σ_+ = 1 + i₁ + i₂ + i₃ + i₄ ∈ V_5`. -/
def σ : E 4 := (1, fun _ => 1)

/-- `s = σ/2`. -/
def sPlus : E 4 := (1 / 2, fun _ => 1 / 2)

/-- Half of `σ_- = σ - 2 i₄ = 1 + i₁ + i₂ + i₃ - i₄`, the centre of `B(σ_- / 2)`. -/
def sMinus : E 4 := (1 / 2, ![1 / 2, 1 / 2, 1 / 2, -1 / 2])

/-- `i₄ ∈ C_5`. -/
def i4 : C 4 := clfι (Q 4) (Pi.single 3 1)

/-- The matrix `M_s = (-σ̄, 2; 2, -σ)`. -/
def msMat : Matrix (Fin 2) (Fin 2) (C 4) := !![-bar (Q 4) (vec 4 σ), 2; 2, -vec 4 σ]

/-- `π_{i₄} = (i₄, 0; 0, -i₄)`. -/
def piMat : Matrix (Fin 2) (Fin 2) (C 4) := !![i4, 0; 0, -i4]

/-- `τ₁ = (1, 1; 0, 1)`. -/
def tau1 : Matrix (Fin 2) (Fin 2) (C 4) := !![1, 1; 0, 1]

/-- `γ₁ = τ₁ π_{i₄} τ₁ M_s`. -/
def gamma1 : Matrix (Fin 2) (Fin 2) (C 4) := tau1 * piMat * tau1 * msMat

/-- The map `(x₀, …, x₄, t) ↦ (x₀, x₁, x₂, x₃, -x₄, t)` of `V_6`. -/
def flip4 (P : E 5) : E 5 := (P.1, fun i => if i = 3 then -P.2 i else P.2 i)

/-- The map `(x₀, …, x₄, t) ↦ (-x₀, x₁, x₂, x₃, -x₄, t)` of `V_6`. -/
def refl4 (P : E 5) : E 5 := (-P.1, fun i => if i = 3 then -P.2 i else P.2 i)

theorem normSq_σ : normSq σ = (5 : ℤ) := by
  simp [normSq, σ, Q_apply]; norm_num

/-- Integer points of `V_5` lie in any subring `O ∋ i₁, …, i₄`. -/
theorem vec_int_mem {O : Subring (C 4)} (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O)
    (m0 : ℤ) (m : Fin 4 → ℤ) : vec 4 ((m0 : ℝ), fun k => (m k : ℝ)) ∈ O := by
  have hw : (fun k => (m k : ℝ)) = ∑ k, (m k) • (Pi.single k (1 : ℝ) : W 4) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [vec_apply, hw, map_sum, map_intCast]
  refine add_mem (intCast_mem _ _) (sum_mem fun k _ => ?_)
  rw [map_zsmul]; exact zsmul_mem (hO k) _

theorem σ_mem {O : Subring (C 4)} (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) :
    vec 4 σ ∈ O := by
  simpa [σ] using vec_int_mem hO 1 (fun _ => 1)

theorem barσ_mem {O : Subring (C 4)} (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) :
    bar (Q 4) (vec 4 σ) ∈ O := by
  have h : conjE σ = (((1 : ℤ) : ℝ), fun _ => ((-1 : ℤ) : ℝ)) := by
    ext <;> simp [σ, conjE]
  rw [← vec_conjE, h]; exact vec_int_mem hO 1 (fun _ => -1)

/-- The cusp `s = σ/2` as an integral tidy cusp: `λ = σ`, `μ = 2`, `λ̄λ = 5`. -/
def sTidy (O : Subring (C 4)) (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) :
    IntTidy O where
  lam := σ
  lam_mem := σ_mem hO
  μ := 2
  hμ := by norm_num
  N := 5
  hN := normSq_σ
  hmod := Or.inl (by decide)

section Oddball

variable (O : Subring (C 4)) (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O)

theorem sTidy_ε : (sTidy O hO).ε = 1 := by
  rw [IntTidy.ε]
  split_ifs with h
  · rfl
  · exact absurd (by decide : (5 : ℤ) ≡ 1 [ZMOD 2]) h

theorem sTidy_c : (sTidy O hO).c = 2 := by
  rw [IntTidy.c, sTidy_ε]; show ((5 : ℤ) - 1) / 2 = 2; norm_num

theorem tT_ε : (sTidy O hO).toTidy.ε = 1 := by
  show ((sTidy O hO).ε : ℝ) = 1; rw [sTidy_ε]; norm_num

theorem tT_c : (sTidy O hO).toTidy.c = 2 := by
  show ((sTidy O hO).c : ℝ) = 2; rw [sTidy_c]; norm_num

theorem tT_μ : (sTidy O hO).toTidy.μ = 2 := by
  show ((2 : ℤ) : ℝ) = 2; norm_num

theorem tT_lam : (sTidy O hO).toTidy.lam = σ := rfl

theorem sTidy_s : (sTidy O hO).toTidy.s = sPlus := by
  rw [Tidy.s, tT_μ, tT_lam]
  ext <;> simp [σ, sPlus]

theorem sTidy_sVee : (sTidy O hO).toTidy.sVee = (-1 / 2, fun _ => 1 / 2) := by
  rw [Tidy.sVee, tT_μ, tT_ε, tT_lam]
  ext <;> simp [σ, conjE] <;> norm_num

theorem sTidy_Ms : (sTidy O hO).toTidy.Ms = msMat := by
  rw [Tidy.Ms_eq, tT_ε, tT_c, tT_μ, tT_lam]
  ext i j; fin_cases i <;> fin_cases j <;> simp [msMat] <;> exact map_ofNat _ 2

theorem sTidy_r : |((sTidy O hO).toTidy.μ)|⁻¹ = 1 / 2 := by
  rw [tT_μ]; norm_num

/-- `M_s ∈ SL_2(O)`. -/
theorem msMat_isSL2O (O : Subring (C 4))
    (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) : IsSL2O (Q 4) O msMat := by
  rw [← sTidy_Ms O hO]; exact (sTidy O hO).Ms_isSL2O (barσ_mem hO)

end Oddball

theorem topO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ (⊤ : Subring (C 4)) :=
  fun _ => Subring.mem_top _

theorem msMat_isSL2 : IsSL2 (Q 4) msMat := (msMat_isSL2O ⊤ topO).1

/-! ### `τ₁` and `π_{i₄}` -/

theorem tau1_isSL2 : IsSL2 (Q 4) tau1 := by
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · have h1 : InMon (Q 4) 1 := by simpa using inMon_algebraMap (p := 4) 1
    have h0 : InMon (Q 4) 0 := Or.inl rfl
    fin_cases i <;> fin_cases j
    all_goals simp only [tau1, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    all_goals assumption
  · simp [pseudodet, tau1, transpose]
  · simpa [tau1, transpose] using algebraMap_mem_Vec (p := 4) 1
  · simp [tau1, transpose]

theorem tau1_mem (O : Subring (C 4)) : ∀ i j, tau1 i j ∈ O := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [tau1, one_mem, zero_mem]

theorem i4_sq : i4 * i4 = -1 := by
  rw [i4, clfι_sq]; simp [Q_apply, Pi.single_apply]

theorem reverse_i4 : reverse i4 = i4 := reverse_ι _

theorem piMat_isSL2 : IsSL2 (Q 4) piMat := by
  have h1 : i4 = vec 4 (0, Pi.single 3 1) := by rw [vec_zero_w]; rfl
  have h2 : -i4 = vec 4 (0, -Pi.single 3 1) := by rw [vec_zero_w, map_neg]; rfl
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · simp only [piMat, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [h1]; exact CliffAuto.CasesSmall.L6395.inMon_vec _
    · simp [piMat]; exact Or.inl rfl
    · simp [piMat]; exact Or.inl rfl
    · simp only [piMat, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [h2]; exact CliffAuto.CasesSmall.L6395.inMon_vec _
  · simp [pseudodet, piMat, transpose, reverse_i4, i4_sq]
  · simp [piMat, transpose]
  · simp [piMat, transpose]

theorem piMat_mem {O : Subring (C 4)} (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) :
    ∀ i j, piMat i j ∈ O := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [piMat, zero_mem, hO 3, i4]

/-! ### The actions -/

theorem act_tau1 (y : E 5) (hy : 0 < ht y) : gact tau1 y = y + (1, 0) := by
  apply CliffAuto.Algorithms.L5750.act_eq_of_vec tau1_isSL2 hy
  rw [map_add, vec_one_zero]
  simp [gmap, tau1]

theorem act_pi (y : E 5) (hy : 0 < ht y) : gact piMat y = refl4 y := by
  apply CliffAuto.Algorithms.L5750.act_eq_of_vec piMat_isSL2 hy
  set u : W 5 := Pi.single 3 1 with hu_def
  have hu : incl 4 1 i4 = clfι (Q 5) u := by
    rw [incl_one, i4, step_ι]; congr 1; ext i; fin_cases i <;> rfl
  have hu2 : clfι (Q 5) u * clfι (Q 5) u = -1 := by
    rw [clfι_sq]; simp [u, Q_apply, Pi.single_apply]
  have hinv : Ring.inverse (-clfι (Q 5) u) = clfι (Q 5) u := by
    have h1 : -clfι (Q 5) u * clfι (Q 5) u = 1 := by rw [neg_mul, hu2, neg_neg]
    have h2 : clfι (Q 5) u * -clfι (Q 5) u = 1 := by rw [mul_neg, hu2, neg_neg]
    exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : (C 5)ˣ)
  have hG : piMat.map (incl 4 1) = !![clfι (Q 5) u, 0; 0, -clfι (Q 5) u] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piMat, hu]
  have e1 : clfι (Q 5) u * algebraMap ℝ (C 5) y.1 * clfι (Q 5) u =
      algebraMap ℝ (C 5) (-y.1) := by
    rw [← Algebra.commutes, mul_assoc, hu2]; simp
  have e2 : clfι (Q 5) u * clfι (Q 5) y.2 * clfι (Q 5) u = clfι (Q 5) (refl4 y).2 := by
    rw [ι_mul_ι_mul_ι]; congr 1; ext i
    fin_cases i <;>
      simp [refl4, u, QuadraticMap.polar, Q_apply, Fin.sum_univ_five, Pi.single_apply] <;> ring
  rw [hG, gmap]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, add_zero, zero_mul, zero_add, hinv]
  rw [vec_apply, vec_apply, mul_add, add_mul, e1, e2]
  rfl

theorem stepE_four (s : E 4) : stepE 4 s = (s.1, ![s.2 0, s.2 1, s.2 2, s.2 3, 0]) := by
  ext i
  · rfl
  · fin_cases i <;> rfl

/-- On `B(σ_+/2)`, `M_s(P) = P^∨ = (-x₀, x₁, …, x₄, t)`. -/
theorem act_ms (P : E 5) (hP : P ∈ Tidy.hemi sPlus (1 / 2)) : gact msMat P = (-P.1, P.2) := by
  have h := ((Tidy.cross_tidy_cusp (sTidy ⊤ topO).toTidy).1 P (by rw [sTidy_s, sTidy_r]; exact hP)).1
  have hdual : (sTidy ⊤ topO).toTidy.dualPt P = (-P.1, P.2) := by
    rw [Tidy.dualPt, sTidy_sVee, sTidy_s]
    ext i
    · simp [conjE, stepE, sPlus]; ring
    · simp [conjE, stepE, sPlus]
  rw [← sTidy_Ms ⊤ topO]
  exact CliffAuto.Algorithms.L5750.act_eq_of_vec (Ms_isSL2 _) hP.1 (by rw [← hdual]; exact h.symm)

theorem act_gamma1 (P : E 5) (hP : 0 < ht P) : gact gamma1 P = refl4 (gact msMat P) := by
  have top : ∀ g, IsSL2 (Q 4) g → IsSL2O (Q 4) ⊤ g := fun g hg => ⟨hg, fun _ _ => Subring.mem_top _⟩
  have hTP : IsSL2 (Q 4) (tau1 * piMat) :=
    (CliffAuto.Algorithms.L5750.isSL2O_mul (top _ tau1_isSL2) (top _ piMat_isSL2)).1
  have hA : IsSL2 (Q 4) (tau1 * piMat * tau1) :=
    (CliffAuto.Algorithms.L5750.isSL2O_mul (top _ hTP) (top _ tau1_isSL2)).1
  have hz := (CliffAuto.Algorithms.L5750.act_spec msMat_isSL2 hP).2.2.2
  set z := gact msMat P
  have hz1 : 0 < ht (z + (1, 0)) := by simpa [ht] using hz
  have hz2 : 0 < ht (refl4 (z + (1, 0))) := by simpa [ht, refl4] using hz
  rw [gamma1, ← CliffAuto.Algorithms.L5750.act_comp hA msMat_isSL2 hP,
    ← CliffAuto.Algorithms.L5750.act_comp hTP tau1_isSL2 hz, act_tau1 z hz,
    ← CliffAuto.Algorithms.L5750.act_comp tau1_isSL2 piMat_isSL2 hz1, act_pi _ hz1,
    act_tau1 _ hz2]
  ext i
  · simp [refl4]
  · simp [refl4]

theorem normSq_flip4 (P : E 5) :
    normSq (flip4 P - stepE 4 sMinus) = normSq (P - stepE 4 sPlus) := by
  rw [stepE_four, stepE_four]
  simp only [normSq, Q_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp [flip4, sMinus, sPlus]
  · fin_cases i <;> simp [flip4, sMinus, sPlus] <;> ring

theorem normSq_refl4 (P : E 5) :
    normSq (refl4 P - stepE 4 sMinus) = normSq (P - stepE 4 (-1 / 2, fun _ => 1 / 2)) := by
  rw [stepE_four, stepE_four]
  simp only [normSq, Q_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp [refl4, sMinus]; ring
  · fin_cases i <;> simp [refl4, sMinus] <;> ring

theorem flip4_flip4 (P : E 5) : flip4 (flip4 P) = P := by
  ext i
  · rfl
  · simp only [flip4]; split_ifs <;> simp

theorem height_flip4 (P : E 5) : height (flip4 P) = height P := by
  simp [height, flip4]

theorem height_refl4 (P : E 5) : height (refl4 P) = height P := by
  simp [height, refl4]

/-! ### The proposition -/

/-- **`invert-cusp-o5`** (auto tex `cliff-revised-revision-01-auto.tex`, label `invert-cusp-o5`,
line 7737):

> Let `σ = σ_+ = 1+i_1+i_2+i_3+i_4`, `σ_- = σ - 2i_4` and `s = σ/2`. The cusp `s` is tidy, and
> the matrix `M_s = (-σ̄ 2; 2 -σ)` of Definition `def:ms-tidy`, the matrix
> `π_{i_4} = (i_4 0; 0 -i_4)` and `τ_1` lie in `SL_2(O_{5,!})`. The element
> `γ_1 = τ_1 π_{i_4} τ_1 M_s` maps the hemisphere `B(σ_+/2)` onto `B(σ_- / 2)`, acting on it by
> `(x_0,…,x_4,t) ↦ (x_0,x_1,x_2,x_3,-x_4,t)`, and it maps the inside of `B(σ_+/2)` to the
> outside of `B(σ_- / 2)`.

Setting: `C_5 = (-1,-1,-1,-1 / ℝ)` is `C 4` (Mathlib's `CliffordAlgebra (-(x_1²+⋯+x_4²))`),
`V_5 = E 4` with coordinates `(x_0; x_1, …, x_4)`, and points of `ℋ^6 ⊂ V_6 = E 5` have height
`t = x_5` as last coordinate. `γ(P)` is `L5750.act γ P`, the coordinates of
`(aP + b)(cP + d)^{-1}` in `C_6`. `B(a)` is the hemisphere `Tidy.hemi a (1/2)` with centre `a`
and radius `1/2` (`= 1/|μ|`, `μ = 2`; the radius of `B(σ_±/2)` in `prop:zero-or-halves`);
inside/outside are `Tidy.hemiIn`/`Tidy.hemiOut`. `SL_2(O)` is `IsSL2O` (`def:clifford-bianchi-groups`,
`SL_2(C) ∩ M_2(O)`). Tidiness is the integral `def:tidy` (`IntTidy`: `λ ∈ Vec(O)`, `μ ∈ ℤ`,
`ε` by the mod-`μ` rule, `c ∈ ℤ`), which implies the real relaxation `Tidy` (`IntTidy.toTidy`,
`IntTidy.tidy`).

Statement, in order: (1) `s = σ/2` is tidy, as `sTidy O hO : IntTidy O` with `λ = σ`, `μ = 2`,
whose cusp is `s`, with `ε = 1` and `c = 2`; (2) its `M_s` (`def:ms-tidy`) is
`(-σ̄, 2; 2, -σ)`; (3) `M_s`, `π_{i_4}`, `τ_1 ∈ SL_2(O)`; (4) on `B(σ_+/2)`,
`γ_1(P) = (x_0, x_1, x_2, x_3, -x_4, t)`; (5) `γ_1(B(σ_+/2)) = B(σ_- / 2)`; (6)
`γ_1(inside of B(σ_+/2)) ⊆ outside of B(σ_- / 2)`.

Divergences:
* `O_{5,!}` is replaced by an arbitrary subring `O ⊆ C_5` containing `i_1, …, i_4` (hypothesis
  `hO`). `O_{5,!}` is such a subring: it contains `ℤ[i_1, …, i_4]` (proved for the blade model of
  `CasesLarge/C1111.lean`, `C1111.Λ₀_le`; that model is not linked to `C 4`). This is what the
  printed proof uses ("all entries lie in `ℤ[i_1,…,i_4]`"), so the statement is a
  generalization; the construction of `O_{5,!}` inside `C 4` is not formalized here.
* The orders live in the real algebra `C_5 = K ⊗ ℝ` rather than in `K = (-1,-1,-1,-1 / ℚ)`.
* "Onto" is the image equality (5); (6) is an inclusion ("maps … to"), as printed.
* `γ_1 ∈ SL_2(O)` is not part of the statement (it follows from (3) by `isSL2O_mul`). -/
theorem invert_cusp_o5 (O : Subring (C 4))
    (hO : ∀ j : Fin 4, clfι (Q 4) (Pi.single j 1) ∈ O) :
    ((sTidy O hO).lam = σ ∧ (sTidy O hO).μ = 2 ∧ (sTidy O hO).toTidy.s = sPlus ∧
      (sTidy O hO).ε = 1 ∧ (sTidy O hO).c = 2) ∧
    (sTidy O hO).toTidy.Ms = msMat ∧
    (IsSL2O (Q 4) O msMat ∧ IsSL2O (Q 4) O piMat ∧ IsSL2O (Q 4) O tau1) ∧
    (∀ P ∈ Tidy.hemi sPlus (1 / 2), gact gamma1 P = flip4 P) ∧
    gact gamma1 '' Tidy.hemi sPlus (1 / 2) = Tidy.hemi sMinus (1 / 2) ∧
    gact gamma1 '' Tidy.hemiIn sPlus (1 / 2) ⊆ Tidy.hemiOut sMinus (1 / 2) := by
  have hflip : ∀ P ∈ Tidy.hemi sPlus (1 / 2), gact gamma1 P = flip4 P := by
    intro P hP
    rw [act_gamma1 P hP.1, act_ms P hP]
    ext i
    · simp [refl4, flip4]
    · simp [refl4, flip4]
  refine ⟨⟨rfl, rfl, sTidy_s O hO, sTidy_ε O hO, sTidy_c O hO⟩, sTidy_Ms O hO,
    ⟨msMat_isSL2O O hO, ⟨piMat_isSL2, piMat_mem hO⟩, ⟨tau1_isSL2, tau1_mem O⟩⟩, hflip, ?_, ?_⟩
  · ext P'
    constructor
    · rintro ⟨P, hP, rfl⟩
      rw [hflip P hP]
      refine ⟨?_, ?_⟩
      · show 0 < height _; rw [height_flip4]; exact hP.1
      · rw [normSq_flip4]; exact hP.2
    · intro hP'
      refine ⟨flip4 P', ⟨?_, ?_⟩, ?_⟩
      · show 0 < height _; rw [height_flip4]; exact hP'.1
      · rw [← normSq_flip4, flip4_flip4]; exact hP'.2
      · rw [hflip _ ⟨by show 0 < height _; rw [height_flip4]; exact hP'.1,
          by rw [← normSq_flip4, flip4_flip4]; exact hP'.2⟩, flip4_flip4]
  · rintro _ ⟨P, hP, rfl⟩
    have h := (Tidy.cross_tidy_cusp (sTidy ⊤ topO).toTidy).2.2.1 P
      (by rw [sTidy_s, sTidy_r]; exact hP)
    obtain ⟨P', hP', hact⟩ := h
    rw [sTidy_sVee, sTidy_r] at hP'
    have hm : gact msMat P = P' := by
      rw [← sTidy_Ms ⊤ topO]
      exact CliffAuto.Algorithms.L5750.act_eq_of_vec (Ms_isSL2 _) hP.1 hact.symm
    rw [act_gamma1 P hP.1, hm]
    refine ⟨?_, ?_⟩
    · show 0 < height _; rw [height_refl4]; exact hP'.1
    · rw [normSq_refl4]; exact hP'.2

end
end CliffAuto.CasesO5.InvertCusp

