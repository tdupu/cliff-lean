import CliffAuto.Orders.EuclideanOrders

/-!
# `prop:lipschitz-euclidean`: the Lipschitz and Hurwitz orders are Clifford-Euclidean

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:lipschitz-euclidean` (L6381-6382, proof L6383-6385), in §`S:hamilton` (L6369-6378).
Main declaration: `CliffAuto.CasesSmall.LipschitzEuclidean.lipschitz_euclidean`; also
`isOrder_lipschitz`, `isOrder_hurwitz`, `starStable_lipschitz`, `starStable_hurwitz`,
`rhoLambdaC_bot_lt_two`.

The ambient algebra is `K = Clf(ℚ², x² + y²) = (-1,-1 / ℚ)` in the convention of
`Orders/EuclideanOrders.lean` (`sumSq 2`). Products of `1, i, j, ζ` are computed through
the algebra isomorphism `eH : K ≃ ℍ[ℚ]` (Mathlib's `CliffordAlgebraQuaternion.equiv`); this
shows `ℤ[i, j] ⊆ 𝒪₃ ⊆ ℤ⟨1, i, j, ζ⟩`, which gives finite generation. The proof then follows
the paper through `EuclideanOrders.two_mul_coveringRadius_le` and
`CoveringRadius.small_covering_radius_euclidean`. The quaternion model
`CasesSmall/Hamilton.lean` is not imported: its orders live in `ℍ[ℚ]`, not in `Clf`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The Lean
statement is an AI translation of the manuscript statement; the proof was produced by the
agent and is checked by Lean. No human has reviewed this file yet. Responsibility for the
mathematics remains with the human authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.LipschitzEuclidean

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.CoveringRadius
  CliffAuto.Orders.EuclideanOrders Quaternion

/-- The form `q(x, y) = x² + y²` on `ℚ²`; `Clf(ℚ², q) = ℚ[i, j] = (-1, -1 / ℚ)`. -/
noncomputable abbrev q2 : QuadraticForm ℚ (Fin 2 → ℚ) := sumSq 2

/-- `K = (-1, -1 / ℚ) = Clf(ℚ², x² + y²)`. -/
abbrev K := Clf q2

/-- `i = i_1`. -/
noncomputable def qi : K := clfι q2 (Pi.single 0 1)

/-- `j = i_2`. -/
noncomputable def qj : K := clfι q2 (Pi.single 1 1)

/-- `ζ = (1 + i + j + k)/2`, `k = ij`. -/
noncomputable def ζ : K := (1 / 2 : ℚ) • (1 + qi + qj + qi * qj)

/-- The isometry `(ℚ², -(x² + y²)) ≅ (ℚ × ℚ, -x² - y²)` of Mathlib's quaternion model. -/
noncomputable def isoQ :
    (-q2).IsometryEquiv (CliffordAlgebraQuaternion.Q (-1 : ℚ) (-1)) where
  toLinearEquiv := LinearEquiv.finTwoArrow ℚ ℚ
  map_app' v := by
    simp [Fin.sum_univ_two]
    ring

/-- `K ≅ ℍ[ℚ]`, `i ↦ i`, `j ↦ j`. -/
noncomputable def eH : K ≃ₐ[ℚ] ℍ[ℚ] :=
  (equivOfIsometry isoQ).trans CliffordAlgebraQuaternion.equiv

theorem eH_ι (v : Fin 2 → ℚ) : eH (clfι q2 v) = ⟨0, v 0, v 1, 0⟩ := by
  show CliffordAlgebraQuaternion.equiv (map isoQ.toIsometry (ι _ v)) = _
  rw [map_apply_ι]
  simp only [CliffordAlgebraQuaternion.equiv_apply, CliffordAlgebraQuaternion.toQuaternion_ι]
  rfl

theorem eH_qi : eH qi = ⟨0, 1, 0, 0⟩ := by simp [qi, eH_ι]
theorem eH_qj : eH qj = ⟨0, 0, 1, 0⟩ := by simp [qj, eH_ι]
theorem eH_ζ : eH ζ = ⟨1/2, 1/2, 1/2, 1/2⟩ := by
  simp only [ζ, map_smul, map_add, map_mul, map_one, eH_qi, eH_qj]
  ext <;> simp


/-! ### The orders -/

/-- The Lipschitz order `ℤ[i, j]`. -/
noncomputable def lipschitz : Subring K := Subring.closure {qi, qj}

/-- The Hurwitz order `𝒪₃ = ℤ[i, j, ζ]`. -/
noncomputable def hurwitz : Subring K := Subring.closure {qi, qj, ζ}

/-- The `ℤ`-span of `1, i, j, ζ`. -/
noncomputable def M : Submodule ℤ K := Submodule.span ℤ {1, qi, qj, ζ}

theorem mem_M_of_eH (x : K) (a b c d : ℤ)
    (h : eH x = ⟨a + d / 2, b + d / 2, c + d / 2, d / 2⟩) : x ∈ M := by
  have hx : x = a • (1 : K) + b • qi + c • qj + d • ζ := by
    apply eH.injective
    rw [h]
    simp only [map_add, map_zsmul, map_one, eH_qi, eH_qj, eH_ζ]
    ext <;> simp <;> ring
  rw [hx]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Compute a product of `1, i, j, ζ` in `ℍ[ℚ]`. -/
macro "qtac" : tactic =>
  `(tactic| (simp only [map_mul, map_one, eH_qi, eH_qj, eH_ζ]; ext <;> norm_num))

theorem basis_mul_mem {x y : K} (hx : x ∈ ({1, qi, qj, ζ} : Set K))
    (hy : y ∈ ({1, qi, qj, ζ} : Set K)) : x * y ∈ M := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact mem_M_of_eH _ 1 0 0 0 (by qtac)
  · exact mem_M_of_eH _ 0 1 0 0 (by qtac)
  · exact mem_M_of_eH _ 0 0 1 0 (by qtac)
  · exact mem_M_of_eH _ 0 0 0 1 (by qtac)
  · exact mem_M_of_eH _ 0 1 0 0 (by qtac)
  · exact mem_M_of_eH _ (-1) 0 0 0 (by qtac)
  · exact mem_M_of_eH _ (-1) (-1) (-1) 2 (by qtac)
  · exact mem_M_of_eH _ (-1) 0 (-1) 1 (by qtac)
  · exact mem_M_of_eH _ 0 0 1 0 (by qtac)
  · exact mem_M_of_eH _ 1 1 1 (-2) (by qtac)
  · exact mem_M_of_eH _ (-1) 0 0 0 (by qtac)
  · exact mem_M_of_eH _ 0 1 1 (-1) (by qtac)
  · exact mem_M_of_eH _ 0 0 0 1 (by qtac)
  · exact mem_M_of_eH _ 0 1 1 (-1) (by qtac)
  · exact mem_M_of_eH _ (-1) (-1) 0 1 (by qtac)
  · exact mem_M_of_eH _ (-1) 0 0 1 (by qtac)

theorem M_mul_mem {x y : K} (hx : x ∈ M) (hy : y ∈ M) : x * y ∈ M := by
  have h : M * M ≤ M := by
    rw [M, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact basis_mul_mem hx hy
  exact h (Submodule.mul_mem_mul hx hy)

/-- `M` as a subring. -/
noncomputable def MSub : Subring K where
  carrier := M
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  neg_mem' := M.neg_mem
  mul_mem' := M_mul_mem
  one_mem' := Submodule.subset_span (by simp)

theorem hurwitz_le_MSub : hurwitz ≤ MSub :=
  Subring.closure_le.2 (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    exact Submodule.subset_span (by rcases hx with rfl | rfl | rfl <;> simp))

theorem lipschitz_le_hurwitz : lipschitz ≤ hurwitz :=
  Subring.closure_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

theorem qi_mem_lipschitz : qi ∈ lipschitz := Subring.subset_closure (by simp)
theorem qj_mem_lipschitz : qj ∈ lipschitz := Subring.subset_closure (by simp)

/-! ### Orders containing `i, j` and contained in `𝒪₃` -/

/-- `ι(w) = w_1 i + w_2 j`. -/
theorem clfι_eq (w : Fin 2 → ℚ) : clfι q2 w = w 0 • qi + w 1 • qj := by
  have hw : w = w 0 • (Pi.single 0 1 : Fin 2 → ℚ) + w 1 • Pi.single 1 1 := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hw]
  simp [qi, qj]

section Between

variable {O : Subring K} (hi : qi ∈ O) (hj : qj ∈ O)
include hi hj

theorem adjoin_eq_top : Algebra.adjoin ℚ (O : Set K) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← CliffordAlgebra.adjoin_range_ι]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨w, rfl⟩
  change clfι q2 w ∈ _
  rw [clfι_eq w]
  exact add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin hi) _)
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin hj) _)

theorem isOrder_of_le (hle : O ≤ hurwitz) : IsOrder O := by
  refine ⟨?_, adjoin_eq_top hi hj⟩
  have hfg : M.FG := Submodule.fg_span (Set.toFinite _)
  have h : (O.toAddSubgroup.toIntSubmodule).FG :=
    Submodule.FG.of_le hfg (fun x hx => hurwitz_le_MSub (hle hx))
  exact (Submodule.fg_iff_addSubgroup_fg _).1 h

/-- Integral Clifford vectors `a + b i + c j`, `a, b, c ∈ ℤ`, lie in `O`. -/
theorem vec_int_mem (a : ℤ) (w : Fin 2 → ℤ) :
    vecMap q2 ((a : ℚ), fun j => (w j : ℚ)) ∈ O := by
  rw [vecMap_apply, clfι_eq _]
  simp only [Int.cast_smul_eq_zsmul, map_intCast]
  exact add_mem (intCast_mem _ _) (add_mem (zsmul_mem hi _) (zsmul_mem hj _))

/-- `½ Λ_{0} = ℤ³ ⊆ Vec(O)`. -/
theorem halfPt_mem (c : Fin 3 → ℤ)
    (hc : c ∈ LambdaC (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) :
    vecMap q2 (halfPt c) ∈ O := by
  have h2 : ∀ j, (2 : ℤ) ∣ c j := by
    intro j
    have := congrFun ((Submodule.mem_bot (ZMod 2)).1 hc) j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  choose m hm using h2
  have e : halfPt c = ((m 0 : ℚ), fun j => ((m j.succ : ℤ) : ℚ)) := by
    simp only [halfPt, hm]
    push_cast
    ext <;> simp
  rw [e]
  exact vec_int_mem hi hj _ _

end Between

/-! ### The covering radius of `ℤ³` -/

/-- `ρ(Λ_{0}) = ρ(2ℤ³) ≤ √3 < 2`. -/
theorem rhoLambdaC_bot_lt_two :
    rhoLambdaC (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) < 2 := by
  have h3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.sqrt 3)) ?_ ?_
  · refine iSup_le fun y => ?_
    let c : Fin 3 → ℤ := fun j => 2 * round (y j / 2)
    have hc : c ∈ LambdaC (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := by
      refine (Submodule.mem_bot (ZMod 2)).2 (funext fun j => ?_)
      simp only [c, Int.cast_mul, Pi.zero_apply]
      rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
    refine le_trans (iInf₂_le c hc) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    have hj : ∀ j, (y j - c j) ^ 2 ≤ 1 := by
      intro j
      have h := abs_sub_round (y j / 2)
      have : |y j - c j| ≤ 1 := by
        simp only [c, Int.cast_mul, Int.cast_ofNat]
        have : y j - 2 * (round (y j / 2) : ℝ) = 2 * (y j / 2 - round (y j / 2)) := by ring
        rw [this, abs_mul, abs_two]
        linarith
      nlinarith [abs_nonneg (y j - c j), sq_abs (y j - c j)]
    calc ∑ j, (y j - c j) ^ 2 ≤ ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun j _ => hj j
      _ = 3 := by simp
  · rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact h3

/-! ### `*`-stability -/

/-- The subring `{x : x^* ∈ O}`. -/
noncomputable def transposePre (O : Subring K) : Subring K where
  carrier := {x | transpose q2 x ∈ O}
  mul_mem' {x y} hx hy := by
    change transpose q2 (x * y) ∈ O
    rw [transpose_mul]; exact O.mul_mem hy hx
  one_mem' := by
    change transpose q2 1 ∈ O
    rw [show transpose q2 (1 : K) = 1 from reverse.map_one]; exact O.one_mem
  add_mem' {x y} hx hy := by
    change transpose q2 (x + y) ∈ O
    rw [map_add]; exact O.add_mem hx hy
  zero_mem' := by
    change transpose q2 0 ∈ O
    rw [map_zero]; exact O.zero_mem
  neg_mem' {x} hx := by
    change transpose q2 (-x) ∈ O
    rw [map_neg]; exact O.neg_mem hx

theorem starStable_closure {S : Set K} (hS : ∀ x ∈ S, transpose q2 x ∈ Subring.closure S) :
    StarStable q2 (Subring.closure S) := fun _ hx =>
  (Subring.closure_le (t := transposePre (Subring.closure S)) |>.2 hS) hx

theorem transpose_qi : transpose q2 qi = qi := transpose_ι _ _
theorem transpose_qj : transpose q2 qj = qj := transpose_ι _ _

/-- `ζ^* = (1 + i + j - k)/2 = 1 + i + j - ζ`. -/
theorem transpose_ζ : transpose q2 ζ = 1 + qi + qj - ζ := by
  have h : transpose q2 ζ = (1 / 2 : ℚ) • (1 + qi + qj + qj * qi) := by
    rw [ζ, map_smul, map_add, map_add, map_add, transpose_mul, transpose_qi, transpose_qj,
      show transpose q2 (1 : K) = 1 from reverse.map_one]
  rw [h]
  apply eH.injective
  simp only [map_smul, map_add, map_sub, map_mul, map_one, eH_qi, eH_qj, eH_ζ]
  ext <;> norm_num

theorem starStable_lipschitz : StarStable q2 lipschitz := by
  refine starStable_closure fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [transpose_qi]; exact qi_mem_lipschitz
  · rw [transpose_qj]; exact qj_mem_lipschitz

theorem qi_mem_hurwitz : qi ∈ hurwitz := Subring.subset_closure (by simp)
theorem qj_mem_hurwitz : qj ∈ hurwitz := Subring.subset_closure (by simp)
theorem ζ_mem_hurwitz : ζ ∈ hurwitz := Subring.subset_closure (by simp)

theorem starStable_hurwitz : StarStable q2 hurwitz := by
  refine starStable_closure fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [transpose_qi]; exact qi_mem_hurwitz
  · rw [transpose_qj]; exact qj_mem_hurwitz
  · rw [transpose_ζ]
    exact sub_mem (add_mem (add_mem (one_mem _) qi_mem_hurwitz) qj_mem_hurwitz) ζ_mem_hurwitz

/-! ### Main theorem -/

/-- The conclusion of `thm:small-covering-radius-euclidean` for an order `O` of `K`: the norm
`N(x) = x x̄` on `O^mon` is `ℕ`-valued, equals `|x|²` on `Vec(O)`, and `O` is (right)
Clifford-Euclidean for `N`. -/
def CliffordEuclideanForNorm (O : Subring K) : Prop :=
  ∃ N : K → ℕ,
    (∀ x ∈ O, x ∈ cliffordMonoid q2 → x * bar q2 x = algebraMap ℚ K (N x)) ∧
    (∀ l : ℚ × (Fin 2 → ℚ), vecMap q2 l ∈ O → (N (vecMap q2 l) : ℚ) = vecForm q2 l) ∧
    IsRightCliffordEuclideanWith q2 O N

/-- Any `*`-stable subring `O` with `ℤ[i, j] ⊆ O ⊆ 𝒪₃` is an order with `Vec(O) ⊇ ℤ³`,
`ρ(Vec(O)) ≤ √3/2 < 1`, hence Clifford-Euclidean for the norm. -/
theorem cliffordEuclidean_of_between {O : Subring K} (hi : qi ∈ O) (hj : qj ∈ O)
    (hle : O ≤ hurwitz) (hstar : StarStable q2 O) : CliffordEuclideanForNorm O := by
  have hC : ∀ c ∈ LambdaC (⊥ : Submodule (ZMod 2) (Fin (2 + 1) → ZMod 2)),
      vecMap (sumSq 2) (halfPt c) ∈ O := fun c hc => halfPt_mem hi hj c hc
  have h2 : 2 * coveringRadius q2 O < 2 * 1 :=
    lt_of_le_of_lt (two_mul_coveringRadius_le hC) (by simpa using rhoLambdaC_bot_lt_two)
  have hρ1 : coveringRadius q2 O < 1 :=
    (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).1 h2
  exact small_covering_radius_euclidean q2 sumSq_pos (isOrder_of_le hi hj hle) hstar hρ1

/-- `prop:lipschitz-euclidean` (`cliff-revised-revision-01-auto.tex`, L6381-6382):

"The Lipschitz order `ℤ[i,j]` and Hurwitz order `𝒪₃` are Clifford-Euclidean for the norm."

Formalized as: in `K = (-1,-1 / ℚ) = Clf(ℚ², x² + y²)` (Mathlib's
`CliffordAlgebra (-(x² + y²))`, generators `i = ι(e₁)`, `j = ι(e₂)`, `i² = j² = -1`), the
subrings `lipschitz = ℤ[i, j]` and `hurwitz = ℤ[i, j, ζ]`, `ζ = (1 + i + j + ij)/2`, both
satisfy `CliffordEuclideanForNorm`: there is a norm `N : O^mon → ℕ` with `x x̄ = N(x)`,
`N = |·|²` on `Vec(O)`, for which `O` is right Clifford-Euclidean
(`IsRightCliffordEuclideanWith`, `def:clifford-euclidean`). Both are also orders
(`isOrder_lipschitz`, `isOrder_hurwitz`).

Proof (the paper's, L6384-6385): both orders are `*`-stable and `Vec ⊇ ℤ³` (the paper has
equality; only the inclusion is used), so `ρ(Vec(O)) ≤ ρ(ℤ³) = √3/2 < 1` (bounded here through
`two_mul_coveringRadius_le` with the zero code, `ρ(2ℤ³) ≤ √3 < 2`), and
`thm:small-covering-radius-euclidean` applies.

Divergences / conventions:
* "Clifford-Euclidean for the norm" is read exactly as in
  `CoveringRadius.small_covering_radius_euclidean`: right Clifford-Euclidean
  (`def:clifford-euclidean`) for the norm `N(x) = x x̄`; see the divergences recorded there.
* `ℤ[i, j]` and `ℤ[i, j, ζ]` are `Subring.closure`s in `K`; `ζ = (1 + i + j + k)/2` with
  `k = ij` (L6374-6375). The identification `K ≅ ℍ[ℚ]` (`eH`) is used only to compute products. -/
theorem lipschitz_euclidean :
    CliffordEuclideanForNorm lipschitz ∧ CliffordEuclideanForNorm hurwitz :=
  ⟨cliffordEuclidean_of_between qi_mem_lipschitz qj_mem_lipschitz lipschitz_le_hurwitz
      starStable_lipschitz,
    cliffordEuclidean_of_between qi_mem_hurwitz qj_mem_hurwitz le_rfl starStable_hurwitz⟩

theorem isOrder_lipschitz : IsOrder lipschitz :=
  isOrder_of_le qi_mem_lipschitz qj_mem_lipschitz lipschitz_le_hurwitz

theorem isOrder_hurwitz : IsOrder hurwitz :=
  isOrder_of_le qi_mem_hurwitz qj_mem_hurwitz le_rfl

end CliffAuto.CasesSmall.LipschitzEuclidean

