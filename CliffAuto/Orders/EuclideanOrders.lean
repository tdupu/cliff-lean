import CliffAuto.Orders.CoveringRadius

/-!
# `thm:clifford-euclidean-orders`: orders with `Vec(O) = ½ Λ_C` and `ρ(Λ_C) < 2`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:clifford-euclidean-orders` (L3460-3462), with `Λ_C` (L3436, the preimage of the code `C`
under `ℤ^n → 𝔽_2^n`), `def:covering-radius` (L3393-3396) and the setting of `sec:codes`
(orders in `ℚ[i_1, …, i_{n-1}] = (-1, …, -1 / ℚ)`). Main declaration:
`CliffAuto.Orders.EuclideanOrders.clifford_euclidean_orders`.

The proof is the paper's: `ρ(Vec(O)) = ρ(½ Λ_C) = ½ ρ(Λ_C) < 1`, then
`thm:small-covering-radius-euclidean` (`CliffAuto.Orders.CoveringRadius.
small_covering_radius_euclidean`). Here only `ρ(Vec(O)) ≤ ½ ρ(Λ_C)` is needed and proved; the
real space `Vec(K) ⊗ ℝ = ℝ ⊗[ℚ] (ℚ × ℚ^k)` is identified isometrically with `ℝ^{k+1}` by the
coordinate map `t + ∑ w_j i_j ↦ (t, w_1, …, w_k)` (`coordReal`, `vecFormReal_eq`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent in Claude Code) on 2026-11-10, working for Taylor Dupuy. The Lean statement is
an AI translation of the manuscript statement; the proof was produced by the agent and is
checked by Lean. No human has reviewed this file yet. Responsibility for the mathematics
remains with the human authors of the manuscript.
-/

namespace CliffAuto.Orders.EuclideanOrders

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.CoveringRadius
  TensorProduct

variable {k : ℕ}

/-- The form `q(w) = ∑ w_j^2` on `ℚ^k`; `Clf(ℚ^k, q) = ℚ[i_1, …, i_k]` with `i_j^2 = -1`. -/
noncomputable abbrev sumSq (k : ℕ) : QuadraticForm ℚ (Fin k → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (fun _ : Fin k => (1 : ℚ))

theorem sumSq_apply (w : Fin k → ℚ) : sumSq k w = ∑ j, w j * w j := by
  simp [sumSq, QuadraticMap.weightedSumSquares_apply]

theorem sumSq_pos (w : Fin k → ℚ) (hw : w ≠ 0) : 0 < sumSq k w := by
  rw [sumSq_apply]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  exact lt_of_lt_of_le (mul_self_pos.2 hj)
    (Finset.single_le_sum (f := fun j => w j * w j) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j))

/-- The lattice `Λ_C = {c ∈ ℤ^n : c mod 2 ∈ C}` (L3436), `n = k + 1`. -/
def LambdaC (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) : Set (Fin (k + 1) → ℤ) :=
  {c | (fun j => (c j : ZMod 2)) ∈ C}

/-- `def:covering-radius` (L3393-3396) of `Λ_C ⊂ ℝ^n` with the standard Euclidean norm. -/
noncomputable def rhoLambdaC (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) : ENNReal :=
  ⨆ y : Fin (k + 1) → ℝ, ⨅ (c : Fin (k + 1) → ℤ) (_ : c ∈ LambdaC C),
    ENNReal.ofReal (Real.sqrt (∑ j, (y j - c j) ^ 2))

/-- `(c · I)/2 = (c_0 + c_1 i_1 + ⋯ + c_k i_k)/2` in the coordinates `ℚ × ℚ^k` of `Vec(K)`. -/
noncomputable def halfPt (c : Fin (k + 1) → ℤ) : ℚ × (Fin k → ℚ) :=
  ((c 0 : ℚ) / 2, fun j => (c j.succ : ℚ) / 2)

/-- Real coordinates `(t, w) ↦ (t, w_1, …, w_k)`, over `ℚ`. -/
noncomputable def coordQR : (ℚ × (Fin k → ℚ)) →ₗ[ℚ] (Fin (k + 1) → ℝ) where
  toFun l := Fin.cons (l.1 : ℝ) (fun j => (l.2 j : ℝ))
  map_add' a b := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' r a := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Rat.smul_def]

/-- The coordinate isometry `Vec(K) ⊗ ℝ → ℝ^{k+1}`. -/
noncomputable def coordReal : ℝ ⊗[ℚ] (ℚ × (Fin k → ℚ)) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
  (coordQR (k := k)).liftBaseChange ℝ

/-- The Euclidean form on `Vec(K) ⊗ ℝ` is the standard one in the coordinates `coordReal`. -/
theorem vecFormReal_eq (x : ℝ ⊗[ℚ] (ℚ × (Fin k → ℚ))) :
    vecFormReal (sumSq k) x = ∑ j, coordReal x j ^ 2 := by
  let Q₂ : QuadraticForm ℝ (ℝ ⊗[ℚ] (ℚ × (Fin k → ℚ))) :=
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (k + 1) => (1 : ℝ))).comp coordReal
  have h : vecFormReal (sumSq k) = Q₂ := by
    apply _root_.baseChange_ext
    intro m
    rw [vecFormReal_tmul, vecForm_apply, sumSq_apply]
    simp only [Q₂, QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply, one_smul,
      coordReal, LinearMap.liftBaseChange_one_tmul, Fin.sum_univ_succ]
    simp [coordQR]
  rw [h]
  simp [Q₂, QuadraticMap.weightedSumSquares_apply, sq]

theorem coordReal_tmul_halfPt (c : Fin (k + 1) → ℤ) (j : Fin (k + 1)) :
    coordReal (1 ⊗ₜ halfPt c : ℝ ⊗[ℚ] (ℚ × (Fin k → ℚ))) j = (c j : ℝ) / 2 := by
  rw [coordReal, LinearMap.liftBaseChange_one_tmul]
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [coordQR, halfPt]

/-- `ρ(Vec(O)) ≤ ½ ρ(Λ_C)` when `½ Λ_C ⊆ Vec(O)`, in the form `2 ρ(Vec(O)) ≤ ρ(Λ_C)`. -/
theorem two_mul_coveringRadius_le {O : Subring (Clf (sumSq k))}
    {C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)}
    (hC : ∀ c ∈ LambdaC C, vecMap (sumSq k) (halfPt c) ∈ O) :
    2 * coveringRadius (sumSq k) O ≤ rhoLambdaC C := by
  rw [coveringRadius, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  refine le_trans ?_ (le_iSup _ (2 • coordReal x))
  refine le_iInf₂ fun c hc => ?_
  have hle : (⨅ (l : ℚ × (Fin k → ℚ)) (_ : vecMap (sumSq k) l ∈ O),
      ENNReal.ofReal (Real.sqrt (vecFormReal (sumSq k) (x - 1 ⊗ₜ l)))) ≤
      ENNReal.ofReal (Real.sqrt (vecFormReal (sumSq k) (x - 1 ⊗ₜ halfPt c))) :=
    iInf₂_le (halfPt c) (hC c hc)
  refine le_trans (mul_le_mul' le_rfl hle) (le_of_eq ?_)
  rw [vecFormReal_eq]
  have e : ∀ j, coordReal (x - 1 ⊗ₜ halfPt c) j = ((2 • coordReal x) j - c j) / 2 := by
    intro j
    rw [map_sub, Pi.sub_apply, coordReal_tmul_halfPt, Pi.smul_apply, two_smul]
    ring
  simp_rw [e, div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- `thm:clifford-euclidean-orders` (`cliff-revised-revision-01-auto.tex`, L3460-3462):

"If `O` is `*`-stable, `Vec(O) = ½ Λ_C` and `ρ(Λ_C) < 2`, then `O` is Euclidean."

Formalized as: for an order `O` of `K = ℚ[i_1, …, i_k] = Clf(ℚ^k, ∑ w_j²)` (the paper's
`n = k + 1`) that is `*`-stable, and a binary code `C ⊆ 𝔽_2^{k+1}` with
`Vec(O) = ½ Λ_C` (in the coordinates `t + ∑ w_j i_j ↦ (t, w)`, `Vec(O)` is
`{l : t + w ∈ O}`; `Λ_C = LambdaC C`, `½ c = halfPt c`) and `ρ(Λ_C) < 2` (`rhoLambdaC`,
the covering radius in `ℝ^{k+1}` with the standard norm), there is a norm `N` on `O^mon`,
given by `x x̄ = N(x)`, equal to `|x|²` on `Vec(O)`, for which `O` is right
Clifford-Euclidean. This is the conclusion of
`CoveringRadius.small_covering_radius_euclidean`.

Divergences / conventions:
* The ambient algebra is fixed to `ℚ[i_1, …, i_k]` with `i_j² = -1` (the setting of
  `sec:codes`, L3430); "order" is `IsOrder` (L2290), which the statement leaves implicit.
* "Euclidean" is read as "Clifford-Euclidean" (`def:clifford-euclidean`, right version) for
  the norm `N(x) = x x̄`, as in `thm:small-covering-radius-euclidean` (see the divergences
  recorded there).
* Only the inclusion `½ Λ_C ⊆ Vec(O)` of the hypothesis `Vec(O) = ½ Λ_C` is used; the
  equality is kept in the statement.
* `C` is any `𝔽_2`-subspace; double evenness (automatic by `lem:order-to-code`) is not
  assumed. -/
theorem clifford_euclidean_orders {O : Subring (Clf (sumSq k))} (hO : IsOrder O)
    (hstar : StarStable (sumSq k) O) (C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2))
    (hVec : {l : ℚ × (Fin k → ℚ) | vecMap (sumSq k) l ∈ O} = halfPt '' LambdaC C)
    (hρ : rhoLambdaC C < 2) :
    ∃ N : Clf (sumSq k) → ℕ,
      (∀ x ∈ O, x ∈ cliffordMonoid (sumSq k) →
        x * bar (sumSq k) x = algebraMap ℚ (Clf (sumSq k)) (N x)) ∧
      (∀ l : ℚ × (Fin k → ℚ), vecMap (sumSq k) l ∈ O →
        (N (vecMap (sumSq k) l) : ℚ) = vecForm (sumSq k) l) ∧
      IsRightCliffordEuclideanWith (sumSq k) O N := by
  have hC : ∀ c ∈ LambdaC C, vecMap (sumSq k) (halfPt c) ∈ O := fun c hc => by
    have : halfPt c ∈ {l : ℚ × (Fin k → ℚ) | vecMap (sumSq k) l ∈ O} :=
      hVec ▸ Set.mem_image_of_mem _ hc
    exact this
  have h2 : 2 * coveringRadius (sumSq k) O < 2 * 1 :=
    lt_of_le_of_lt (two_mul_coveringRadius_le hC) (by simpa using hρ)
  have hρ1 : coveringRadius (sumSq k) O < 1 :=
    (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).1 h2
  exact small_covering_radius_euclidean (sumSq k) sumSq_pos hO hstar hρ1

end CliffAuto.Orders.EuclideanOrders
