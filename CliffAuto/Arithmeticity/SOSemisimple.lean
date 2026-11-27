import CliffAuto.Arithmeticity.FromBlackBoxes

/-!
# `SO_Q` is semisimple: discharging `hss` (NIGHT-QUEUE item 72)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Theorem
`thm:arithmeticity` and Theorem `thm:arithmeticity-main`. Their Lean versions in
`CliffAuto/Arithmeticity/FromBlackBoxes.lean` take the hypothesis
`hss : IsSemisimpleScheme (SOQ (bigU M))` ("`Q = x² - yz + q` nondegenerate of rank `n + 2 ≥ 3`,
so `Lie(SO_Q(ℝ)) ≅ 𝔰𝔬(1, n+1)`"). This file proves it.

## Main results

* `schemeLieSet_SOQ`: for `Q(x) = xᵀ U x` with invertible real Gram matrix `B = U + Uᵀ`, the
  dual-number Lie algebra of `SO_Q(ℝ)` is `so(B) = {X | Xᵀ B = -B X}`
  (Mathlib's `skewAdjointMatricesLieSubalgebra B`). The first-order `det = 1` condition is
  automatic: `trace X = 0` follows from `Xᵀ B = -B X` (`trace_eq_zero_of_mem`).
* `isSemisimple_so`: `so(B)` is a semisimple real Lie algebra for every real symmetric invertible
  `B` of size `k ≥ 3`, of any signature.
* `isSemisimpleScheme_SOQ`, `isSemisimpleScheme_bigU`: hence `IsSemisimpleScheme (SOQ U)`, and
  `IsSemisimpleScheme (SOQ (bigU M))` whenever `det (M + Mᵀ) ≠ 0`
  (`det (bigU M + (bigU M)ᵀ) = -2 det (M + Mᵀ)`, `det_bigU_add_transpose`).
* `thm_arithmeticity_ss'`, `arithmeticity_main_discrete'`,
  `arithmeticity_main_properlyDiscontinuous'`, `arithmeticity_main_orbit_isDiscrete'`,
  `arithmeticity_main_finiteVolume'`: the `FromBlackBoxes` theorems with `hss` replaced by
  `hM : det (M + Mᵀ) ≠ 0`.

## Proof of semisimplicity (what is used)

1. Sylvester normal form from Mathlib's spectral theorem (`Matrix.IsHermitian.spectral_theorem`):
   `Pᵀ B P = diag d` with `d i = ±1` (`exists_congr_diagonal`), and Mathlib's Lie isomorphism
   `skewAdjointMatricesLieSubalgebraEquiv : so(B) ≃ so(Pᵀ B P)`.
2. `so(diag d)` with `d i ^ 2 = 1` is closed under transpose. For a transpose-closed real matrix
   Lie algebra, every abelian ideal is central (`lie_eq_zero_of_abelian`): for `x ∈ I`,
   `y = [x, w]`, `z = [xᵀ, y]`, the identity `tr([X,W] Yᵀ) = tr(W [Xᵀ,Y]ᵀ)` and positivity of
   `tr(P Pᵀ)` give `z = 0`, then `y = 0`. This is the Cartan-involution argument.
3. The centre of `so(diag d)` is zero for `k ≥ 3` (`eq_zero_of_central`, using the generators
   `d_j E_{ij} - d_i E_{ji}`).
4. Hence `HasTrivialRadical` (`hasTrivialRadical_iff_no_abelian_ideals`); Mathlib's Cartan
   criterion `HasTrivialRadical.instIsKilling` gives `IsKilling`, which transports along the Lie
   isomorphism (`isKilling_of_equiv`), and `IsKilling.instSemisimple` gives `IsSemisimple`.

No black box is used: `CliffAuto/BlackBox/OrthogonalSemisimple.lean` was not needed.

## Divergences

* The corollaries replace `hss` by `hM : (M + Mᵀ).det ≠ 0` over `ℤ`, i.e. the Gram matrix of
  `q_M` is invertible (`q` nondegenerate over `ℚ`). In the manuscript `q = d_1x_1² + ⋯` is
  positive definite, so `hM` holds there; the workspace's `M` is an arbitrary integer matrix, so
  the hypothesis must be stated. It is not derived from the other hypotheses.
* The rank condition `k = 3 + m ≥ 3` is automatic for `bigU`; the case `k = 4`
  (`so(1,3)`, not simple) is covered, since only semisimplicity is proved.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 72) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.SOSemisimple

open Matrix LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Lie

variable {k : ℕ}

/-- Membership in `so(J)`: `Aᵀ J = -J A`. -/
theorem mem_so_iff (J A : Matrix (Fin k) (Fin k) ℝ) :
    A ∈ skewAdjointMatricesLieSubalgebra J ↔ Aᵀ * J = J * (-A) := by
  simp [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- `so(J)` is closed under transpose when `J² = 1`. -/
theorem transpose_mem {J A : Matrix (Fin k) (Fin k) ℝ} (hJ : J * J = 1)
    (hA : A ∈ skewAdjointMatricesLieSubalgebra J) : Aᵀ ∈ skewAdjointMatricesLieSubalgebra J := by
  rw [mem_so_iff] at hA ⊢
  rw [transpose_transpose]
  have h : J * Aᵀ = -(A * J) := by
    calc J * Aᵀ = J * Aᵀ * (J * J) := by rw [hJ, Matrix.mul_one]
      _ = J * (Aᵀ * J) * J := by simp only [Matrix.mul_assoc]
      _ = J * (J * -A) * J := by rw [hA]
      _ = (J * J) * (-A) * J := by simp only [Matrix.mul_assoc]
      _ = -(A * J) := by rw [hJ, Matrix.one_mul, Matrix.neg_mul]
  rw [Matrix.mul_neg, h, neg_neg]

/-- `ad X` has adjoint `ad Xᵀ` for the form `(P, Q) ↦ tr(P Qᵀ)`. -/
theorem trace_adj (X W Y : Matrix (Fin k) (Fin k) ℝ) :
    trace ((X * W - W * X) * Yᵀ) = trace (W * (Xᵀ * Y - Y * Xᵀ)ᵀ) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub, transpose_mul, transpose_transpose,
    trace_sub]
  rw [Matrix.mul_assoc, trace_mul_comm X, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Positivity of `tr(P Pᵀ)`. -/
theorem eq_zero_of_trace_mul_transpose {P : Matrix (Fin k) (Fin k) ℝ}
    (h : trace (P * Pᵀ) = 0) : P = 0 := by
  rw [← conjTranspose_eq_transpose_of_trivial] at h
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp h

/-- In a transpose-closed Lie subalgebra of `M_k(ℝ)`, every abelian ideal is central. -/
theorem lie_eq_zero_of_abelian (L : LieSubalgebra ℝ (Matrix (Fin k) (Fin k) ℝ))
    (hT : ∀ A ∈ L, Aᵀ ∈ L) (I : LieIdeal ℝ L) [IsLieAbelian I] {x : L} (hx : x ∈ I) (w : L) :
    ⁅x, w⁆ = 0 := by
  have hab : ∀ a ∈ I, ∀ b ∈ I, ((⁅a, b⁆ : L) : Matrix (Fin k) (Fin k) ℝ) = 0 := by
    intro a ha b hb
    have := congrArg (fun z : I => ((z : L) : Matrix (Fin k) (Fin k) ℝ))
      (trivial_lie_zero I I ⟨a, ha⟩ ⟨b, hb⟩)
    simpa using this
  let xt : L := ⟨(x : Matrix (Fin k) (Fin k) ℝ)ᵀ, hT _ x.2⟩
  have hy : ⁅x, w⁆ ∈ I := lie_mem_left ℝ L I x w hx
  have hz : ⁅xt, ⁅x, w⁆⁆ ∈ I := I.lie_mem hy
  have h0 := hab x hx _ hz
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def] at h0
  set X : Matrix (Fin k) (Fin k) ℝ := (x : Matrix (Fin k) (Fin k) ℝ)
  set W : Matrix (Fin k) (Fin k) ℝ := (w : Matrix (Fin k) (Fin k) ℝ)
  have hxt : (xt : Matrix (Fin k) (Fin k) ℝ) = Xᵀ := rfl
  rw [hxt] at h0
  set Y := X * W - W * X with hYdef
  set Z := Xᵀ * Y - Y * Xᵀ with hZdef
  have hZ : Z = 0 := by
    apply eq_zero_of_trace_mul_transpose
    rw [hZdef, trace_adj, transpose_transpose, h0, transpose_zero, Matrix.mul_zero, trace_zero]
  have hY : Y = 0 := by
    apply eq_zero_of_trace_mul_transpose
    rw [hYdef, trace_adj, ← hZdef, hZ, transpose_zero, Matrix.mul_zero, trace_zero]
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero]
  exact hY

/-- The generator `d_j E_{ij} - d_i E_{ji}` of `so(diag d)`. -/
noncomputable def gen (d : Fin k → ℝ) (i j : Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  d j • single i j 1 - d i • single j i 1

/-- `gen d i j ∈ so(diag d)`. -/
theorem gen_mem (d : Fin k → ℝ) (i j : Fin k) :
    gen d i j ∈ skewAdjointMatricesLieSubalgebra (diagonal d) := by
  rw [mem_so_iff]
  ext a b
  simp only [gen, transpose_sub, transpose_smul, transpose_single, mul_diagonal, diagonal_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, single_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h2 <;> (try obtain ⟨rfl, rfl⟩ := h1) <;> (try obtain ⟨rfl, rfl⟩ := h2) <;>
    (try obtain ⟨rfl, -⟩ := h2) <;> ring

/-- For `k ≥ 3` there is an index different from two given ones. -/
theorem exists_ne_ne (hk : 3 ≤ k) (j l : Fin k) : ∃ i : Fin k, i ≠ j ∧ i ≠ l := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

/-- The centre of `so(diag d)` is zero (`k ≥ 3`, `d i ≠ 0`). -/
theorem eq_zero_of_central (hk : 3 ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    {X : Matrix (Fin k) (Fin k) ℝ} (hX : X ∈ skewAdjointMatricesLieSubalgebra (diagonal d))
    (hc : ∀ i j, X * gen d i j - gen d i j * X = 0) : X = 0 := by
  rw [mem_so_iff] at hX
  ext j l
  rw [Matrix.zero_apply]
  by_cases hjl : j = l
  · subst hjl
    have := congrFun (congrFun hX j) j
    simp only [mul_diagonal, diagonal_mul, Matrix.neg_apply, transpose_apply] at this
    have h2 : d j * (2 * X j j) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (hd j)
    · linarith
  · obtain ⟨i, hij, hil⟩ := exists_ne_ne hk j l
    have := congrFun (congrFun (hc i j) i) l
    simp only [gen, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hjl),
      mul_single_apply_of_ne _ _ _ _ _ hil.symm,
      single_mul_apply_of_ne _ _ _ _ _ hij, one_mul] at this
    have h' : d j * X j l = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h (hd j)
    · exact h

/-- `so(diag d)` has trivial radical for `d i ^ 2 = 1`, `k ≥ 3`. -/
theorem hasTrivialRadical_so_diagonal (hk : 3 ≤ k) {d : Fin k → ℝ} (hd : ∀ i, d i * d i = 1) :
    HasTrivialRadical ℝ (skewAdjointMatricesLieSubalgebra (diagonal d)) := by
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
  have hDD : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hd)
  refine (hasTrivialRadical_iff_no_abelian_ideals ℝ _).mpr fun I hI => ?_
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hcen := lie_eq_zero_of_abelian _ (fun A hA => transpose_mem hDD hA) I hx
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  refine eq_zero_of_central hk hd0 x.2 fun i j => ?_
  have := congrArg Subtype.val (hcen ⟨gen d i j, gen_mem d i j⟩)
  simpa [LieSubalgebra.coe_bracket, Ring.lie_def] using this

/-- Sylvester normal form via the spectral theorem: a real symmetric invertible `B` is congruent
to `diag d` with `d i ^ 2 = 1`. -/
theorem exists_congr_diagonal {B : Matrix (Fin k) (Fin k) ℝ} (hBs : Bᵀ = B) (hB : B.det ≠ 0) :
    ∃ (P : Matrix (Fin k) (Fin k) ℝ) (_ : Invertible P) (d : Fin k → ℝ),
      (∀ i, d i * d i = 1) ∧ Pᵀ * B * P = diagonal d := by
  have hH : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hBs]
  set U : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set ev := hH.eigenvalues
  have hspec : B = U * diagonal ev * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    convert this using 2
    simp only [U, ev]
    congr 2
  have hUU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  have hUU' : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  have hev : ∀ i, ev i ≠ 0 := by
    have := hH.det_eq_prod_eigenvalues
    intro i hi
    apply hB
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ev, hi])
  have hpos : ∀ i, 0 < |ev i| := fun i => abs_pos.mpr (hev i)
  set c : Fin k → ℝ := fun i => 1 / Real.sqrt |ev i|
  set s : Fin k → ℝ := fun i => Real.sqrt |ev i|
  have hcs : ∀ i, c i * s i = 1 := fun i => by
    simp only [c, s]
    have := Real.sqrt_pos.mpr (hpos i)
    field_simp
  let P := U * diagonal c
  have hPQ : P * (diagonal s * Uᵀ) = 1 := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal c), diagonal_mul_diagonal,
      show (fun i => c i * s i) = fun _ => (1 : ℝ) from funext hcs, diagonal_one, Matrix.one_mul,
      hUU']
  refine ⟨P, invertibleOfRightInverse _ _ hPQ, fun i => c i * ev i * c i, fun i => ?_, ?_⟩
  · simp only [c]
    have h1 := Real.sq_sqrt (abs_nonneg (ev i))
    have h2 := Real.sqrt_pos.mpr (hpos i)
    have h3 : ev i * ev i = |ev i| * |ev i| := by rw [← abs_mul, abs_mul_self]
    field_simp
    nlinarith [h1, h3]
  · simp only [P, transpose_mul, diagonal_transpose]
    rw [hspec]
    calc diagonal c * Uᵀ * (U * diagonal ev * Uᵀ) * (U * diagonal c)
        = diagonal c * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * diagonal c := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => c i * ev i * c i) := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]

/-- `so(B)` is semisimple for `B` real symmetric invertible of size `k ≥ 3`. -/
theorem isSemisimple_so (hk : 3 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ} (hBs : Bᵀ = B)
    (hB : B.det ≠ 0) : IsSemisimple ℝ (skewAdjointMatricesLieSubalgebra B) := by
  obtain ⟨P, hP, d, hd, hPB⟩ := exists_congr_diagonal hBs hB
  have e := skewAdjointMatricesLieSubalgebraEquiv B P hP
  rw [hPB] at e
  have := hasTrivialRadical_so_diagonal hk hd
  have : IsKilling ℝ (skewAdjointMatricesLieSubalgebra (diagonal d)) := inferInstance
  have := isKilling_of_equiv e.symm
  infer_instance

end Lie

section Scheme

open DualNumber TrivSqZeroExt CliffAuto.BlackBox

variable {k : ℕ}

/-- The dual-number matrix `A + εY`. -/
def dm (A Y : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) (DualNumber ℝ) :=
  Matrix.of fun i j => (inl (A i j) + inr (Y i j) : DualNumber ℝ)

@[simp] theorem fst_dm (A Y : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    (dm A Y i j).fst = A i j := by
  simp [dm]

@[simp] theorem snd_dm (A Y : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    (dm A Y i j).snd = Y i j := by
  simp [dm]

theorem dm_ext {P Q : Matrix (Fin k) (Fin k) (DualNumber ℝ)}
    (h1 : ∀ i j, (P i j).fst = (Q i j).fst) (h2 : ∀ i j, (P i j).snd = (Q i j).snd) : P = Q := by
  exact Matrix.ext fun i j => TrivSqZeroExt.ext (h1 i j) (h2 i j)

theorem dm_inj {A Y A' Y' : Matrix (Fin k) (Fin k) ℝ} :
    dm A Y = dm A' Y' ↔ A = A' ∧ Y = Y' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext i j
    · simpa using congrArg TrivSqZeroExt.fst (congrFun (congrFun h i) j)
    · simpa using congrArg TrivSqZeroExt.snd (congrFun (congrFun h i) j)
  · rintro ⟨rfl, rfl⟩; rfl

theorem dm_add (A Y A' Y' : Matrix (Fin k) (Fin k) ℝ) :
    dm A Y + dm A' Y' = dm (A + A') (Y + Y') :=
  dm_ext (fun i j => by simp) (fun i j => by simp)

theorem dm_mul (A Y A' Y' : Matrix (Fin k) (Fin k) ℝ) :
    dm A Y * dm A' Y' = dm (A * A') (A * Y' + Y * A') :=
  dm_ext (fun i j => by simp [Matrix.mul_apply, fst_sum])
    (fun i j => by simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib])

theorem dm_transpose (A Y : Matrix (Fin k) (Fin k) ℝ) : (dm A Y)ᵀ = dm Aᵀ Yᵀ :=
  dm_ext (fun i j => by simp) (fun i j => by simp)

theorem dm_one : dm (1 : Matrix (Fin k) (Fin k) ℝ) 0 = 1 :=
  dm_ext (fun i j => by rcases eq_or_ne i j with rfl | h <;> simp [*])
    (fun i j => by rcases eq_or_ne i j with rfl | h <;> simp [*])

theorem intCast_eq_dm (U : Matrix (Fin k) (Fin k) ℤ) :
    U.map (Int.cast : ℤ → DualNumber ℝ) = dm (U.map (Int.cast : ℤ → ℝ)) 0 :=
  dm_ext (fun i j => by simp) (fun i j => by simp)

theorem eps_map_eq_dm (X : Matrix (Fin k) (Fin k) ℝ) :
    1 + X.map (fun x => x • (ε : DualNumber ℝ)) = dm 1 X :=
  dm_ext (fun i j => by by_cases h : i = j <;> simp [h])
    (fun i j => by by_cases h : i = j <;> simp [h])

theorem det_dm (X : Matrix (Fin k) (Fin k) ℝ) (hX : trace X = 0) : (dm 1 X).det = 1 := by
  have h := det_one_add_smul (ε : DualNumber ℝ) (X.map (algebraMap ℝ (DualNumber ℝ)))
  rw [pow_two, eps_mul_eps, mul_zero, add_zero] at h
  have ht : trace (X.map (algebraMap ℝ (DualNumber ℝ))) = 0 := by
    rw [← AddMonoidHom.map_trace (algebraMap ℝ (DualNumber ℝ)), hX, map_zero]
  have he : dm 1 X = 1 + (ε : DualNumber ℝ) • X.map (algebraMap ℝ (DualNumber ℝ)) :=
    dm_ext (fun i j => by by_cases h : i = j <;> simp [h, TrivSqZeroExt.algebraMap_eq_inl])
      (fun i j => by by_cases h : i = j <;> simp [h, TrivSqZeroExt.algebraMap_eq_inl])
  rw [he, h, ht, zero_mul, add_zero]

theorem qequiv_dm_iff (U' S : Matrix (Fin k) (Fin k) ℝ) :
    QEquiv (dm U' S) (dm U' 0) ↔ S + Sᵀ = 0 ∧ ∀ a, S a a = 0 := by
  simp only [QEquiv, dm_transpose, dm_add, dm_inj, transpose_zero, add_zero, true_and]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  constructor
  · intro h; simpa using congrArg TrivSqZeroExt.snd h
  · intro h; ext <;> simp [h]

/-- The polar (Gram) matrix `B = U + Uᵀ` of `Q(x) = xᵀ U x`, over `ℝ`. -/
noncomputable def gram (U : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  U.map (Int.cast : ℤ → ℝ) + (U.map (Int.cast : ℤ → ℝ))ᵀ

theorem gram_transpose (U : Matrix (Fin k) (Fin k) ℤ) : (gram U)ᵀ = gram U := by
  simp [gram, add_comm]

theorem tangent_eq (U' X : Matrix (Fin k) (Fin k) ℝ) :
    (dm 1 X)ᵀ * dm U' 0 * dm 1 X = dm U' (Xᵀ * U' + U' * X) := by
  rw [dm_transpose, dm_mul, dm_mul]
  simp [add_comm]

theorem trace_eq_zero_of_mem {B X : Matrix (Fin k) (Fin k) ℝ} (hB : B.det ≠ 0)
    (hX : X ∈ skewAdjointMatricesLieSubalgebra B) : trace X = 0 := by
  rw [mem_so_iff] at hX
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have h1 : trace X = trace (B⁻¹ * (B * X)) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have h2 : B * X = -(Xᵀ * B) := by rw [hX, Matrix.mul_neg, neg_neg]
  rw [h2, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hu, Matrix.one_mul, trace_transpose] at h1
  linarith

/-- **The Lie algebra of `SO_Q(ℝ)`** (computed with dual numbers, `schemeLieSet`) is
`so(B) = {X | Xᵀ B = -B X}`, `B = U + Uᵀ` the Gram matrix, when `B` is invertible. -/
theorem schemeLieSet_SOQ (U : Matrix (Fin k) (Fin k) ℤ) (hB : (gram U).det ≠ 0) :
    schemeLieSet (SOQ U) = (skewAdjointMatricesLieSubalgebra (gram U) : Set _) := by
  set U' := U.map (Int.cast : ℤ → ℝ)
  have hS : ∀ X : Matrix (Fin k) (Fin k) ℝ, (Xᵀ * U' + U' * X) + (Xᵀ * U' + U' * X)ᵀ =
      Xᵀ * gram U + gram U * X := fun X => by
    simp only [gram, transpose_add, transpose_mul, transpose_transpose, Matrix.mul_add,
      Matrix.add_mul]
    abel
  have hD : ∀ X : Matrix (Fin k) (Fin k) ℝ, ∀ a, (Xᵀ * U' + U' * X) a a = (gram U * X) a a :=
    fun X a => by
      have : (Xᵀ * U') a a = (U'ᵀ * X) a a := by
        simp only [Matrix.mul_apply, transpose_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [Matrix.add_apply, this, gram, Matrix.add_mul, Matrix.add_apply, add_comm]
  ext X
  simp only [SetLike.mem_coe, mem_so_iff]
  constructor
  · rintro ⟨u, hu, hX⟩
    have hq := hu.2
    rw [hX, intCast_eq_dm, eps_map_eq_dm, tangent_eq, qequiv_dm_iff, hS] at hq
    rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]
    exact hq.1
  · intro hX
    have hmem : X ∈ skewAdjointMatricesLieSubalgebra (gram U) := (mem_so_iff _ _).mpr hX
    have htr := trace_eq_zero_of_mem hB hmem
    have h0 : Xᵀ * gram U + gram U * X = 0 := by
      rw [hX, Matrix.mul_neg, neg_add_cancel]
    let u : (Matrix (Fin k) (Fin k) (DualNumber ℝ))ˣ :=
      ⟨dm 1 X, dm 1 (-X), by rw [dm_mul, ← dm_one]; simp, by rw [dm_mul, ← dm_one]; simp⟩
    refine ⟨u, ⟨det_dm X htr, ?_⟩, (eps_map_eq_dm X).symm⟩
    change QEquiv ((dm 1 X)ᵀ * U.map (Int.cast : ℤ → DualNumber ℝ) * dm 1 X) (U.map Int.cast)
    rw [intCast_eq_dm, tangent_eq, qequiv_dm_iff, hS]
    refine ⟨h0, fun a => ?_⟩
    rw [hD]
    have h1 := congrFun (congrFun h0 a) a
    have h2 : (Xᵀ * gram U) a a = (gram U * X) a a := by
      rw [← transpose_apply (Xᵀ * gram U), transpose_mul, transpose_transpose, gram_transpose]
    rw [Matrix.add_apply, h2, Matrix.zero_apply] at h1
    linarith

/-- `SO_Q` is semisimple (`IsSemisimpleScheme`) when `Q(x) = xᵀ U x` has invertible real Gram
matrix `U + Uᵀ` and rank `k ≥ 3`. -/
theorem isSemisimpleScheme_SOQ (hk : 3 ≤ k) (U : Matrix (Fin k) (Fin k) ℤ)
    (hB : (gram U).det ≠ 0) : IsSemisimpleScheme (SOQ U) :=
  ⟨skewAdjointMatricesLieSubalgebra (gram U), (schemeLieSet_SOQ U hB).symm,
    isSemisimple_so hk (gram_transpose U) hB⟩

end Scheme

/-! ### The McInroy form `Q = x² - yz + q` -/

section McInroy

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox
open MeasureTheory

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

theorem det_bigU_add_transpose :
    (bigU M + (bigU M)ᵀ).det = -2 * (M + Mᵀ).det := by
  have hs : ∀ X Y : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) ℤ,
      X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm +
        Y.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (X + Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun _ _ => rfl
  rw [bigU, reindex_apply, transpose_submatrix, hs, det_submatrix_equiv_self,
    fromBlocks_transpose, fromBlocks_add]
  simp only [transpose_zero, add_zero]
  rw [det_fromBlocks_zero₂₁, Matrix.det_fin_three]
  simp

theorem det_gram_bigU : (gram (bigU M)).det = -2 * ((M + Mᵀ).det : ℝ) := by
  have : gram (bigU M) = (Int.castRingHom ℝ).mapMatrix (bigU M + (bigU M)ᵀ) := by
    ext i j; simp [gram]
  rw [this, ← RingHom.map_det, det_bigU_add_transpose]
  simp

/-- **`hss` discharged**: `SO_Q` is semisimple for `Q = x² - yz + q_M` whenever the Gram matrix
`M + Mᵀ` of `q_M` is invertible (i.e. `q` is nondegenerate over `ℚ`). -/
theorem isSemisimpleScheme_bigU (hM : (M + Mᵀ).det ≠ 0) : IsSemisimpleScheme (SOQ (bigU M)) := by
  refine isSemisimpleScheme_SOQ (by omega) _ ?_
  rw [det_gram_bigU]
  have : ((M + Mᵀ).det : ℝ) ≠ 0 := by exact_mod_cast hM
  positivity

open FromBlackBoxes in
/-- `FromBlackBoxes.thm_arithmeticity_ss` with `hss` replaced by `hM : det (M + Mᵀ) ≠ 0`. -/
theorem thm_arithmeticity_ss' (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hM : (M + Mᵀ).det ≠ 0) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity_ss M hMorrisBB O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ (isSemisimpleScheme_bigU M hM)

open FromBlackBoxes in
/-- `FromBlackBoxes.arithmeticity_main_discrete` with `hss` replaced by `hM`. -/
theorem arithmeticity_main_discrete' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hM : (M + Mᵀ).det ≠ 0) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  arithmeticity_main_discrete M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ (isSemisimpleScheme_bigU M hM)

open FromBlackBoxes in
set_option synthInstance.maxHeartbeats 200000 in
/-- `FromBlackBoxes.arithmeticity_main_properlyDiscontinuous` with `hss` replaced by `hM`. -/
theorem arithmeticity_main_properlyDiscontinuous' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ (isSemisimpleScheme_bigU M hM) K hK

open FromBlackBoxes in
set_option synthInstance.maxHeartbeats 200000 in
/-- `FromBlackBoxes.arithmeticity_main_orbit_isDiscrete` with `hss` replaced by `hM`. -/
theorem arithmeticity_main_orbit_isDiscrete' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ (isSemisimpleScheme_bigU M hM) K hK x

open FromBlackBoxes in
/-- `FromBlackBoxes.arithmeticity_main_finiteVolume` with `hss` replaced by `hM`. -/
theorem arithmeticity_main_finiteVolume' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M)))
    [MeasurableSpace (OQc (bigU M))] [BorelSpace (OQc (bigU M))]
    (ν : Measure (OQc (bigU M))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU M)) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU M))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU M)))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU M)) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) :=
  arithmeticity_main_finiteVolume M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ (isSemisimpleScheme_bigU M hM) K ν μ

end McInroy

end CliffAuto.Arithmeticity.SOSemisimple

