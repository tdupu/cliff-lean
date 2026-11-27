import CliffAuto.Domains.HermitianForm

/-!
# `L4673-theorem`: `SL_2(CC_n)` acts on positive definite Clifford-Hermitian matrices

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
theorem at L4673-4676 (subsection `sec:hermitian`), with the Clifford adjoint (L4649-4650),
Clifford-Hermitian and positive definite matrices and homothety (L4653-4671), and `def:gl2`
(L1826-1844). The paper's proof cites `[Elstrodt1988, Prop 3.3]`; a self-contained proof is
given here.

Main declarations: `L4673_theorem`, the action `instMulActionPosDefHerm`, `isPosDefHerm_act`
(well-definedness), and over any commutative ring the core identity `act_hmat`.

## Conventions

* `Clf q` is the paper's `Clf(W,q)` (`v² = -q(v)`), Mathlib's `CliffordAlgebra (-q)`; `CC_n` is
  `Clf (sumSq ι)` and `|x|² = normSq x`, `hermMat` as in `CliffAuto.Domains.HermitianForm`.
* `dagger A = A^† = (\bar A)^t`. `SL_2(CC_n)` is `glgSL2Subgroup (sumSq ι)` (`def:gl2`, `Δ = 1`,
  a group by `lem:gl-is-group`).
* See the docstring of `L4673_theorem` for the encoding of `M_2(CC_n)_herm^pos` and the
  divergences.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains.L4673

open CliffordAlgebra CliffAuto.Clifford

section General

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- The Clifford adjoint `A^† = (\bar A)^t` (L4649-4650). -/
def dagger (A : M₂) : M₂ := Matrix.of fun i j => bar q (A j i)

theorem dagger_mul (A B : M₂) : dagger q (A * B) = dagger q B * dagger q A := by
  ext i j
  simp [dagger, Matrix.mul_apply, bar_mul]

theorem dagger_one : dagger q (1 : M₂) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dagger, bar_one]

/-- The Hermitian matrix `(a b; \bar b c)`, `a, c ∈ R` (L4658-4659). -/
def hmat (a : R) (b : Clf q) (c : R) : M₂ :=
  !![algebraMap R _ a, b; bar q b, algebraMap R _ c]

theorem dagger_hmat (a : R) (b : Clf q) (c : R) : dagger q (hmat q a b c) = hmat q a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dagger, hmat, bar_algebraMap, bar_bar]

theorem transpose_eq_self_of_mem_Vec {p : Clf q} (hp : p ∈ Vec q) : transpose q p = p := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q p).mp hp
  rw [map_add, transpose_algebraMap, transpose_ι]

/-- The column swap `J = (0 1; 1 0)`. -/
def swapJ : M₂ := !![0, 1; 1, 0]

theorem swapJ_mul_swapJ : swapJ q * swapJ q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem dagger_eq (g : M₂) : dagger q g = swapJ q * matTau q g * swapJ q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dagger, matTau, swapJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem adj_matTau (g : M₂) : cliffordAdj q (matTau q g) = matTau q (cliffordAdj q g) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cliffordAdj, matTau, transpose_bar, bar_transpose]

theorem nrd_comm_of_mem_Vec {b : Clf q} (hb : b ∈ Vec q) :
    ∃ n : R, b * bar q b = algebraMap R _ n ∧ bar q b * b = algebraMap R _ n := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q b).mp hb
  refine ⟨r ^ 2 + q w, nrd_vec q r w, ?_⟩
  have h := nrd_vec q r (-w)
  rw [nrd, bar_vec, map_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rw [bar_vec, h, QuadraticMap.map_neg]

/-- `g Adj(g) = 1` and `Adj(g) g = 1` for `g ∈ SL_2(C)`. -/
theorem mul_adj_of_SL2 {g : M₂} (hg : g ∈ glgSL2 q) : g * cliffordAdj q g = 1 := by
  have := (glg_cond_i q g 1).2 ⟨by rw [hg.2, map_one], hg.1.2.1⟩
  rwa [map_one] at this

theorem adj_mul_of_SL2 [Module.Finite R W] {g : M₂} (hg : g ∈ glgSL2 q) :
    cliffordAdj q g * g = 1 := by
  have := (glg_inv_spec q hg.1 (u := 1) (by rw [mul_adj_of_SL2 q hg, Units.val_one, map_one])).2.1
  simpa using this

/-- The core of the theorem at L4673: for `g ∈ SL_2(C)` and `A = (a b; \bar b c)` with
`b ∈ Vec`, `g A g^†` is again of the form `(a' b'; \bar b' c')` with `b' ∈ Vec`, and
`b'\bar b' - a'c' = b \bar b - ac`. -/
theorem act_hmat [Module.Finite R W] {g : M₂} (hg : g ∈ glgSL2 q) (a c : R) {b : Clf q}
    (hb : b ∈ Vec q) :
    ∃ v s : R, ∃ p ∈ Vec q, g * hmat q a b c * dagger q g = hmat q v p s ∧
      p * bar q p - algebraMap R _ (v * s) = b * bar q b - algebraMap R _ (a * c) := by
  set M : M₂ := !![b, algebraMap R _ a; algebraMap R _ c, bar q b] with hMdef
  have hM : M ∈ glgX q := (glgX_mem_iff q M).2 ⟨b, hb, a, c, rfl⟩
  have hX := ((glgGL2_iff q g).1 hg.1).2 M hM
  obtain ⟨p, hp, v, s, hXe⟩ := (glgX_mem_iff q _).1 hX
  have hA : hmat q a b c = M * swapJ q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hmat, hMdef, swapJ, Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : g * hmat q a b c * dagger q g = (g * M * matTau q g) * swapJ q := by
    rw [hA, dagger_eq]
    calc g * (M * swapJ q) * (swapJ q * matTau q g * swapJ q)
        = g * M * (swapJ q * swapJ q) * matTau q g * swapJ q := by simp only [mul_assoc]
      _ = _ := by rw [swapJ_mul_swapJ, mul_one]
  refine ⟨v, s, p, hp, ?_, ?_⟩
  · rw [e1, hXe]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hmat, swapJ, Matrix.mul_apply, Fin.sum_univ_two]
  · obtain ⟨n, hn1, hn2⟩ := nrd_comm_of_mem_Vec q hb
    -- `M Adj(M) = (n - ac) 1`
    have hpb : parity q b = bar q b := by
      rw [← parity_transpose, transpose_eq_self_of_mem_Vec q hb]
    have hMM : M * cliffordAdj q M = algebraMap R M₂ (n - a * c) := by
      rw [glg_mul_adj, algebraMap_fin_two]
      simp only [hMdef, pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        transpose_bar, transpose_algebraMap, transpose_eq_self_of_mem_Vec q hb]
      rw [hpb, hn1, ← map_mul, ← map_sub, transpose_algebraMap, glg_fin_two_eq_iff,
        Algebra.commutes, sub_self, ← Algebra.commutes, sub_self]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hpX : pseudodet q (g * M * matTau q g) = algebraMap R _ (n - a * c) := by
      rw [glg_pseudodet_eq, glg_adj_mul, glg_adj_mul, adj_matTau]
      have : g * M * matTau q g * (matTau q (cliffordAdj q g) * (cliffordAdj q M * cliffordAdj q g))
          = g * M * (matTau q g * matTau q (cliffordAdj q g)) * cliffordAdj q M *
            cliffordAdj q g := by simp only [mul_assoc]
      rw [this, ← glg_matTau_mul, adj_mul_of_SL2 q hg, glg_matTau_one, mul_one, mul_assoc g M,
        hMM, ← Algebra.commutes, mul_assoc, mul_adj_of_SL2 q hg, mul_one, algebraMap_fin_two]
      rfl
    obtain ⟨n', hn'1, -⟩ := nrd_comm_of_mem_Vec q hp
    have hpb' : parity q p = bar q p := by
      rw [← parity_transpose, transpose_eq_self_of_mem_Vec q hp]
    rw [hXe] at hpX
    simp only [pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        transpose_bar, transpose_algebraMap, hpb', ← map_mul] at hpX
    rw [hpX, hn1, map_sub]

end General

section CliffordNumbers

open CliffAuto.Domains

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "𝐐" => sumSq ι
local notation "𝐂" => Clf (sumSq ι)

/-- `A ∈ M_2(CC_n)_herm^pos` (L4656-4666): `A = (a b; \bar b c)` with `a, c ∈ ℝ`, `b ∈ V_n`,
`a, c > 0` and `det A = ac - |b|² > 0`. -/
def IsPosDefHerm (A : Matrix (Fin 2) (Fin 2) 𝐂) : Prop :=
  ∃ a c : ℝ, ∃ b ∈ Vec 𝐐, A = hermMat a b c ∧ 0 < a ∧ 0 < c ∧ 0 < a * c - normSq b

/-- A matrix in `M_2(CC_n)_herm^pos` has Clifford vector entries and is Clifford-Hermitian. -/
theorem IsPosDefHerm.isHermitian {A : Matrix (Fin 2) (Fin 2) 𝐂} (hA : IsPosDefHerm A) :
    (∀ i j, A i j ∈ Vec 𝐐) ∧ dagger 𝐐 A = A := by
  obtain ⟨a, c, b, hb, rfl, -⟩ := hA
  refine ⟨fun i j => ?_, dagger_hmat 𝐐 a b c⟩
  fin_cases i <;> fin_cases j <;>
    simp [hermMat, algebraMap_mem_Vec, hb, bar_mem_Vec]

/-- `g A g^† ∈ M_2(CC_n)_herm^pos` for `g ∈ SL_2(CC_n)`, `A ∈ M_2(CC_n)_herm^pos`. -/
theorem isPosDefHerm_act {g : Matrix (Fin 2) (Fin 2) 𝐂} (hg : g ∈ glgSL2 𝐐)
    {A : Matrix (Fin 2) (Fin 2) 𝐂} (hA : IsPosDefHerm A) :
    IsPosDefHerm (g * A * dagger 𝐐 g) := by
  obtain ⟨a, c, b, hb, rfl, ha, hc, hd⟩ := hA
  obtain ⟨v, s, p, hp, he, hdet⟩ := act_hmat 𝐐 hg a c hb
  show IsPosDefHerm (g * hmat 𝐐 a b c * dagger 𝐐 g)
  refine ⟨v, s, p, hp, he, ?_⟩
  have hnb := nrd_eq_normSq (isScalar_nrd_of_mem_Vec hb)
  have hnp := nrd_eq_normSq (isScalar_nrd_of_mem_Vec hp)
  rw [nrd] at hnb hnp
  rw [hnb, hnp, ← map_sub, ← map_sub] at hdet
  have hdet' := algebraMap_inj' hdet
  have hvs : 0 < v * s := by nlinarith [normSq_nonneg p]
  -- `v ≥ 0`, by completing the square in the upper left entry
  have h00 : (g * hmat 𝐐 a b c * dagger 𝐐 g) 0 0 = algebraMap ℝ 𝐂 v := by rw [he]; rfl
  set α := g 0 0 with hα
  set β := g 0 1 with hβ
  set y : 𝐂 := α * b + c • β with hy
  have hN00 : (g * hmat 𝐐 a b c * dagger 𝐐 g) 0 0 =
      a • (α * bar 𝐐 α) + β * (bar 𝐐 b * bar 𝐐 α) + α * (b * bar 𝐐 β) + c • (β * bar 𝐐 β) := by
    simp only [hmat, dagger, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, add_mul, mul_assoc, algebraMap_mul_eq_smul, mul_smul_comm,
      ← hα, ← hβ]
    abel
  have hbb : ∀ z : 𝐂, b * (bar 𝐐 b * z) = normSq b • z := by
    intro z; rw [← mul_assoc, hnb, algebraMap_mul_eq_smul]
  have key : c • (g * hmat 𝐐 a b c * dagger 𝐐 g) 0 0 =
      (a * c - normSq b) • nrd 𝐐 α + nrd 𝐐 y := by
    rw [hN00]
    simp only [nrd, hy, map_add, map_smul, bar_mul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, mul_assoc, hbb]
    module
  obtain ⟨rα, hrα⟩ := Submodule.mem_one.mp hg.1.2.2.1.1
  have hSα : IsScalar 𝐐 (nrd 𝐐 α) := ⟨rα, hrα.symm⟩
  have hSy : IsScalar 𝐐 (nrd 𝐐 y) := by
    refine ⟨c * v - (a * c - normSq b) * rα, ?_⟩
    rw [map_sub, map_mul, map_mul, ← h00, hrα, ← Algebra.smul_def, ← Algebra.smul_def, key]
    abel
  rw [h00, nrd_eq_normSq hSα, nrd_eq_normSq hSy, Algebra.smul_def, Algebra.smul_def,
    ← map_mul, ← map_mul, ← map_add] at key
  have key' := algebraMap_inj' key
  have hv0 : 0 ≤ v := by
    nlinarith [normSq_nonneg α, normSq_nonneg y, mul_nonneg hd.le (normSq_nonneg α)]
  have hv : 0 < v := lt_of_le_of_ne hv0 (fun h => by rw [← h, zero_mul] at hvs; exact hvs.false)
  exact ⟨hv, pos_of_mul_pos_right hvs hv.le, by linarith⟩

variable (ι) in
/-- The cone `M_2(CC_n)_herm^pos` of positive definite Clifford-Hermitian matrices. -/
abbrev PosDefHerm := {A : Matrix (Fin 2) (Fin 2) (Clf (sumSq ι)) // IsPosDefHerm A}

/-- The underlying matrix of `g ∈ SL_2(CC_n)`. -/
abbrev sl2Mat (g : glgSL2Subgroup (sumSq ι)) : Matrix (Fin 2) (Fin 2) 𝐂 :=
  ((g : glgGL2Submonoid 𝐐) : Matrix (Fin 2) (Fin 2) 𝐂)

omit [LinearOrder ι] in
theorem sl2Mat_mem (g : glgSL2Subgroup (sumSq ι)) : sl2Mat g ∈ glgSL2 𝐐 := by
  have h := (glgSL2Subgroup_mem_iff (q := sumSq ι) (g : glgGL2Submonoid (sumSq ι))).1 g.2
  exact h

/-- The left action `g · A = g A g^†` of `SL_2(CC_n)` on `M_2(CC_n)_herm^pos`. -/
noncomputable instance instMulActionPosDefHerm :
    MulAction (glgSL2Subgroup (sumSq ι)) (PosDefHerm ι) where
  smul g A := ⟨sl2Mat g * A.1 * dagger 𝐐 (sl2Mat g), isPosDefHerm_act (sl2Mat_mem g) A.2⟩
  one_smul A := Subtype.ext (by
    change (1 : Matrix (Fin 2) (Fin 2) 𝐂) * A.1 * dagger 𝐐 1 = A.1
    rw [dagger_one, one_mul, mul_one])
  mul_smul g h A := Subtype.ext (by
    change sl2Mat g * sl2Mat h * A.1 * dagger 𝐐 (sl2Mat g * sl2Mat h) =
      sl2Mat g * (sl2Mat h * A.1 * dagger 𝐐 (sl2Mat h)) * dagger 𝐐 (sl2Mat g)
    rw [dagger_mul]; simp only [mul_assoc])

theorem smul_val (g : glgSL2Subgroup (sumSq ι)) (A : PosDefHerm ι) :
    (g • A).1 = sl2Mat g * A.1 * dagger 𝐐 (sl2Mat g) := rfl

/-- The theorem at L4673-4676 of the target (unlabelled, §6.2, `sec:hermitian`).

"There is a well-defined left action of `SL_2(CC_n)` on `M_2(CC_n)_herm^pos` given by
`g · A = g A g^†`. This action respects homothety in the sense that `A` and `B` are homothetic
if and only if `g · A` and `g · B` are for each `g ∈ SL_2(CC_n)`."

The action is the instance `instMulActionPosDefHerm` (a `MulAction`, so `1 · A = A` and
`(gh) · A = g · (h · A)`); its formula and well-definedness (`g A g^† ∈ M_2(CC_n)_herm^pos`)
are the first conjunct, the homothety statement the second.

Divergences / conventions:
* `CC_n` is `Clf (sumSq ι)` for an arbitrary finite linearly ordered index type `ι` (the
  paper has `n - 1` generators); `SL_2(CC_n)` is `glgSL2Subgroup`, i.e. `def:gl2`
  (L1826-1844) with `Δ(g) = 1`.
* `M_2(CC_n)_herm^pos` is encoded in the normal form noted after the definition (L4658-4659,
  L4667): `A = (a b; \bar b c)` with `a, c ∈ ℝ`, `b ∈ V_n`, `a, c > 0`, `ac - |b|² > 0`, where
  `|b|² = normSq b = ∑_S b_S²`. `IsPosDefHerm.isHermitian` records that such `A` has Clifford
  vector entries and `A = A^†`.
* Proof: the paper cites `[Elstrodt1988, Prop 3.3]`. Here, `g A g^† = (g M g^τ) J` with
  `M = A J ∈ X = {(p v; s \bar p)}`, `J = (0 1; 1 0)`, so the shape and Hermitian property
  come from `g X g^τ ⊆ X` (`glgGL2_iff`, proof of `lem:gl-is-group`); `det` is preserved via
  `Δ(g M g^τ) = Δ(M)` (from `g Adj g = Adj g · g = 1`); and the upper left entry is `≥ 0` by
  completing the square `c (gAg^†)_{11} = (ac - |b|²)|α|² + |αb + cβ|²`. -/
theorem L4673_theorem :
    (∀ (g : glgSL2Subgroup (sumSq ι)) (A : Matrix (Fin 2) (Fin 2) 𝐂), IsPosDefHerm A →
      IsPosDefHerm (sl2Mat g * A * dagger 𝐐 (sl2Mat g))) ∧
    (∀ (g : glgSL2Subgroup (sumSq ι)) (A : PosDefHerm ι),
      (g • A).1 = sl2Mat g * A.1 * dagger 𝐐 (sl2Mat g)) ∧
    (∀ (g : glgSL2Subgroup (sumSq ι)) (A B : PosDefHerm ι),
      (∃ k : ℝ, 0 < k ∧ A.1 = k • B.1) ↔ (∃ k : ℝ, 0 < k ∧ (g • A).1 = k • (g • B).1)) := by
  have hk : ∀ (g : glgSL2Subgroup (sumSq ι)) (A B : PosDefHerm ι) (k : ℝ),
      A.1 = k • B.1 → (g • A).1 = k • (g • B).1 := by
    intro g A B k h
    rw [smul_val, smul_val, h, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun g A hA => isPosDefHerm_act (sl2Mat_mem g) hA, smul_val, fun g A B => ?_⟩
  constructor
  · rintro ⟨k, hk0, h⟩; exact ⟨k, hk0, hk g A B k h⟩
  · rintro ⟨k, hk0, h⟩
    refine ⟨k, hk0, ?_⟩
    have := hk g⁻¹ (g • A) (g • B) k h
    rwa [inv_smul_smul, inv_smul_smul] at this

end CliffordNumbers

end CliffAuto.Domains.L4673
