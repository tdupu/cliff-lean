import CliffAuto.Clifford.Basic

/-!
# The map `C₂ → C₆`, `i₁ ↦ i₁i₂i₃i₄i₅`: an `adr` map that is not a map of abstract Clifford algebras

Formalization of the unlabelled example of `cliff-revised-revision-01-auto.tex`
(L3471-3477, the example right after "Every Clifford-stable order ... is an abstract
Clifford algebra"; STATUS row `L3660-example`):

> For `n ∈ ℕ` let `C_n` be the Clifford algebra associated to the form
> `q(x) = ∑_{i=1}^{n-1} x_i²`. The ring homomorphism `C₂ → C₆` taking `i₁` to
> `i₁i₂i₃i₄i₅` is a map of associative difference rings in this sense, but it is not a map
> of abstract Clifford algebras because the image of the Clifford vector `i₁` is not a
> Clifford vector.

## Declarations

1. `sumSq m` (the form `∑_{i<m} x_i²` on `ℝ^m`), `C n := Clf (sumSq (n-1))`, generators
   `gen m j`, `ω = i₁i₂i₃i₄i₅ ∈ C₆`, `ω_mul_ω : ω * ω = -1`, and the algebra map
   `φ : C 2 →ₐ[ℝ] C 6` with `φ_i₁ : φ i₁ = ω` (`φ_unique`: it is the only one).
2. `IsADRHom` (the morphisms of `def:adr`, L3398-3410: algebra maps commuting with the three
   involutions `'`, `*`, `‾`) and `isADRHom_φ`.
3. `ω_not_mem_Vec : ω ∉ Vec (sumSq 5)`, `IsAbsCliffHom` (the morphisms of
   `Ring_R^Clf`, L3417-3428, for the structures `(Clf q, ', *, ‾, Vec q)`) and
   `not_isAbsCliffHom_φ`.
4. Main theorem `exC2C6`: items 1-3 combined.

## Conventions and divergences

* `\CC_n` is the Clifford algebra over `ℝ` (L369-372: `\CC_n = Clf(ℝ^{n-1}, f_{n-1})`).
  Repo convention (`CliffAuto/Clifford/Basic.lean`): the paper's `Clf(W,q)` (`v² = -q(v)`)
  is Mathlib's `CliffordAlgebra (-q)`, so `i_a² = -1` as at L372. The generator `i_a`
  (`1 ≤ a ≤ n-1`) is `gen (n-1) (a-1) = clfι (Pi.single (a-1) 1)` (Lean indices start at 0).
* "The ring homomorphism taking `i₁` to `i₁i₂i₃i₄i₅`" is taken to be the unique `ℝ`-algebra
  map with that value (`φ_unique`); `def:adr` morphisms are `R`-algebra morphisms.
* The involutions `x ↦ x'`, `x ↦ x^*`, `x ↦ x̄` on a Clifford algebra are `parity`,
  `transpose`, `bar` from `Basic.lean` (`def:involutions`). `IsADRHom` and `IsAbsCliffHom`
  are stated only for maps between Clifford algebras with these structures, which is all
  the example needs; the general categories `Ring_R^adr`, `Ring_R^Clf` are not formalized.
* The distinguished submodule of `C_n` is taken to be its Clifford vectors `Vec`
  (`span{1, i_1, …, i_{n-1}}`, L376 and `Basic.lean`). That `(C_n, ', *, ‾, Vec)` satisfies
  the object axioms of an abstract Clifford algebra (saturation, generation,
  `v v̄ ∈ R`) is not checked here: the example's claim concerns only the morphism
  condition `φ(V) ⊆ W`, which is what fails.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-11, working for Taylor Dupuy. All statements, definitions and proofs are
AI-generated and checked by the Lean kernel; fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford.ExC2C6

open CliffordAlgebra CliffAuto.Clifford

/-! ### Item 1: `C_n`, its generators, `ω` and `φ` -/

/-- The form `q(x) = ∑_{i<m} x_i²` on `ℝ^m`. -/
noncomputable def sumSq (m : ℕ) : QuadraticForm ℝ (Fin m → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin m => (1 : ℝ))

/-- `C_n = Clf(ℝ^{n-1}, ∑ x_i²)` in the paper's convention (`i_a² = -1`). -/
abbrev C (n : ℕ) : Type := Clf (sumSq (n - 1))

/-- The generator `i_{j+1} = ι(e_j)` of `Clf(ℝ^m, sumSq m)`. -/
noncomputable def gen (m : ℕ) (j : Fin m) : Clf (sumSq m) := clfι (sumSq m) (Pi.single j 1)

theorem sumSq_single (m : ℕ) (j : Fin m) : sumSq m (Pi.single j 1) = 1 := by
  simp [sumSq, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem polar_sumSq_single {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    QuadraticMap.polar (sumSq m) (Pi.single j 1) (Pi.single k 1) = 0 := by
  simp only [QuadraticMap.polar, sumSq, QuadraticMap.weightedSumSquares_apply, one_smul]
  rw [sub_sub, sub_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hj : i = j
  · subst hj; simp [hjk]
  · by_cases hk : i = k
    · subst hk; simp [hj]
    · simp [hj, hk]

theorem gen_mul_self (m : ℕ) (j : Fin m) : gen m j * gen m j = -1 := by
  rw [gen, clfι_sq, sumSq_single, map_one]

theorem gen_mul_self_assoc (m : ℕ) (j : Fin m) (x : Clf (sumSq m)) :
    gen m j * (gen m j * x) = -x := by
  rw [← mul_assoc, gen_mul_self, neg_one_mul]

theorem gen_swap {m : ℕ} {j k : Fin m} (hjk : j < k) :
    gen m k * gen m j = -(gen m j * gen m k) := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  unfold gen clfι
  rw [ι_mul_ι_add_swap, show QuadraticMap.polar (⇑(-sumSq m)) (Pi.single j 1) (Pi.single k 1)
      = -QuadraticMap.polar (sumSq m) (Pi.single j 1) (Pi.single k 1) by
        simp only [QuadraticMap.polar, neg_apply]; ring,
    polar_sumSq_single hjk.ne, neg_zero, map_zero]

theorem gen_swap_assoc {m : ℕ} {j k : Fin m} (hjk : j < k) (x : Clf (sumSq m)) :
    gen m k * (gen m j * x) = -(gen m j * (gen m k * x)) := by
  rw [← mul_assoc, gen_swap hjk, neg_mul, mul_assoc]

/-- `i₁` in `C₂`. -/
noncomputable abbrev i₁ : C 2 := gen 1 0

/-- `ω = i₁i₂i₃i₄i₅ ∈ C₆`. -/
noncomputable def ω : C 6 := gen 5 0 * gen 5 1 * gen 5 2 * gen 5 3 * gen 5 4

/-- Normal-form rewriting for products of generators: sort by index, cancel squares. -/
macro "gen_normalize" : tactic =>
  `(tactic| simp (disch := decide) only [mul_assoc, gen_mul_self, gen_mul_self_assoc,
      gen_swap, gen_swap_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue])

theorem ω_mul_ω : ω * ω = -1 := by
  rw [ω]; gen_normalize

theorem gen_mul_ω (j : Fin 5) : gen 5 j * ω = ω * gen 5 j := by
  fin_cases j <;> (rw [ω]; gen_normalize)

theorem parity_ω : parity (sumSq 5) ω = -ω := by
  simp only [ω, gen, map_mul, parity_ι, map_neg]; gen_normalize

theorem transpose_gen (m : ℕ) (j : Fin m) : transpose (sumSq m) (gen m j) = gen m j :=
  transpose_ι _ _

theorem transpose_ω : transpose (sumSq 5) ω = ω := by
  simp only [ω, transpose_mul, transpose_gen]; gen_normalize

/-- The linear map `w ↦ w₀ • ω`. -/
noncomputable def φlin : (Fin 1 → ℝ) →ₗ[ℝ] C 6 := (LinearMap.proj 0).smulRight ω

theorem φlin_apply (w : Fin 1 → ℝ) : φlin w = w 0 • ω := rfl

theorem φlin_cond (w : Fin 1 → ℝ) :
    φlin w * φlin w = algebraMap ℝ (C 6) ((-sumSq 1) w) := by
  rw [φlin_apply, smul_mul_smul_comm, ω_mul_ω, neg_apply, map_neg,
    Algebra.algebraMap_eq_smul_one, smul_neg]
  congr 2
  simp [sumSq, QuadraticMap.weightedSumSquares_apply]

/-- The `ℝ`-algebra map `φ : C₂ → C₆` with `φ(i₁) = i₁i₂i₃i₄i₅`. -/
noncomputable def φ : C 2 →ₐ[ℝ] C 6 := CliffordAlgebra.lift (-sumSq 1) ⟨φlin, φlin_cond⟩

theorem φ_ι (w : Fin 1 → ℝ) : φ (clfι (sumSq 1) w) = w 0 • ω := by
  rw [φ, clfι, lift_ι_apply]; rfl

theorem φ_i₁ : φ i₁ = ω := by
  rw [i₁, gen, φ_ι]; simp

/-- `φ` is the only `ℝ`-algebra map `C₂ → C₆` taking `i₁` to `ω`. -/
theorem φ_unique (g : C 2 →ₐ[ℝ] C 6) (hg : g i₁ = ω) : g = φ := by
  have hw : ∀ w : Fin 1 → ℝ, clfι (sumSq 1) w = w 0 • i₁ := by
    intro w
    rw [i₁, gen, ← map_smul]; congr 1
    ext i; fin_cases i; simp
  apply CliffordAlgebra.hom_ext
  ext w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← clfι, hw, map_smul, map_smul, hg, φ_i₁]

/-! ### Item 2: `φ` is a map of associative difference rings -/

/-- The morphisms of `def:adr` (L3398-3410) between Clifford algebras: `R`-algebra maps
commuting with the involutions `x ↦ x'`, `x ↦ x^*`, `x ↦ x̄`. -/
def IsADRHom {R W W' : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W']
    [Module R W'] {q : QuadraticForm R W} {q' : QuadraticForm R W'} (f : Clf q →ₐ[R] Clf q') :
    Prop :=
  ∀ x, f (parity q x) = parity q' (f x) ∧ f (transpose q x) = transpose q' (f x) ∧
    f (bar q x) = bar q' (f x)

theorem φ_parity (x : C 2) : φ (parity (sumSq 1) x) = parity (sumSq 5) (φ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι w =>
    rw [parity_ι, φ_ι, ← clfι, φ_ι, map_smul, parity_ω, Pi.neg_apply, neg_smul, smul_neg]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem φ_transpose (x : C 2) : φ (transpose (sumSq 1) x) = transpose (sumSq 5) (φ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [transpose_algebraMap, AlgHom.commutes, transpose_algebraMap]
  | ι w => rw [← clfι, transpose_ι, φ_ι, map_smul, transpose_ω]
  | mul a b ha hb => rw [transpose_mul, map_mul, ha, hb, map_mul, transpose_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem φ_bar (x : C 2) : φ (bar (sumSq 1) x) = bar (sumSq 5) (φ x) := by
  rw [bar_apply, bar_apply, ← transpose, φ_parity, φ_transpose]

theorem isADRHom_φ : IsADRHom φ := fun x => ⟨φ_parity x, φ_transpose x, φ_bar x⟩

/-! ### Item 3: `ω` is not a Clifford vector, so `φ` is not a map of abstract Clifford algebras -/

/-- The morphisms of `Ring_R^Clf` (L3417-3428) between Clifford algebras with distinguished
submodules their Clifford vectors: `adr` morphisms with `f(Vec q) ⊆ Vec q'`. -/
def IsAbsCliffHom {R W W' : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] {q : QuadraticForm R W} {q' : QuadraticForm R W'}
    (f : Clf q →ₐ[R] Clf q') : Prop :=
  IsADRHom f ∧ ∀ v ∈ Vec q, f v ∈ Vec q'

/-- In the real vector space `C₆`, `Y = -Y` forces `Y = 0`. -/
theorem eq_zero_of_eq_neg {Y : C 6} (h : Y = -Y) : Y = 0 := by
  have h2 : (2 : ℝ) • Y = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel Y
  rwa [smul_eq_zero, or_iff_right two_ne_zero] at h2

/-- `ω = i₁i₂i₃i₄i₅` is not a Clifford vector of `C₆`. -/
theorem ω_not_mem_Vec : ω ∉ Vec (sumSq 5) := by
  intro h
  obtain ⟨a, w, hw⟩ := (mem_Vec_iff _ _).1 h
  set A := algebraMap ℝ (C 6) a
  set X := clfι (sumSq 5) w
  -- Step 1: the scalar part vanishes, since `ω' = -ω`.
  have hA : A = 0 := by
    have h1 := parity_ω
    rw [hw, map_add, AlgHom.commutes, parity_ι, map_neg] at h1
    refine eq_zero_of_eq_neg ?_
    have h2 : A + A = (A - X) + (A + X) := by abel
    rw [show A - X = -(A + X) from (sub_eq_add_neg _ _).trans h1, neg_add_cancel] at h2
    rw [← add_eq_zero_iff_eq_neg]; exact h2
  have hωX : ω = X := by rw [hw, hA, zero_add]
  -- Step 2: `X i₁` is a scalar `c`, since `ω` commutes with `i₁`.
  set e0 := gen 5 0
  set e1 := gen 5 1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, X * e0 = algebraMap ℝ (C 6) c := by
    refine ⟨QuadraticMap.polar (-sumSq 5) w (Pi.single 0 1) / 2, ?_⟩
    have hsw : X * e0 + e0 * X =
        algebraMap ℝ (C 6) (QuadraticMap.polar (-sumSq 5) w (Pi.single 0 1)) :=
      ι_mul_ι_add_swap _ _
    have hcomm : e0 * X = X * e0 := by rw [← hωX]; exact gen_mul_ω 0
    rw [hcomm, ← two_smul ℝ] at hsw
    calc X * e0 = (2 : ℝ)⁻¹ • ((2 : ℝ) • (X * e0)) := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = _ := by rw [hsw, Algebra.smul_def, ← map_mul, inv_mul_eq_div]
  -- Step 3: `ω = -(c • i₁)`.
  have hωc : ω = -(c • e0) := by
    rw [Algebra.smul_def, ← hc, mul_assoc, gen_mul_self, mul_neg_one, neg_neg, hωX]
  -- Step 4: `c • i₁ = 0`, since `ω` commutes with `i₂`.
  have hc0 : c • e0 = 0 := by
    have h1 : e1 * ω = ω * e1 := gen_mul_ω 1
    rw [hωc, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      gen_swap (by decide : (0 : Fin 5) < 1), smul_neg, neg_neg] at h1
    have h2 : c • (e0 * e1) = 0 := eq_zero_of_eq_neg h1
    have h3 := congrArg (· * e1) h2
    have hee : e1 * e1 = -1 := gen_mul_self 5 1
    simp only [smul_mul_assoc, mul_assoc, hee, zero_mul, mul_neg_one, smul_neg,
      neg_eq_zero] at h3
    exact h3
  -- Step 5: then `ω = 0`, contradicting `ω² = -1`.
  have hω0 : ω = 0 := by rw [hωc, hc0, neg_zero]
  have h1 := ω_mul_ω
  rw [hω0, zero_mul, zero_eq_neg] at h1
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact one_ne_zero h1

/-- `φ` does not send the Clifford vector `i₁` to a Clifford vector. -/
theorem φ_i₁_not_mem_Vec : i₁ ∈ Vec (sumSq 1) ∧ φ i₁ ∉ Vec (sumSq 5) :=
  ⟨clfι_mem_Vec _ _, by rw [φ_i₁]; exact ω_not_mem_Vec⟩

theorem not_isAbsCliffHom_φ : ¬ IsAbsCliffHom φ :=
  fun h => φ_i₁_not_mem_Vec.2 (h.2 _ φ_i₁_not_mem_Vec.1)

/-! ### Main theorem -/

/-- The unlabelled example of `cliff-revised-revision-01-auto.tex` L3471-3477
(STATUS row `L3660-example`): the `ℝ`-algebra map `φ : C₂ → C₆` with
`φ(i₁) = i₁i₂i₃i₄i₅` (unique by `φ_unique`) is a map of associative difference rings
(it commutes with `'`, `*`, `‾`), but the image of the Clifford vector `i₁` is not a
Clifford vector, so `φ` is not a map of abstract Clifford algebras.
Divergences: see the module docstring (objects `(C_n, ', *, ‾, Vec)` are not checked to be
abstract Clifford algebras; only the morphism conditions are formalized). -/
theorem exC2C6 :
    φ i₁ = gen 5 0 * gen 5 1 * gen 5 2 * gen 5 3 * gen 5 4 ∧ IsADRHom φ ∧
      i₁ ∈ Vec (sumSq 1) ∧ φ i₁ ∉ Vec (sumSq 5) ∧ ¬ IsAbsCliffHom φ :=
  ⟨φ_i₁, isADRHom_φ, φ_i₁_not_mem_Vec.1, φ_i₁_not_mem_Vec.2, not_isAbsCliffHom_φ⟩

end CliffAuto.Clifford.ExC2C6
