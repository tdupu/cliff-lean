import CliffAuto.Orders.CliffordConjugacy
import CliffAuto.Orders.Basic
import CliffAuto.CasesLarge.Lemmas
import CliffAuto.Clifford.CharPolyVec

/-!
# `ex:113`, part 1: the algebra `(-1,-1,-3 / ℚ)` and its concrete model

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:113`
(L558–569) and `sec:1-1-3` (L7175–7272). See `CliffAuto/CasesSmall/Ex113.lean` for the main
statement and the list of divergences.

The paper's `(-1,-1,-3 / ℚ)` is the Clifford algebra `Clf(ℚ³, x₁² + x₂² + 3x₃²)` with
generators `i₁, i₂` and `a₃ = √3 i₃` (`i₁² = i₂² = -1`, `a₃² = -3`, L7177). In the paper's
convention `v² = -q(v)` this is Mathlib's `CliffordAlgebra (-q)`, i.e. `Clf q` with
`q = weightedSumSquares ![1, 1, 3]` (`K` below). Exact computations are done in the
structure-constant model `A = CliffCases.Cl 3 ![-1, -1, -3]` (the model of
`CliffAuto/CasesLarge/C113.lean`), with basis `1, i₁, i₂, i₁i₂, a₃, i₁a₃, i₂a₃, i₁i₂a₃` in
magma's order (L7178–7180). This file proves that the lift `Φ : K → A` of
`ι(w) ↦ w₀ i₁ + w₁ i₂ + w₂ a₃` is an algebra isomorphism and that it intertwines reversion,
the main involution and Clifford conjugation. The set-up follows
`CliffAuto/CasesO4/O4Euclidean.lean` (signature `(-1,-1,-1)`), adapted to `(-1,-1,-3)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The
statements and proofs are AI-generated and checked by the Lean kernel; no human has reviewed
this file yet. Responsibility for the mathematics stays with the human authors of the
manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex113

open CliffCases Matrix CliffordAlgebra CliffAuto.Clifford

/-- The signature `(-1,-1,-3)`: `i₁² = i₂² = -1`, `a₃² = -3`. -/
abbrev G : Fin 3 → ℤ := ![-1, -1, -3]

/-- The concrete model of `(-1,-1,-3 / ℚ)`. -/
abbrev A := Cl 3 G

theorem cocycle_A : cocycleCheck 3 G = true := by decide +kernel

theorem A_mul_assoc (x y z : A) : x * y * z = x * (y * z) :=
  (mul_assoc_of_cocycle cocycle_A x y z).symm

instance ringA : Ring A where
  __ := (inferInstance : AddCommGroup A)
  mul := (· * ·)
  one := 1
  mul_assoc := A_mul_assoc
  one_mul := Cl.one_mul
  mul_one := Cl.mul_one
  left_distrib := Cl.mul_add
  right_distrib := Cl.add_mul
  zero_mul := Cl.zero_mul
  mul_zero := Cl.mul_zero

instance algebraA : Algebra ℚ A := Algebra.ofModule Cl.smul_mul Cl.mul_smul

def i1 : A := Cl.mk ![0, 1, 0, 0, 0, 0, 0, 0]
def i2 : A := Cl.mk ![0, 0, 1, 0, 0, 0, 0, 0]
/-- `a₃ = √3 i₃`. -/
def a3 : A := Cl.mk ![0, 0, 0, 0, 1, 0, 0, 0]

theorem rels : i1 * i1 = -1 ∧ i2 * i2 = -1 ∧ a3 * a3 = (-3 : ℚ) • 1 ∧ i2 * i1 = -(i1 * i2) ∧
    a3 * i1 = -(i1 * a3) ∧ a3 * i2 = -(i2 * a3) := by decide +kernel

theorem algebraMap_A (r : ℚ) : algebraMap ℚ A r = r • (1 : A) := Algebra.algebraMap_eq_smul_one r

theorem one_lit : (1 : A) = Cl.mk ![1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- `w ↦ w₀ i₁ + w₁ i₂ + w₂ a₃`. -/
def fvec : (Fin 3 → ℚ) →ₗ[ℚ] A where
  toFun w := w 0 • i1 + w 1 • i2 + w 2 • a3
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

/-- The quadratic form `x₁² + x₂² + 3x₃²` of the paper's `(-1,-1,-3 / ℚ)`. -/
noncomputable abbrev q113 : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (![1, 1, 3] : Fin 3 → ℚ)

theorem q113_apply (w : Fin 3 → ℚ) : q113 w = w 0 * w 0 + w 1 * w 1 + 3 * (w 2 * w 2) := by
  simp [q113, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]

theorem fvec_sq (w : Fin 3 → ℚ) :
    fvec w * fvec w = algebraMap ℚ A ((-q113) w) := by
  obtain ⟨h11, h22, h33, h21, h31, h32⟩ := rels
  rw [_root_.neg_apply, q113_apply, algebraMap_A]
  change (w 0 • i1 + w 1 • i2 + w 2 • a3) * (w 0 • i1 + w 1 • i2 + w 2 • a3) = _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h11, h22, h33, h21,
    h31, h32]
  module

/-- The paper's `(-1,-1,-3 / ℚ) = Clf(ℚ³, x₁² + x₂² + 3x₃²)`, i.e. Mathlib's
`CliffordAlgebra (-(x₁² + x₂² + 3x₃²))`. -/
abbrev K := Clf q113

/-- The algebra map `Clf(ℚ³, x₁² + x₂² + 3x₃²) → A`, `ι(w) ↦ w₀ i₁ + w₁ i₂ + w₂ a₃`. -/
noncomputable def Φh : K →ₐ[ℚ] A := CliffordAlgebra.lift (-q113) ⟨fvec, fvec_sq⟩

theorem Φh_ι (w : Fin 3 → ℚ) : Φh (clfι q113 w) = fvec w := by
  simp [Φh, clfι]

theorem blades :
    Cl.blade 0 = (1 : A) ∧ Cl.blade 1 = i1 ∧ Cl.blade 2 = i2 ∧ Cl.blade 3 = i1 * i2 ∧
    Cl.blade 4 = a3 ∧ Cl.blade 5 = i1 * a3 ∧ Cl.blade 6 = i2 * a3 ∧
    Cl.blade 7 = i1 * i2 * a3 := by decide +kernel

/-- The generators `i₁ = ι(e₀)`, `i₂ = ι(e₁)`, `a₃ = ι(e₂)` of the paper's
`(-1,-1,-3 / ℚ)`. -/
noncomputable def e (j : Fin 3) : K := clfι q113 (Pi.single j 1)

theorem Φh_e0 : Φh (e 0) = i1 := by
  rw [e, Φh_ι]; change (Pi.single 0 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp
theorem Φh_e1 : Φh (e 1) = i2 := by
  rw [e, Φh_ι]; change (Pi.single 1 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp
theorem Φh_e2 : Φh (e 2) = a3 := by
  rw [e, Φh_ι]; change (Pi.single 2 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp

theorem Φh_surjective : Function.Surjective Φh := by
  intro x
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := blades
  have hb : ∀ k : Fin (2 ^ 3), (Cl.blade k.val : A) ∈ Φh.range := by
    have g1 : i1 ∈ Φh.range := ⟨_, Φh_e0⟩
    have g2 : i2 ∈ Φh.range := ⟨_, Φh_e1⟩
    have g3 : a3 ∈ Φh.range := ⟨_, Φh_e2⟩
    intro k
    fin_cases k
    · exact h0 ▸ Subalgebra.one_mem _
    · exact h1 ▸ g1
    · exact h2 ▸ g2
    · exact h3 ▸ Subalgebra.mul_mem _ g1 g2
    · exact h4 ▸ g3
    · exact h5 ▸ Subalgebra.mul_mem _ g1 g3
    · exact h6 ▸ Subalgebra.mul_mem _ g2 g3
    · exact h7 ▸ Subalgebra.mul_mem _ (Subalgebra.mul_mem _ g1 g2) g3
  have : x ∈ Φh.range := by
    rw [Cl.eq_sum_blade x]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hb k) _
  exact this

instance : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ (Fin (2 ^ 3) → ℚ))

instance : FiniteDimensional ℚ K :=
  Module.Basis.finiteDimensional_of_finite (clfBasis q113 (Pi.basisFun ℚ (Fin 3)))

theorem finrank_A : Module.finrank ℚ A = 8 :=
  show Module.finrank ℚ (Fin (2 ^ 3) → ℚ) = 8 by simp

theorem finrank_K : Module.finrank ℚ K = 8 := by
  rw [Module.finrank_eq_card_basis (clfBasis q113 (Pi.basisFun ℚ (Fin 3)))]
  simp [Fintype.card_finset]

theorem Φh_bijective : Function.Bijective Φh := by
  refine ⟨?_, Φh_surjective⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_K.trans finrank_A.symm) (f := Φh.toLinearMap)).2 Φh_surjective

/-- The isomorphism of `(-1,-1,-3 / ℚ)` with its concrete model. -/
noncomputable def Φ : K ≃ₐ[ℚ] A := AlgEquiv.ofBijective Φh Φh_bijective

theorem Φ_apply (x : K) : Φ x = Φh x := rfl

theorem Φ_e0 : Φ (e 0) = i1 := Φh_e0
theorem Φ_e1 : Φ (e 1) = i2 := Φh_e1
theorem Φ_e2 : Φ (e 2) = a3 := Φh_e2

instance : Nontrivial A := ⟨⟨0, 1, by decide +kernel⟩⟩

instance : Nontrivial K := Φ.symm.injective.nontrivial

/-! ### The involutions of the model and of `K` -/

/-- Reversion of the model as a linear map. -/
def revL : A →ₗ[ℚ] A where
  toFun := Cl.rev
  map_add' x y := by funext k; simp only [Cl.rev, Cl.add_apply]; split_ifs <;> ring
  map_smul' r x := by funext k; simp only [Cl.rev, Cl.smul_apply, RingHom.id_apply]; split_ifs <;> ring

/-- The main involution of the model as a linear map. -/
def parL : A →ₗ[ℚ] A where
  toFun := Cl.par
  map_add' x y := by funext k; simp only [Cl.par, Cl.add_apply]; split_ifs <;> ring
  map_smul' r x := by funext k; simp only [Cl.par, Cl.smul_apply, RingHom.id_apply]; split_ifs <;> ring

/-- Clifford conjugation of the model as a linear map. -/
def conjL : A →ₗ[ℚ] A := revL ∘ₗ parL

theorem conjL_apply (x : A) : conjL x = Cl.conj x := rfl

/-- The standard basis of the model. -/
noncomputable def bA : Module.Basis (Fin (2 ^ 3)) ℚ A :=
  latBasis (g := G) 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)

theorem bA_apply (k : Fin (2 ^ 3)) : bA k = Cl.mk ((1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) k) :=
  latBasis_apply _ _ _ _ k

theorem rev_mul (x y : A) : Cl.rev (x * y) = Cl.rev y * Cl.rev x := by
  have h : (LinearMap.mul ℚ A).compr₂ revL =
      ((LinearMap.mul ℚ A).flip.compl₁₂ revL revL) := by
    refine LinearMap.ext_basis bA bA fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', bA_apply]
    change Cl.rev _ = Cl.rev _ * Cl.rev _
    revert i j; decide +kernel
  exact LinearMap.congr_fun₂ h x y

theorem par_mul (x y : A) : Cl.par (x * y) = Cl.par x * Cl.par y := by
  have h : (LinearMap.mul ℚ A).compr₂ parL =
      ((LinearMap.mul ℚ A).compl₁₂ parL parL) := by
    refine LinearMap.ext_basis bA bA fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', bA_apply]
    change Cl.par _ = Cl.par _ * Cl.par _
    revert i j; decide +kernel
  exact LinearMap.congr_fun₂ h x y

theorem conj_mul (x y : A) : Cl.conj (x * y) = Cl.conj y * Cl.conj x := by
  simp only [Cl.conj, par_mul, rev_mul]

theorem rev_smul_one (r : ℚ) : Cl.rev (r • (1 : A)) = r • 1 := by
  rw [show Cl.rev (r • (1 : A)) = revL (r • 1) from rfl, map_smul]
  congr 1; decide +kernel

theorem par_smul_one (r : ℚ) : Cl.par (r • (1 : A)) = r • 1 := by
  rw [show Cl.par (r • (1 : A)) = parL (r • 1) from rfl, map_smul]
  congr 1; decide +kernel

theorem rev_fvec (w : Fin 3 → ℚ) : Cl.rev (fvec w) = fvec w := by
  change revL (w 0 • i1 + w 1 • i2 + w 2 • a3) = _
  simp only [map_add, map_smul]
  have h : revL i1 = i1 ∧ revL i2 = i2 ∧ revL a3 = a3 := by decide +kernel
  rw [h.1, h.2.1, h.2.2]; rfl

theorem par_fvec (w : Fin 3 → ℚ) : Cl.par (fvec w) = -fvec w := by
  change parL (w 0 • i1 + w 1 • i2 + w 2 • a3) = -(w 0 • i1 + w 1 • i2 + w 2 • a3)
  simp only [map_add, map_smul]
  have h : parL i1 = -i1 ∧ parL i2 = -i2 ∧ parL a3 = -a3 := by decide +kernel
  rw [h.1, h.2.1, h.2.2]; simp only [smul_neg, neg_add]

theorem Φ_reverse (x : K) : Φ (CliffordAlgebra.reverse x) = Cl.rev (Φ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [CliffordAlgebra.reverse.commutes, AlgEquiv.commutes, algebraMap_A,
      rev_smul_one]
  | ι v => rw [CliffordAlgebra.reverse_ι, Φ_apply, ← clfι, Φh_ι, rev_fvec]
  | mul a b ha hb => rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, ha, hb, rev_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]; exact (map_add revL _ _).symm

theorem Φ_involute (x : K) : Φ (CliffordAlgebra.involute x) = Cl.par (Φ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgEquiv.commutes, algebraMap_A, par_smul_one]
  | ι v => rw [CliffordAlgebra.involute_ι, map_neg, Φ_apply, ← clfι, Φh_ι, par_fvec]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, par_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]; exact (map_add parL _ _).symm

theorem Φ_bar (x : K) : Φ (bar q113 x) = Cl.conj (Φ x) := by
  rw [bar_apply, Φ_involute, Φ_reverse]
  funext k; simp only [Cl.conj, Cl.rev, Cl.par]; split_ifs <;> simp

theorem Φ_smul_one (r : ℚ) : Φ (algebraMap ℚ K r) = r • (1 : A) := by
  rw [AlgEquiv.commutes, algebraMap_A]

theorem coords_smul_one (r : ℚ) : Cl.coords (r • (1 : A)) 0 = r := by
  change r * (1 : A) 0 = r
  rw [show (1 : A) 0 = 1 from rfl, mul_one]

theorem algebraMap_injK : Function.Injective (algebraMap ℚ K) := by
  intro r s h
  have h1 := congrArg Φ h
  rw [Φ_smul_one, Φ_smul_one] at h1
  have h2 := congrArg (fun y => Cl.coords y 0) h1
  simp only [coords_smul_one] at h2
  exact h2

end CliffAuto.CasesSmall.Ex113
