import CliffAuto.Orders.EuclideanOrders
import CliffAuto.CasesLarge.Lemmas

/-!
# `L6827-theorem`: `𝒪₄` is Clifford-Euclidean but not Clifford-principal

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
theorem at L6827-6830 (`sec:maximal-c4`), with its proof L6831-6842, the description of `𝒪₄`
(L6805-6816), `def:clifford-euclidean` (L3137-3150), the definition of Clifford-principal
(L3349-3353) and `thm:clifford-euclidean-orders` (L3460-3462).
Main declaration: `CliffAuto.CasesO4.O4Euclidean.O4_clifford_euclidean_not_principal`.

## Set-up

`K = (-1,-1,-1 / ℚ)` is `Clf(ℚ³, x₁²+x₂²+x₃²)`, i.e. Mathlib's `CliffordAlgebra (-q)` (the
paper's `Clf(W,q)` has `v² = -q(v)`). Exact computations are done in the structure-constant
model `A = CliffCases.Cl 3 (fun _ => -1)` of `CliffAuto/CasesLarge/Model.lean`. This file gives
`A` a ring and `ℚ`-algebra structure, and proves that the lift `Φ : K → A` of
`ι(w) ↦ w₀ i₁ + w₁ i₂ + w₂ i₃` is an algebra isomorphism (surjective, and both sides have
dimension `8`). `Φ` intertwines reversion, the main involution and Clifford conjugation. The
Hermite basis of `𝒪₄` is copied from `CliffAuto/CasesLarge/C111.lean` (not imported).

## Proof

* Clifford-Euclidean: `EuclideanOrders.clifford_euclidean_orders`, with `IsOrder 𝒪₄`,
  `*`-stability, `Vec(𝒪₄) = ½ Λ_C` for `C = ⟨1111⟩` and `ρ(Λ_C) ≤ √2 < 2`. For the last bound,
  every `y ∈ ℝ⁴` is within `√2` of an all-even or an all-odd integer vector.
* Not Clifford-principal: the right ideal `a𝒪₄ + b𝒪₄` has an explicit Hermite basis (checked by
  the kernel) and index `2304 = 9·4⁴`. For `g ∈ 𝒪₄^mon` with `g ḡ = n`, the index of `g𝒪₄` is
  `|det(z ↦ g z)|`. In the basis adapted to the central idempotents `(1 ± i₁₂₃)/2`, that
  matrix is block diagonal with two quaternionic blocks, so `det = (s₊ s₋)²`, where `s₊` and
  `s₋` are the norms of the two components. Also `det(z ↦ g z) · det(z ↦ ḡ z) = n⁸`, and both
  determinants are equal, so `det = n⁴`. Since `2304` is not a rational fourth power, there is
  no such `g`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running as a
subagent in Claude Code) on 2026-11-10, working for Taylor Dupuy. The Hermite basis of
`a𝒪₄ + b𝒪₄`, its integer expression in the generators `a oᵢ, b oᵢ`, and the change-of-basis
matrices were computed by the agent with exact arithmetic in Python (`fractions`, `sympy`). The
Lean kernel re-checks every one of them. The Lean statements are AI translations of the
manuscript statements, and the proofs are AI-generated and checked by Lean. No human has
reviewed this file yet. Responsibility for the mathematics remains with the human authors of the
manuscript.
-/

namespace CliffAuto.CasesO4.O4Euclidean

open CliffCases Matrix

/-- The signature `(-1,-1,-1)`. -/
abbrev G : Fin 3 → ℤ := fun _ => -1

/-- The concrete model of `(-1,-1,-1 / ℚ)`. -/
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
def i3 : A := Cl.mk ![0, 0, 0, 0, 1, 0, 0, 0]

theorem rels : i1 * i1 = -1 ∧ i2 * i2 = -1 ∧ i3 * i3 = -1 ∧ i2 * i1 = -(i1 * i2) ∧
    i3 * i1 = -(i1 * i3) ∧ i3 * i2 = -(i2 * i3) := by decide +kernel


theorem algebraMap_A (r : ℚ) : algebraMap ℚ A r = r • (1 : A) := Algebra.algebraMap_eq_smul_one r

/-- `w ↦ w₀ i₁ + w₁ i₂ + w₂ i₃`. -/
def fvec : (Fin 3 → ℚ) →ₗ[ℚ] A where
  toFun w := w 0 • i1 + w 1 • i2 + w 2 • i3
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

open CliffAuto.Orders.EuclideanOrders CliffAuto.Clifford in
theorem fvec_sq (w : Fin 3 → ℚ) :
    fvec w * fvec w = algebraMap ℚ A ((-(sumSq 3)) w) := by
  obtain ⟨h11, h22, h33, h21, h31, h32⟩ := rels
  have hq : (-(sumSq 3)) w = -(w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by
    rw [_root_.neg_apply, sumSq_apply, Fin.sum_univ_three]
  rw [hq, algebraMap_A]
  change (w 0 • i1 + w 1 • i2 + w 2 • i3) * (w 0 • i1 + w 1 • i2 + w 2 • i3) = _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h11, h22, h33, h21,
    h31, h32]
  module


open CliffAuto.Orders.EuclideanOrders CliffAuto.Clifford

/-- The paper's `(-1,-1,-1 / ℚ) = Clf(ℚ³, x₁²+x₂²+x₃²)`, i.e. Mathlib's
`CliffordAlgebra (-(x₁²+x₂²+x₃²))`. -/
abbrev K := Clf (sumSq 3)

/-- The algebra map `Clf(ℚ³, ∑ xⱼ²) → A`, `ι(w) ↦ w₀ i₁ + w₁ i₂ + w₂ i₃`. -/
noncomputable def Φh : K →ₐ[ℚ] A := CliffordAlgebra.lift (-(sumSq 3)) ⟨fvec, fvec_sq⟩

theorem Φh_ι (w : Fin 3 → ℚ) : Φh (clfι (sumSq 3) w) = fvec w := by
  simp [Φh, clfι]

theorem blades :
    Cl.blade 0 = (1 : A) ∧ Cl.blade 1 = i1 ∧ Cl.blade 2 = i2 ∧ Cl.blade 3 = i1 * i2 ∧
    Cl.blade 4 = i3 ∧ Cl.blade 5 = i1 * i3 ∧ Cl.blade 6 = i2 * i3 ∧
    Cl.blade 7 = i1 * i2 * i3 := by decide +kernel

/-- The generators `i_j = ι(e_j)` of the paper's `(-1,-1,-1 / ℚ)`. -/
noncomputable def e (j : Fin 3) : K := clfι (sumSq 3) (Pi.single j 1)

theorem Φh_e0 : Φh (e 0) = i1 := by
  rw [e, Φh_ι]; change (Pi.single 0 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp
theorem Φh_e1 : Φh (e 1) = i2 := by
  rw [e, Φh_ι]; change (Pi.single 1 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp
theorem Φh_e2 : Φh (e 2) = i3 := by
  rw [e, Φh_ι]; change (Pi.single 2 1 : Fin 3 → ℚ) 0 • i1 + _ + _ = _; simp

theorem Φh_surjective : Function.Surjective Φh := by
  intro x
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := blades
  have hb : ∀ k : Fin (2 ^ 3), (Cl.blade k.val : A) ∈ Φh.range := by
    have g1 : i1 ∈ Φh.range := ⟨_, Φh_e0⟩
    have g2 : i2 ∈ Φh.range := ⟨_, Φh_e1⟩
    have g3 : i3 ∈ Φh.range := ⟨_, Φh_e2⟩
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
  Module.Basis.finiteDimensional_of_finite (clfBasis (sumSq 3) (Pi.basisFun ℚ (Fin 3)))

theorem finrank_A : Module.finrank ℚ A = 8 :=
  show Module.finrank ℚ (Fin (2 ^ 3) → ℚ) = 8 by simp

theorem finrank_K : Module.finrank ℚ K = 8 := by
  rw [Module.finrank_eq_card_basis (clfBasis (sumSq 3) (Pi.basisFun ℚ (Fin 3)))]
  simp [Fintype.card_finset]

theorem Φh_bijective : Function.Bijective Φh := by
  refine ⟨?_, Φh_surjective⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_K.trans finrank_A.symm) (f := Φh.toLinearMap)).2 Φh_surjective
  exact this

/-- The isomorphism of `(-1,-1,-1 / ℚ)` with its concrete model. -/
noncomputable def Φ : K ≃ₐ[ℚ] A := AlgEquiv.ofBijective Φh Φh_bijective

theorem Φ_apply (x : K) : Φ x = Φh x := rfl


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

theorem rev_smul_one (r : ℚ) : Cl.rev (r • (1 : A)) = r • 1 := by
  rw [show Cl.rev (r • (1 : A)) = revL (r • 1) from rfl, map_smul]
  congr 1; decide +kernel

theorem par_smul_one (r : ℚ) : Cl.par (r • (1 : A)) = r • 1 := by
  rw [show Cl.par (r • (1 : A)) = parL (r • 1) from rfl, map_smul]
  congr 1; decide +kernel

theorem rev_fvec (w : Fin 3 → ℚ) : Cl.rev (fvec w) = fvec w := by
  change revL (w 0 • i1 + w 1 • i2 + w 2 • i3) = _
  simp only [map_add, map_smul]
  have h : revL i1 = i1 ∧ revL i2 = i2 ∧ revL i3 = i3 := by decide +kernel
  rw [h.1, h.2.1, h.2.2]; rfl

theorem par_fvec (w : Fin 3 → ℚ) : Cl.par (fvec w) = -fvec w := by
  change parL (w 0 • i1 + w 1 • i2 + w 2 • i3) = -(w 0 • i1 + w 1 • i2 + w 2 • i3)
  simp only [map_add, map_smul]
  have h : parL i1 = -i1 ∧ parL i2 = -i2 ∧ parL i3 = -i3 := by decide +kernel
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

theorem Φ_bar (x : K) : Φ (bar (sumSq 3) x) = Cl.conj (Φ x) := by
  rw [bar_apply, Φ_involute, Φ_reverse]
  funext k; simp only [Cl.conj, Cl.rev, Cl.par]; split_ifs <;> simp


/-! ### The order `𝒪₄` -/

/-- `(1 + i₁₂₃)/2` in the model (copied from `CliffAuto/CasesLarge/C111.lean`, `h123`). -/
def h123 : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, 0, 1/2]

/-- `ζ = (1 + i₁ + i₂ + i₃)/2` in the model (copied from `C111.lean`, `ζ`). -/
def ζm : A := Cl.mk ![1/2, 1/2, 1/2, 0, 1/2, 0, 0, 0]

/-- Hermite basis of `𝒪₄` (rows) in the model; copied from `CliffAuto/CasesLarge/C111.lean`
(`O4B`). -/
def O4B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/4, 1/4, 1/4, 1/4, 1/4, 3/4, 1/4, 3/4;
    0, 1/2, 0, 0, 0, 0, 1/2, 0;
    0, 0, 1/2, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, 0, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Inverse of `O4B`; copied from `C111.lean` (`O4D`). -/
def O4D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![4, -2, -2, -2, -2, 0, 2, -1;
    0, 2, 0, 0, 0, 0, -1, 0;
    0, 0, 2, 0, 0, -1, 0, 0;
    0, 0, 0, 2, 0, -1, -1, -1;
    0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

theorem O4B_mul_O4D : O4B * O4D = 1 := by
  apply eq_of_matBeq; decide +kernel
theorem O4D_mul_O4B : O4D * O4B = 1 := by
  apply eq_of_matBeq; decide +kernel

/-- The lattice of `𝒪₄` in the model. -/
def O4L : AddSubgroup A := lat O4B

theorem mem_O4L_iff (x : A) : x ∈ O4L ↔ latCheck O4D x = true :=
  (latCheck_iff O4B O4D O4B_mul_O4D O4D_mul_O4B x).symm

theorem O4L_isOrder : CliffCases.IsOrder O4L := by
  apply lat_isOrder O4B O4D O4B_mul_O4D O4D_mul_O4B <;> decide +kernel

/-- `𝒪₄` as a subring of the model. -/
def O4S : Subring A where
  carrier := O4L
  mul_mem' {x y} hx hy := O4L_isOrder.mul_mem x y hx hy
  one_mem' := O4L_isOrder.one_mem
  add_mem' := O4L.add_mem
  zero_mem' := O4L.zero_mem
  neg_mem' := O4L.neg_mem

/-- The rows of `O4B` as words in `i₁`, `(1+i₁₂₃)/2`, `ζ`; copied from `C111.lean`
(`O4B_rows`). -/
theorem O4B_rows :
    Cl.mk (O4B 0) = h123 + h123 * ζm - i1 * h123 + i1 * ζm ∧
    Cl.mk (O4B 1) = i1 - i1 * h123 ∧
    Cl.mk (O4B 2) = h123 * ζm - i1 * h123 + i1 * h123 * ζm ∧
    Cl.mk (O4B 3) = h123 - i1 * h123 + i1 * ζm ∧
    Cl.mk (O4B 4) = h123 * ζm - i1 * h123 + i1 * ζm - i1 * h123 * ζm ∧
    Cl.mk (O4B 5) = 1 - h123 - ζm + (h123 * ζm + h123 * ζm) - i1 * h123 + i1 * ζm ∧
    Cl.mk (O4B 6) = i1 - (i1 * h123 + i1 * h123) ∧
    Cl.mk (O4B 7) = -1 + (h123 + h123) := by
  decide +kernel

/-- `(1 + i₁ i₂ i₃)/2 ∈ (-1,-1,-1 / ℚ)`. -/
noncomputable def h123K : K := (1/2 : ℚ) • (1 + e 0 * e 1 * e 2)

/-- `ζ = (1 + i₁ + i₂ + i₃)/2 ∈ (-1,-1,-1 / ℚ)`. -/
noncomputable def ζK : K := (1/2 : ℚ) • (1 + e 0 + e 1 + e 2)

/-- **The order `𝒪₄`** (`sec:1-1-1`, L6807 of the auto tex): the subring of
`(-1,-1,-1 / ℚ)` generated by `i₁, i₂, i₃, (1 + i₁₂₃)/2` and `ζ = (1 + i₁ + i₂ + i₃)/2`,
i.e. the order generated over `ℤ[i₁,i₂,i₃]` by `(1+i₁₂₃)/2` and `ζ`. -/
noncomputable def O4 : Subring K := Subring.closure {e 0, e 1, e 2, h123K, ζK}

theorem Φ_h123K : Φ h123K = h123 := by
  rw [h123K, map_smul, map_add, map_one, map_mul, map_mul, Φ_apply, Φ_apply, Φ_apply, Φh_e0,
    Φh_e1, Φh_e2]
  decide +kernel

theorem Φ_ζK : Φ ζK = ζm := by
  rw [ζK, map_smul, map_add, map_add, map_add, map_one, Φ_apply, Φ_apply, Φ_apply, Φh_e0,
    Φh_e1, Φh_e2]
  decide +kernel

theorem Φ_e (j : Fin 3) : Φ (e j) ∈ O4L := by
  fin_cases j
  · change Φ (e 0) ∈ O4L; rw [show Φ (e 0) = i1 from Φh_e0, mem_O4L_iff]; decide +kernel
  · change Φ (e 1) ∈ O4L; rw [show Φ (e 1) = i2 from Φh_e1, mem_O4L_iff]; decide +kernel
  · change Φ (e 2) ∈ O4L; rw [show Φ (e 2) = i3 from Φh_e2, mem_O4L_iff]; decide +kernel

/-- `𝒪₄` corresponds to the explicit lattice `O4L` of the model. -/
theorem mem_O4_iff (x : K) : x ∈ O4 ↔ Φ x ∈ O4L := by
  constructor
  · intro hx
    have hle : O4 ≤ O4S.comap (Φ : K →+* A) := by
      rw [O4, Subring.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact Φ_e 0
      · exact Φ_e 1
      · exact Φ_e 2
      · change Φ h123K ∈ O4L; rw [Φ_h123K, mem_O4L_iff]; decide +kernel
      · change Φ ζK ∈ O4L; rw [Φ_ζK, mem_O4L_iff]; decide +kernel
    exact hle hx
  · intro hx
    let S : Subring A := O4.map (Φ : K →+* A)
    have hi1 : i1 ∈ S := ⟨e 0, Subring.subset_closure (by simp), Φh_e0⟩
    have hh : h123 ∈ S := ⟨h123K, Subring.subset_closure (by simp), Φ_h123K⟩
    have hz : ζm ∈ S := ⟨ζK, Subring.subset_closure (by simp), Φ_ζK⟩
    have h1 : (1 : A) ∈ S := S.one_mem
    have hm : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := fun x y => S.mul_mem
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := O4B_rows
    have hle : O4L ≤ S.toAddSubgroup := by
      refine lat_le_of_rows _ _ fun i => ?_
      change _ ∈ S
      fin_cases i
      · rw [show (⟨0, _⟩ : Fin 8) = 0 from rfl, r0]
        exact S.add_mem (S.sub_mem (S.add_mem hh (hm _ _ hh hz)) (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
      · rw [show (⟨1, _⟩ : Fin 8) = 1 from rfl, r1]
        exact S.sub_mem hi1 (hm _ _ hi1 hh)
      · rw [show (⟨2, _⟩ : Fin 8) = 2 from rfl, r2]
        exact S.add_mem (S.sub_mem (hm _ _ hh hz) (hm _ _ hi1 hh)) (hm _ _ (hm _ _ hi1 hh) hz)
      · rw [show (⟨3, _⟩ : Fin 8) = 3 from rfl, r3]
        exact S.add_mem (S.sub_mem hh (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
      · rw [show (⟨4, _⟩ : Fin 8) = 4 from rfl, r4]
        exact S.sub_mem (S.add_mem (S.sub_mem (hm _ _ hh hz) (hm _ _ hi1 hh)) (hm _ _ hi1 hz))
          (hm _ _ (hm _ _ hi1 hh) hz)
      · rw [show (⟨5, _⟩ : Fin 8) = 5 from rfl, r5]
        exact S.add_mem (S.sub_mem (S.add_mem (S.sub_mem (S.sub_mem h1 hh) hz)
          (S.add_mem (hm _ _ hh hz) (hm _ _ hh hz))) (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
      · rw [show (⟨6, _⟩ : Fin 8) = 6 from rfl, r6]
        exact S.sub_mem hi1 (S.add_mem (hm _ _ hi1 hh) (hm _ _ hi1 hh))
      · rw [show (⟨7, _⟩ : Fin 8) = 7 from rfl, r7]
        exact S.add_mem (S.neg_mem h1) (S.add_mem hh hh)
    obtain ⟨y, hy, hyx⟩ := hle hx
    have : y = x := Φ.injective hyx
    exact this ▸ hy


theorem e_mem (j : Fin 3) : e j ∈ O4 := Subring.subset_closure (by fin_cases j <;> simp)
theorem ζK_mem : ζK ∈ O4 := Subring.subset_closure (by simp)

/-- `𝒪₄` is an order of `(-1,-1,-1 / ℚ)` (`IsOrder`, L2290). -/
theorem O4_isOrder : CliffAuto.Orders.IsOrder O4 := by
  constructor
  · let f : A →+ K := (Φ.symm : A ≃+* K).toAddMonoidHom
    have hmap : O4.toAddSubgroup = (lat O4B : AddSubgroup A).map f := by
      ext x
      constructor
      · intro hx
        exact ⟨Φ x, (mem_O4_iff x).1 hx, Φ.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change Φ.symm y ∈ O4
        rw [mem_O4_iff, Φ.apply_symm_apply]; exact hy
    rw [AddSubgroup.fg_iff]
    refine ⟨Set.range fun i => f (Cl.mk (O4B i)), ?_, Set.finite_range _⟩
    rw [hmap, lat, AddMonoidHom.map_closure, ← Set.range_comp]
    rfl
  · rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨w, rfl⟩
    have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by
      funext j; fin_cases j <;> simp
    have hmem : ∀ j, e j ∈ Algebra.adjoin ℚ (O4 : Set K) :=
      fun j => Algebra.subset_adjoin (e_mem j)
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hmem 0) _)
      (Subalgebra.smul_mem _ (hmem 1) _)) (Subalgebra.smul_mem _ (hmem 2) _)

/-- `𝒪₄` is `*`-stable (`def:clifford-stable`). -/
theorem O4_starStable : CliffAuto.Orders.CoveringRadius.StarStable (sumSq 3) O4 := by
  intro x hx
  rw [mem_O4_iff] at hx ⊢
  change Φ (CliffordAlgebra.reverse x) ∈ O4L
  rw [Φ_reverse]
  have hle : O4L ≤ (O4L).comap revL.toAddMonoidHom := by
    refine lat_le_of_rows _ _ fun i => ?_
    change Cl.rev (Cl.mk (O4B i)) ∈ O4L
    rw [mem_O4L_iff]; revert i; decide +kernel
  exact hle hx


/-! ### `Vec(𝒪₄) = ½ Λ_C` for the code `C = ⟨1111⟩` -/

theorem one_lit : (1 : A) = Cl.mk ![1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

open CliffAuto.Orders.CoveringRadius in
theorem Φ_vecMap (l : ℚ × (Fin 3 → ℚ)) :
    Φ (vecMap (sumSq 3) l) = Cl.mk ![l.1, l.2 0, l.2 1, 0, l.2 2, 0, 0, 0] := by
  rw [vecMap_apply, map_add, AlgEquiv.commutes, algebraMap_A, Φ_apply, Φh_ι, one_lit]
  funext k
  fin_cases k <;> simp only [fvec, LinearMap.coe_mk, AddHom.coe_mk, Cl.add_apply,
    Cl.smul_apply] <;> simp [i1, i2, i3, Cl.mk]

/-- The binary code `C = ⟨1111⟩ ⊂ 𝔽₂⁴` of `𝒪₄` (L6808). -/
noncomputable def C4 : Submodule (ZMod 2) (Fin (3 + 1) → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

theorem two_zmod2 : (2 : ZMod 2) = 0 := rfl

open CliffAuto.Orders.CoveringRadius in
/-- `Vec(𝒪₄) = ½ Λ_C` (L6814): in the coordinates `t + ∑ wⱼ iⱼ ↦ (t, w)`. -/
theorem vec_O4 :
    {l : ℚ × (Fin 3 → ℚ) | vecMap (sumSq 3) l ∈ O4} = halfPt '' LambdaC C4 := by
  ext ⟨t, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  rw [mem_O4_iff, Φ_vecMap]
  constructor
  · intro hx
    rw [O4L, mem_lat_iff O4B O4D O4B_mul_O4D O4D_mul_O4B] at hx
    have hc : ∀ i, ∃ n : ℤ, vecMul (Cl.coords (Cl.mk ![t, w 0, w 1, 0, w 2, 0, 0, 0] : A))
        O4D i = n := fun i => ⟨_, ((Rat.den_eq_one_iff _).1 (hx i)).symm⟩
    obtain ⟨n3, e3⟩ := hc 3
    obtain ⟨n5, e5⟩ := hc 5
    obtain ⟨n6, e6⟩ := hc 6
    obtain ⟨n7, e7⟩ := hc 7
    simp [vecMul, dotProduct, Fin.sum_univ_eight, O4D, Cl.coords, Cl.mk] at e3 e5 e6 e7
    refine ⟨![-n3, -n3 + 2 * (n7 - n3 - n6), -n3 + 2 * (n7 - n5), -n3 + 2 * (n3 - n7)], ?_, ?_⟩
    · change (fun j => (((![-n3, -n3 + 2 * (n7 - n3 - n6), -n3 + 2 * (n7 - n5),
        -n3 + 2 * (n3 - n7)] : Fin 4 → ℤ) j : ℤ) : ZMod 2)) ∈ C4
      rw [C4, Submodule.mem_span_singleton]
      refine ⟨((-n3 : ℤ) : ZMod 2), ?_⟩
      funext j
      fin_cases j <;> simp [two_zmod2]
    · refine Prod.ext ?_ ?_
      · simp [halfPt]; linarith
      · funext j; fin_cases j <;> simp [halfPt] <;> linarith
  · rintro ⟨c, hc, hcl⟩
    change (fun j => ((c j : ℤ) : ZMod 2)) ∈ C4 at hc
    rw [C4, Submodule.mem_span_singleton] at hc
    obtain ⟨a, ha⟩ := hc
    have hj : ∀ j, ∃ d : ℤ, c j = c 0 + 2 * d := by
      intro j
      have h1 := congrFun ha j
      have h0 := congrFun ha 0
      simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h1 h0
      have : ((c 0 : ℤ) : ZMod 2) = ((c j : ℤ) : ZMod 2) := by rw [← h0, ← h1]
      obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 this
      exact ⟨d, by push_cast at hd; linarith⟩
    obtain ⟨d1, hd1⟩ := hj 1
    obtain ⟨d2, hd2⟩ := hj 2
    obtain ⟨d3, hd3⟩ := hj 3
    simp only [halfPt, Prod.mk.injEq] at hcl
    obtain ⟨rfl, rfl⟩ := hcl
    have hmem : c 0 • ζm + d1 • i1 + d2 • i2 + d3 • i3 ∈ O4L := by
      have hz : ζm ∈ O4L := by rw [mem_O4L_iff]; decide +kernel
      have h1 : i1 ∈ O4L := by rw [mem_O4L_iff]; decide +kernel
      have h2 : i2 ∈ O4L := by rw [mem_O4L_iff]; decide +kernel
      have h3 : i3 ∈ O4L := by rw [mem_O4L_iff]; decide +kernel
      exact O4L.add_mem (O4L.add_mem (O4L.add_mem (O4L.zsmul_mem hz _) (O4L.zsmul_mem h1 _))
        (O4L.zsmul_mem h2 _)) (O4L.zsmul_mem h3 _)
    convert hmem using 1
    funext k
    fin_cases k <;> simp only [Cl.add_apply, Cl.zsmul_apply] <;>
      simp [ζm, i1, i2, i3, Cl.mk, hd1, hd2, hd3] <;> ring


/-! ### `ρ(Λ_C) ≤ √2 < 2` -/

theorem zmod2_cast (k : ℤ) : ((k : ℤ) : ZMod 2) = ((k % 2 : ℤ) : ZMod 2) :=
  (ZMod.intCast_mod k 2).symm

/-- `ρ(Λ_C) ≤ √2` for `C = ⟨1111⟩`: every `y ∈ ℝ⁴` is within `√2` of an all-even or an all-odd
integer vector. -/
theorem rho_C4_le : rhoLambdaC C4 ≤ ENNReal.ofReal (Real.sqrt 2) := by
  refine iSup_le fun y => ?_
  let k : Fin (3 + 1) → ℤ := fun j => ⌊y j⌋
  let cE : Fin (3 + 1) → ℤ := fun j => if k j % 2 = 0 then k j else k j + 1
  let cO : Fin (3 + 1) → ℤ := fun j => if k j % 2 = 0 then k j + 1 else k j
  have hE : cE ∈ LambdaC C4 := by
    change (fun j => ((cE j : ℤ) : ZMod 2)) ∈ C4
    have : (fun j => ((cE j : ℤ) : ZMod 2)) = 0 := by
      funext j
      rw [zmod2_cast]
      have : cE j % 2 = 0 := by simp only [cE]; split_ifs <;> omega
      rw [this]; rfl
    rw [this]; exact C4.zero_mem
  have hO : cO ∈ LambdaC C4 := by
    change (fun j => ((cO j : ℤ) : ZMod 2)) ∈ C4
    have : (fun j => ((cO j : ℤ) : ZMod 2)) = fun _ => 1 := by
      funext j
      rw [zmod2_cast]
      have : cO j % 2 = 1 := by simp only [cO]; split_ifs <;> omega
      rw [this]; rfl
    rw [this]; exact Submodule.subset_span rfl
  have hj : ∀ j, (y j - cE j) ^ 2 + (y j - cO j) ^ 2 ≤ 1 := by
    intro j
    have h1 : (k j : ℝ) ≤ y j := Int.floor_le _
    have h2 : y j < k j + 1 := Int.lt_floor_add_one _
    have key : ∀ a b : ℝ, (a = k j ∧ b = k j + 1) ∨ (a = k j + 1 ∧ b = k j) →
        (y j - a) ^ 2 + (y j - b) ^ 2 ≤ 1 := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> nlinarith
    apply key
    simp only [cE, cO]
    split_ifs <;> push_cast <;> simp
  have hsum : ∑ j, (y j - cE j) ^ 2 + ∑ j, (y j - cO j) ^ 2 ≤ 4 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j, ((y j - cE j) ^ 2 + (y j - cO j) ^ 2) ≤ ∑ _j : Fin (3 + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 4 := by simp
  rcases le_or_gt (∑ j, (y j - cE j) ^ 2) 2 with h | h
  · refine le_trans (iInf₂_le cE hE) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h))
  · have h' : ∑ j, (y j - cO j) ^ 2 ≤ 2 := by linarith
    refine le_trans (iInf₂_le cO hO) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h'))

theorem rho_C4_lt : rhoLambdaC C4 < 2 := by
  refine lt_of_le_of_lt rho_C4_le ?_
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  rw [Real.sqrt_lt' (by norm_num)]; norm_num


/-! ### Left multiplication and its determinant -/

/-- The matrix of `z ↦ x z` on the blade basis (row `i` is the coordinate vector of
`x eᵢ`), so that `coords (x z) = coords z ⬝ Mx x`. -/
def Mx (x : A) : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  fun i j => Cl.coords (x * Cl.blade i.val) j

theorem coords_mul (x z : A) : Cl.coords (x * z) = vecMul (Cl.coords z) (Mx x) := by
  conv_lhs => rw [Cl.eq_sum_blade z]
  rw [Cl.mul_sum_smul]
  funext j
  change (∑ a, Cl.coords z a • (x * Cl.blade a.val) : A) j = _
  rw [Cl.sum_apply]
  rfl

theorem Mx_mul (x y : A) : Mx (x * y) = Mx y * Mx x := by
  ext i j
  change Cl.coords (x * y * Cl.blade i.val) j = _
  rw [A_mul_assoc, coords_mul]
  rfl

theorem Mx_smul_one (r : ℚ) : Mx (r • 1) = r • (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) := by
  ext i j
  change Cl.coords (r • (1 : A) * Cl.blade i.val) j = _
  rw [smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.one_apply]
  change r * (if j.val = i.val then 1 else 0) = _
  simp [Fin.ext_iff, eq_comm]

theorem Mx_sum (c : A) : Mx c = ∑ k, Cl.coords c k • Mx (Cl.blade k.val) := by
  ext i j
  rw [Matrix.sum_apply]
  change Cl.coords (c * Cl.blade i.val) j =
    ∑ k, Cl.coords c k * Cl.coords (Cl.blade k.val * Cl.blade i.val) j
  conv_lhs => rw [Cl.eq_sum_blade c]
  rw [Cl.sum_smul_mul]
  change (∑ a, Cl.coords c a • (Cl.blade a.val * Cl.blade i.val) : A) j = _
  rw [Cl.sum_apply]
  rfl

/-- Change of basis to `e₊ = (1+i₁₂₃)/2`, `e₋ = (1-i₁₂₃)/2`-adapted bases: rows
`b e₊, b e₋` for `b = 1, i₁, i₂, i₁₂`. -/
def Pm : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 0, 0, 0, 0, 0, 0, 1/2;
    0, 1/2, 0, 0, 0, 0, -1/2, 0;
    0, 0, 1/2, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, -1/2, 0, 0, 0;
    1/2, 0, 0, 0, 0, 0, 0, -1/2;
    0, 1/2, 0, 0, 0, 0, 1/2, 0;
    0, 0, 1/2, 0, 0, -1/2, 0, 0;
    0, 0, 0, 1/2, 1/2, 0, 0, 0]

def Pinv : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, -1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 0, -1, 0;
    0, -1, 0, 0, 0, 1, 0, 0;
    1, 0, 0, 0, -1, 0, 0, 0]

theorem Pm_mul_Pinv : Pm * Pinv = 1 := by apply eq_of_matBeq; decide +kernel

/-- The `e₊`-blocks of the blades. -/
def Ab : Fin (2 ^ 3) → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1],
  !![0, 1, 0, 0;
      -1, 0, 0, 0;
      0, 0, 0, 1;
      0, 0, -1, 0],
  !![0, 0, 1, 0;
      0, 0, 0, -1;
      -1, 0, 0, 0;
      0, 1, 0, 0],
  !![0, 0, 0, 1;
      0, 0, 1, 0;
      0, -1, 0, 0;
      -1, 0, 0, 0],
  !![0, 0, 0, -1;
      0, 0, -1, 0;
      0, 1, 0, 0;
      1, 0, 0, 0],
  !![0, 0, 1, 0;
      0, 0, 0, -1;
      -1, 0, 0, 0;
      0, 1, 0, 0],
  !![0, -1, 0, 0;
      1, 0, 0, 0;
      0, 0, 0, -1;
      0, 0, 1, 0],
  !![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]]

/-- The `e₋`-blocks of the blades. -/
def Db : Fin (2 ^ 3) → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1],
  !![0, 1, 0, 0;
      -1, 0, 0, 0;
      0, 0, 0, 1;
      0, 0, -1, 0],
  !![0, 0, 1, 0;
      0, 0, 0, -1;
      -1, 0, 0, 0;
      0, 1, 0, 0],
  !![0, 0, 0, 1;
      0, 0, 1, 0;
      0, -1, 0, 0;
      -1, 0, 0, 0],
  !![0, 0, 0, 1;
      0, 0, 1, 0;
      0, -1, 0, 0;
      -1, 0, 0, 0],
  !![0, 0, -1, 0;
      0, 0, 0, 1;
      1, 0, 0, 0;
      0, -1, 0, 0],
  !![0, 1, 0, 0;
      -1, 0, 0, 0;
      0, 0, 0, 1;
      0, 0, -1, 0],
  !![-1, 0, 0, 0;
      0, -1, 0, 0;
      0, 0, -1, 0;
      0, 0, 0, -1]]

/-- `Fin 4 ⊕ Fin 4 ≃ Fin 8`. -/
def eS : Fin 4 ⊕ Fin 4 ≃ Fin (2 ^ 3) := finSumFinEquiv.trans (finCongr (by norm_num))

theorem PMP_check : ∀ k : Fin (2 ^ 3),
    matBeq ((Pm * Mx (Cl.blade k.val) * Pinv).submatrix (fun i => eS (Sum.inl i))
      (fun j => eS (Sum.inl j))) (Ab k) = true ∧
    matBeq ((Pm * Mx (Cl.blade k.val) * Pinv).submatrix (fun i => eS (Sum.inl i))
      (fun j => eS (Sum.inr j))) 0 = true ∧
    matBeq ((Pm * Mx (Cl.blade k.val) * Pinv).submatrix (fun i => eS (Sum.inr i))
      (fun j => eS (Sum.inl j))) 0 = true ∧
    matBeq ((Pm * Mx (Cl.blade k.val) * Pinv).submatrix (fun i => eS (Sum.inr i))
      (fun j => eS (Sum.inr j))) (Db k) = true := by
  decide +kernel

theorem PMP_blade (k : Fin (2 ^ 3)) :
    (Pm * Mx (Cl.blade k.val) * Pinv).submatrix eS eS = fromBlocks (Ab k) 0 0 (Db k) := by
  obtain ⟨h1, h2, h3, h4⟩ := PMP_check k
  have e1 := eq_of_matBeq h1
  have e2 := eq_of_matBeq h2
  have e3 := eq_of_matBeq h3
  have e4 := eq_of_matBeq h4
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact congrFun (congrFun e1 i) j
  · exact congrFun (congrFun e2 i) j
  · exact congrFun (congrFun e3 i) j
  · exact congrFun (congrFun e4 i) j

theorem det_Mx (c : A) :
    (Mx c).det = (∑ k, Cl.coords c k • Ab k).det * (∑ k, Cl.coords c k • Db k).det := by
  have h1 : (Mx c).det = (Pm * Mx c * Pinv).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Pm.det), mul_assoc, ← Matrix.det_mul,
      Pm_mul_Pinv, Matrix.det_one, mul_one]
  have h2 : (Pm * Mx c * Pinv).submatrix eS eS =
      fromBlocks (∑ k, Cl.coords c k • Ab k) 0 0 (∑ k, Cl.coords c k • Db k) := by
    rw [Mx_sum c, Matrix.mul_sum, Matrix.sum_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply]
    have := fun k => congrFun (congrFun (PMP_blade k) i) j
    simp only [Matrix.submatrix_apply] at this
    simp only [this]
    rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks, Matrix.sum_apply]
  rw [h1, ← Matrix.det_submatrix_equiv_self eS, h2, Matrix.det_fromBlocks_zero₂₁]


/-- The reduced norm of the `e₊`-component. -/
def sA (x : Fin (2 ^ 3) → ℚ) : ℚ :=
  (x 0 + x 7) ^ 2 + (x 1 - x 6) ^ 2 + (x 2 + x 5) ^ 2 + (x 3 - x 4) ^ 2

/-- The reduced norm of the `e₋`-component. -/
def sD (x : Fin (2 ^ 3) → ℚ) : ℚ :=
  (x 0 - x 7) ^ 2 + (x 1 + x 6) ^ 2 + (x 2 - x 5) ^ 2 + (x 3 + x 4) ^ 2

theorem sum_Ab (x : Fin (2 ^ 3) → ℚ) : (∑ k, x k • Ab k) = !![x 0 + x 7, x 1 - x 6, x 2 + x 5, x 3 - x 4;
    -x 1 + x 6, x 0 + x 7, x 3 - x 4, -x 2 - x 5;
    -x 2 - x 5, -x 3 + x 4, x 0 + x 7, x 1 - x 6;
    -x 3 + x 4, x 2 + x 5, -x 1 + x 6, x 0 + x 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ab, Matrix.sum_apply, Fin.sum_univ_eight] <;> ring

theorem sum_Db (x : Fin (2 ^ 3) → ℚ) : (∑ k, x k • Db k) = !![x 0 - x 7, x 1 + x 6, x 2 - x 5, x 3 + x 4;
    -x 1 - x 6, x 0 - x 7, x 3 + x 4, -x 2 + x 5;
    -x 2 + x 5, -x 3 - x 4, x 0 - x 7, x 1 + x 6;
    -x 3 - x 4, x 2 - x 5, -x 1 - x 6, x 0 - x 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Db, Matrix.sum_apply, Fin.sum_univ_eight] <;> ring

theorem det_Ab (x : Fin (2 ^ 3) → ℚ) : (∑ k, x k • Ab k).det = sA x ^ 2 := by
  rw [sum_Ab, det_succ_row_zero]
  simp only [Fin.sum_univ_four, det_fin_three]
  simp [Fin.succAbove, Fin.lt_def, sA]
  ring

theorem det_Db (x : Fin (2 ^ 3) → ℚ) : (∑ k, x k • Db k).det = sD x ^ 2 := by
  rw [sum_Db, det_succ_row_zero]
  simp only [Fin.sum_univ_four, det_fin_three]
  simp [Fin.succAbove, Fin.lt_def, sD]
  ring

theorem det_Mx_eq (c : A) : (Mx c).det = (sA (Cl.coords c) * sD (Cl.coords c)) ^ 2 := by
  rw [det_Mx, det_Ab, det_Db]; ring

theorem grade_tbl : ∀ k : Fin (2 ^ 3), grade 3 k.val = ![0, 1, 1, 2, 1, 2, 2, 3] k := by
  decide

theorem conj_apply (c : A) (k : Fin (2 ^ 3)) :
    Cl.coords (Cl.conj c) k = ![1, -1, -1, -1, -1, -1, -1, 1] k * Cl.coords c k := by
  simp only [Cl.coords, Cl.conj, Cl.rev, Cl.par, grade_tbl]
  fin_cases k <;> simp

theorem det_Mx_conj (c : A) : (Mx (Cl.conj c)).det = (Mx c).det := by
  rw [det_Mx_eq, det_Mx_eq]
  simp only [sA, sD, conj_apply]
  simp
  ring

/-- For `c` in the Clifford monoid of the model, with `c c̄ = n`, the index-determinant
`det(z ↦ c z) = n⁴ = nrd(c)^{2^{3-1}}` (the case `n = 3` of `N(a) = nrd(a)^{2^{n-1}}`). -/
theorem det_Mx_of_norm {c : A} {n : ℚ} (h : c * Cl.conj c = n • 1) : (Mx c).det = n ^ 4 := by
  have h1 : (Mx (Cl.conj c)).det * (Mx c).det = n ^ 8 := by
    rw [← Matrix.det_mul, ← Mx_mul, h, Mx_smul_one, Matrix.det_smul, Matrix.det_one]
    simp
  rw [det_Mx_conj, det_Mx_eq] at h1
  rw [det_Mx_eq]
  have h0 : 0 ≤ (sA (Cl.coords c) * sD (Cl.coords c)) ^ 2 := sq_nonneg _
  have hn : 0 ≤ n ^ 4 := by positivity
  have : ((sA (Cl.coords c) * sD (Cl.coords c)) ^ 2) ^ 2 = (n ^ 4) ^ 2 := by
    rw [show (n ^ 4) ^ 2 = n ^ 8 by ring, ← h1]; ring
  exact (pow_left_inj₀ h0 hn two_ne_zero).1 this

theorem no_rat_fourth_root (n : ℚ) : n ^ 4 ≠ 2304 := by
  intro h
  have h2 : (n ^ 2) ^ 2 = 48 ^ 2 := by rw [show (48 : ℚ) ^ 2 = 2304 by norm_num, ← h]; ring
  have h3 : n ^ 2 = 48 := (pow_left_inj₀ (sq_nonneg n) (by norm_num) two_ne_zero).1 h2
  have : IsSquare (48 : ℚ) := ⟨n, by rw [← h3]; ring⟩
  revert this
  norm_num


/-! ### Indices of principal right ideals `c 𝒪₄` -/

theorem lat_mulLeft (c : A) :
    (lat (O4B * Mx c) : AddSubgroup A) = O4L.map (AddMonoidHom.mulLeft c) := by
  rw [O4L, lat, lat, AddMonoidHom.map_closure, ← Set.range_comp]
  congr 2
  funext i
  change Cl.mk ((O4B * Mx c) i) = c * Cl.mk (O4B i)
  funext j
  change _ = Cl.coords (c * Cl.mk (O4B i)) j
  rw [coords_mul]
  rfl

/-- `[𝒪₄ : c 𝒪₄] = |det(z ↦ c z)|` for `c ∈ 𝒪₄` with `det ≠ 0`. -/
theorem index_mulLeft {c : A} (hc : c ∈ O4L) (hdet : (Mx c).det ≠ 0) :
    (((O4L.map (AddMonoidHom.mulLeft c)).relIndex O4L : ℕ) : ℚ) = |(Mx c).det| := by
  rw [← lat_mulLeft]
  have hu : IsUnit (Mx c).det := isUnit_iff_ne_zero.2 hdet
  have h1 : (O4B * Mx c) * ((Mx c)⁻¹ * O4D) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Mx c), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
      O4B_mul_O4D]
  have h2 : ((Mx c)⁻¹ * O4D) * (O4B * Mx c) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc O4D, O4D_mul_O4B, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hu]
  have hle : (lat (O4B * Mx c) : AddSubgroup A) ≤ lat O4B := by
    rw [lat_mulLeft]
    rintro _ ⟨y, hy, rfl⟩
    exact O4L_isOrder.mul_mem _ _ hc hy
  rw [O4L, relIndex_lat _ _ _ _ h1 h2 O4B_mul_O4D O4D_mul_O4B hle, Matrix.det_mul,
    Matrix.det_mul, mul_comm O4B.det, mul_assoc, ← Matrix.det_mul, O4B_mul_O4D, Matrix.det_one,
    mul_one]

/-! ### The right ideal `a 𝒪₄ + b 𝒪₄` -/

/-- `a = (-3 + i₁ + i₂ - i₃) i₁` in the model. -/
def am : A := Cl.mk ![-1, -3, 0, -1, 0, 1, 0, 0]

/-- `b = (-2 - i₁ - i₃)(1 + i₁)` in the model. -/
def bm : A := Cl.mk ![-1, -3, 0, 0, -1, 1, 0, 0]

/-- Hermite basis of the right ideal `a 𝒪₄ + b 𝒪₄` (computed by the agent with exact integer
arithmetic in Python and re-checked below). -/
def HB : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![6, 0, 0, 0, 0, 0, 0, 0;
    0, 6, 0, 0, 0, 0, 0, 0;
    4, 4, 2, 0, 0, 0, 0, 0;
    1, 3, 1, 1, 0, 0, 0, 0;
    1, 3, 1, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 0, 1, 0, 0;
    0, 5, 0, 0, 0, 0, 1, 0;
    3/2, 5/2, 3/2, 1/2, 1/2, 1/2, 1/2, 1/2]

def HD : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/6, 0, 0, 0, 0, 0, 0, 0;
    0, 1/6, 0, 0, 0, 0, 0, 0;
    -1/3, -1/3, 1/2, 0, 0, 0, 0, 0;
    1/6, -1/6, -1/2, 1, 0, 0, 0, 0;
    1/6, -1/6, -1/2, 0, 1, 0, 0, 0;
    1/3, 1/3, -1/2, 0, 0, 1, 0, 0;
    0, -5/6, 0, 0, 0, 0, 1, 0;
    -1/6, 1, 0, -1, -1, -1, -1, 2]

theorem HB_mul_HD : HB * HD = 1 := by apply eq_of_matBeq; decide +kernel
theorem HD_mul_HB : HD * HB = 1 := by apply eq_of_matBeq; decide +kernel

/-- The rows of `HB` as integer combinations of `a o_i` and `b o_i` (`o_i` the rows of `O4B`). -/
def HC : Matrix (Fin (2 ^ 3)) (Fin 16) ℤ :=
  !![0, 1, 9, 0, -19, -1, 0, 1, 0, 0, -5, 8, 12, 0, 0, -1;
    0, 0, 6, 0, 0, 0, 0, 0, 0, 0, -5, -1, 0, 0, 0, 2;
    0, 0, 12, 0, -18, -1, 0, 1, 0, 0, -8, 8, 11, 0, 0, 0;
    0, 0, 5, 0, -5, 0, 0, 0, 0, 0, -4, 2, 3, 0, 0, 1;
    0, 0, 1, 0, 3, 0, 0, 5, 0, 0, -4, -2, -1, 0, 0, -4;
    0, 0, -6, 0, 11, 0, 0, 6, 0, 0, 0, -5, -6, 0, 0, -6;
    0, 0, -3, 0, 16, 0, 0, 8, 0, 0, -4, -9, -8, 0, 0, -6;
    0, 0, -4, 0, 11, 0, 0, 10, 0, 0, -4, -6, -5, 0, 0, -9]

/-- The sixteen generators `a o_i`, `b o_i` of `a 𝒪₄ + b 𝒪₄`. -/
def Wab : Fin 16 → A := fun p =>
  if h : p.val < 8 then am * Cl.mk (O4B ⟨p.val, h⟩) else bm * Cl.mk (O4B ⟨p.val - 8, by omega⟩)

theorem HB_comb : ∀ i, (Cl.mk (HB i) : A) = ∑ j, HC i j • Wab j :=
  comb_of_check HB Wab HC (by decide +kernel)

theorem am_O4L_le : O4L ≤ (lat HB : AddSubgroup A).comap (AddMonoidHom.mulLeft am) := by
  refine lat_le_of_rows _ _ fun i => ?_
  change am * Cl.mk (O4B i) ∈ (lat HB : AddSubgroup A)
  rw [← latCheck_iff HB HD HB_mul_HD HD_mul_HB]
  revert i; decide +kernel

theorem bm_O4L_le : O4L ≤ (lat HB : AddSubgroup A).comap (AddMonoidHom.mulLeft bm) := by
  refine lat_le_of_rows _ _ fun i => ?_
  change bm * Cl.mk (O4B i) ∈ (lat HB : AddSubgroup A)
  rw [← latCheck_iff HB HD HB_mul_HD HD_mul_HB]
  revert i; decide +kernel

theorem det_O4D : O4D.det = 64 := by
  have hT : O4D.BlockTriangular id := by apply upperTri_of_check; decide +kernel
  rw [Matrix.det_of_isUpperTriangular hT]
  change ∏ i : Fin 8, O4D i i = 64
  rw [Fin.prod_univ_eight]; simp [O4D]; norm_num

theorem det_HB : HB.det = 36 := by
  rw [← Matrix.det_transpose]
  have hT : HBᵀ.BlockTriangular id := by apply upperTri_of_check; decide +kernel
  rw [Matrix.det_of_isUpperTriangular hT]
  change ∏ i : Fin 8, HB i i = 36
  rw [Fin.prod_univ_eight]; simp [HB]; norm_num

/-- `[𝒪₄ : a 𝒪₄ + b 𝒪₄] = 9 · 4⁴ = 2304` (L6838-6840). -/
theorem index_HB : (((lat HB : AddSubgroup A).relIndex O4L : ℕ) : ℚ) = 2304 := by
  have hle : (lat HB : AddSubgroup A) ≤ lat O4B := by
    apply lat_le_lat_of_check _ O4B O4D O4B_mul_O4D O4D_mul_O4B; decide +kernel
  rw [O4L, relIndex_lat _ _ _ _ HB_mul_HD HD_mul_HB O4B_mul_O4D O4D_mul_O4B hle, Matrix.det_mul,
    det_HB, det_O4D]
  norm_num

theorem six_mem_HB : (6 : ℚ) • (1 : A) ∈ (lat HB : AddSubgroup A) := by
  rw [← latCheck_iff HB HD HB_mul_HD HD_mul_HB]; decide +kernel

/-! ### Clifford-principal orders -/

section Principal

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

/-- The right ideal `∑_{s ∈ S} s O` of `O` generated by `S ⊂ O`. -/
def rightIdealSpan (O : Subring (Clf q)) (S : Set (Clf q)) : AddSubgroup (Clf q) :=
  AddSubgroup.closure {x | ∃ s ∈ S, ∃ r ∈ O, x = s * r}

/-- **Clifford-principal** (definition at L3349-3353 of the auto tex): every right ideal of `O`
generated by elements of `O^mon` is generated by a single element of `O^mon`. Here
`O^mon = O ∩ Clf^mon` (`defn:CliffordGroup`, `cliffordMonoid`). -/
def IsCliffordPrincipal (O : Subring (Clf q)) : Prop :=
  ∀ S ⊆ (O : Set (Clf q)) ∩ cliffordMonoid q, ∃ g ∈ (O : Set (Clf q)) ∩ cliffordMonoid q,
    rightIdealSpan q O S = rightIdealSpan q O {g}

end Principal

theorem map_rightIdealSpan (S : Set K) :
    (rightIdealSpan (sumSq 3) O4 S).map (Φ : K ≃+* A).toAddMonoidHom =
      AddSubgroup.closure {z | ∃ s ∈ S, ∃ y ∈ O4L, z = Φ s * y} := by
  rw [rightIdealSpan, AddMonoidHom.map_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨s, hs, r, hr, rfl⟩, rfl⟩
    exact ⟨s, hs, Φ r, (mem_O4_iff r).1 hr, map_mul Φ s r⟩
  · rintro ⟨s, hs, y, hy, rfl⟩
    refine ⟨s * Φ.symm y, ⟨s, hs, Φ.symm y, (mem_O4_iff _).2 (by simpa using hy), rfl⟩, ?_⟩
    change Φ (s * Φ.symm y) = _
    rw [map_mul, Φ.apply_symm_apply]

theorem span_single (g : K) :
    AddSubgroup.closure {z | ∃ s ∈ ({g} : Set K), ∃ y ∈ O4L, z = Φ s * y} =
      O4L.map (AddMonoidHom.mulLeft (Φ g)) := by
  have : {z | ∃ s ∈ ({g} : Set K), ∃ y ∈ O4L, z = Φ s * y} =
      (O4L.map (AddMonoidHom.mulLeft (Φ g)) : Set A) := by
    ext z
    simp only [Set.mem_singleton_iff, exists_eq_left, AddSubgroup.coe_map, Set.mem_image,
      AddMonoidHom.coe_mulLeft, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [this, AddSubgroup.closure_eq]

/-- `a = (-3 + i₁ + i₂ - i₃) i₁` (L6836). -/
noncomputable def aK : K :=
  CliffAuto.Orders.CoveringRadius.vecMap (sumSq 3) (-3, ![1, 1, -1]) *
    CliffAuto.Orders.CoveringRadius.vecMap (sumSq 3) (0, ![1, 0, 0])

/-- `b = (-2 - i₁ - i₃)(1 + i₁)` (L6836). -/
noncomputable def bK : K :=
  CliffAuto.Orders.CoveringRadius.vecMap (sumSq 3) (-2, ![-1, 0, -1]) *
    CliffAuto.Orders.CoveringRadius.vecMap (sumSq 3) (1, ![1, 0, 0])

theorem Φ_aK : Φ aK = am := by rw [aK, map_mul, Φ_vecMap, Φ_vecMap]; decide +kernel
theorem Φ_bK : Φ bK = bm := by rw [bK, map_mul, Φ_vecMap, Φ_vecMap]; decide +kernel

theorem aK_mem : aK ∈ (O4 : Set K) ∩ cliffordMonoid (sumSq 3) := by
  refine ⟨(mem_O4_iff _).2 (by rw [Φ_aK, mem_O4L_iff]; decide +kernel), ?_⟩
  exact Submonoid.mul_mem _
    (Generation.para_mem_cliffordMonoid _ (CliffAuto.Orders.CoveringRadius.vecMap_mem_Vec _ _))
    (Generation.para_mem_cliffordMonoid _ (CliffAuto.Orders.CoveringRadius.vecMap_mem_Vec _ _))

theorem bK_mem : bK ∈ (O4 : Set K) ∩ cliffordMonoid (sumSq 3) := by
  refine ⟨(mem_O4_iff _).2 (by rw [Φ_bK, mem_O4L_iff]; decide +kernel), ?_⟩
  exact Submonoid.mul_mem _
    (Generation.para_mem_cliffordMonoid _ (CliffAuto.Orders.CoveringRadius.vecMap_mem_Vec _ _))
    (Generation.para_mem_cliffordMonoid _ (CliffAuto.Orders.CoveringRadius.vecMap_mem_Vec _ _))

theorem span_ab :
    AddSubgroup.closure {z | ∃ s ∈ ({aK, bK} : Set K), ∃ y ∈ O4L, z = Φ s * y} =
      (lat HB : AddSubgroup A) := by
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]
    rintro z ⟨s, hs, y, hy, rfl⟩
    rcases hs with rfl | rfl
    · rw [Φ_aK]; exact am_O4L_le hy
    · rw [Φ_bK]; exact bm_O4L_le hy
  · refine lat_le_of_comb HB Wab HC HB_comb _ fun p => AddSubgroup.subset_closure ?_
    unfold Wab
    split_ifs with h
    · exact ⟨aK, Or.inl rfl, _, row_mem_lat O4B _, by rw [Φ_aK]⟩
    · exact ⟨bK, Or.inr rfl, _, row_mem_lat O4B _, by rw [Φ_bK]⟩


/-! ### The main theorem -/

open CliffAuto.Orders.CoveringRadius in
/-- **`L6827-theorem`** (`cliff-revised-revision-01-auto.tex`, L6827-6830, `sec:maximal-c4`):

"The order `𝒪₄` is Clifford-Euclidean but not Clifford-principal."

Formalized statement. `K = (-1,-1,-1 / ℚ) = Clf(ℚ³, x₁² + x₂² + x₃²)` (Mathlib's
`CliffordAlgebra (-(x₁²+x₂²+x₃²))`, paper sign convention `v² = -q(v)`), and
`𝒪₄ = O4 = ℤ⟨i₁, i₂, i₃, (1+i₁₂₃)/2, (1+i₁+i₂+i₃)/2⟩` (L6807). Then

1. (Clifford-Euclidean, `def:clifford-euclidean`, L3137-3150) there is a norm
   `N : 𝒪₄^mon → ℕ`, namely `x x̄ = N(x)`, equal to `|x|²` on `Vec(𝒪₄)`, for which `𝒪₄` is right
   Clifford-Euclidean (`IsRightCliffordEuclideanWith`, which includes `*`-stability); and
2. (not Clifford-principal, definition at L3349-3353) `¬ IsCliffordPrincipal 𝒪₄`: the right
   ideal `a 𝒪₄ + b 𝒪₄`, `a = (-3+i₁+i₂-i₃) i₁`, `b = (-2-i₁-i₃)(1+i₁)` (both in `𝒪₄^mon`),
   is not `g 𝒪₄` for any `g ∈ 𝒪₄^mon`.

Proof, as in the paper (L6831-6842): part 1 is `thm:clifford-euclidean-orders`
(`EuclideanOrders.clifford_euclidean_orders`) with the code `C = ⟨1111⟩`, `Vec(𝒪₄) = ½ Λ_C`
(`vec_O4`, L6814) and `ρ(Λ_C) ≤ √2 < 2` (`rho_C4_lt`). Part 2: `[𝒪₄ : a𝒪₄ + b𝒪₄] = 9·4⁴`
(`index_HB`), whereas `[𝒪₄ : g𝒪₄] = |det(z ↦ g z)| = nrd(g)⁴` for `g ∈ 𝒪₄^mon` (`index_mulLeft`,
`det_Mx_of_norm`), and `2304` is not the fourth power of a rational number.

Divergences / conventions:
* `𝒪₄` is defined by the generators of L6807 (not as "the unique maximal order containing
  `ℤ[i₁,i₂,i₃]`"; maximality and uniqueness are separate claims, not used here).
* "Clifford-Euclidean" is the paper's right version (`def:clifford-euclidean`); the left
  version follows by `*`-symmetry as remarked after Remark `rem:left-vs-right-division`, and is
  not separately formalized. The witness norm is the one of `thm:small-covering-radius-
  euclidean`.
* "Right ideal generated by `S`" is the additive subgroup `∑_{s ∈ S} s 𝒪₄` (`rightIdealSpan`).
* The computations (index of `a𝒪₄ + b𝒪₄`, determinants) are done in the explicit
  structure-constant model `CliffCases.Cl 3 (fun _ => -1)` of `CasesLarge/Model.lean`, transported
  along a proved `ℚ`-algebra isomorphism `Φ : K ≃ₐ[ℚ] A` that intertwines the involutions. -/
theorem O4_clifford_euclidean_not_principal :
    (∃ N : K → ℕ,
      (∀ x ∈ O4, x ∈ cliffordMonoid (sumSq 3) →
        x * bar (sumSq 3) x = algebraMap ℚ K (N x)) ∧
      (∀ l : ℚ × (Fin 3 → ℚ), vecMap (sumSq 3) l ∈ O4 →
        (N (vecMap (sumSq 3) l) : ℚ) = vecForm (sumSq 3) l) ∧
      IsRightCliffordEuclideanWith (sumSq 3) O4 N) ∧
    ¬ IsCliffordPrincipal (sumSq 3) O4 := by
  refine ⟨clifford_euclidean_orders O4_isOrder O4_starStable C4 vec_O4 rho_C4_lt, ?_⟩
  intro hP
  have hS : ({aK, bK} : Set K) ⊆ (O4 : Set K) ∩ cliffordMonoid (sumSq 3) := by
    intro x hx
    rcases hx with rfl | hx
    · exact aK_mem
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact bK_mem
  obtain ⟨g, ⟨hgO, hgM⟩, hEq⟩ := hP {aK, bK} hS
  have hmap := congrArg (AddSubgroup.map (Φ : K ≃+* A).toAddMonoidHom) hEq
  rw [map_rightIdealSpan, map_rightIdealSpan, span_ab, span_single] at hmap
  have hc : Φ g ∈ O4L := (mem_O4_iff g).1 hgO
  obtain ⟨n, hn⟩ := hgM.1
  have hn' : Φ g * Cl.conj (Φ g) = n • 1 := by
    have := congrArg Φ hn
    rw [nrd, map_mul, Φ_bar, AlgEquiv.commutes, algebraMap_A] at this
    exact this
  have hdet := det_Mx_of_norm hn'
  have hne : (Mx (Φ g)).det ≠ 0 := by
    have h6 := six_mem_HB
    rw [hmap] at h6
    obtain ⟨y, -, hy6⟩ := h6
    have h := congrArg (fun z => (Mx z).det) hy6
    simp only [AddMonoidHom.coe_mulLeft] at h
    rw [Mx_mul, Mx_smul_one, Matrix.det_mul, Matrix.det_smul, Matrix.det_one] at h
    intro h0
    rw [h0, mul_zero] at h
    norm_num at h
  have hidx := index_mulLeft hc hne
  rw [← hmap, index_HB, hdet, abs_of_nonneg (by positivity)] at hidx
  exact no_rat_fourth_root n hidx.symm

end CliffAuto.CasesO4.O4Euclidean

