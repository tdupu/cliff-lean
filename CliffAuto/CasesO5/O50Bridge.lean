import CliffAuto.CasesO5.NotInvariant
import CliffAuto.CasesO5.O50Hemisphere
import CliffAuto.Orders.EuclideanOrders
import CliffAuto.Clifford.CharPolyVec

/-!
# Bridge between the two Lean models of `𝒪_{5,0}`

Consistency bridge (not a new manuscript claim). The target
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex` (§`sec:c5-reasonable`,
L7580–7582) takes `𝒪_{5,0}` to be "the maximal order containing `∑_{j=1}^4 i_j/2`" in
`(-1,-1,-1,-1 / ℤ)`. The repository has two unlinked Lean models of it:

* `CliffAuto.CasesO5.NotInvariant.O50 = lat O50B`, an additive subgroup of the rational blade
  model `A = CliffCases.Cl 4 (fun _ => -1)` (maximality proved there: `maximal_O50`);
* `CliffAuto.CasesO5.O50Hemisphere.O50 = ψ⁻¹(M₂(Hur))`, a subring of the real Clifford algebra
  `C 4 = Clf(ℝ⁴, x₁² + ⋯ + x₄²)` (Mathlib's `CliffordAlgebra (-(x₁² + ⋯ + x₄²))`), for the
  algebra map `psi : C 4 →ₐ[ℝ] M₂(ℍ)`.

This file links them along the natural map `i_j ↦ i_j`.

## Main declarations

* `Θ : A →ₐ[ℚ] C 4`, the `ℚ`-algebra map with `Θ (gen j) = clfι (Q 4) (Pi.single j 1)`
  (`Θ_gen`), i.e. `i_{j+1} ↦ i_{j+1}`. It is built as `A ≃ₐ[ℚ] Clf(ℚ⁴, ∑ xⱼ²)` (`Φ`, via the
  universal property, surjectivity on blades and dimension `16`) followed by the lift of
  `ℚ⁴ ⊂ ℝ⁴` (`Ψ0`). `Θ_injective`; `ΘrEquiv : (Fin 16 → ℝ) ≃ₗ[ℝ] C 4`, `a ↦ ∑ a_k Θ(e_k)`,
  i.e. `Θ ⊗ ℝ` is bijective (the images of the 16 blades are an `ℝ`-basis of `C 4`).
* `mem_iff : x ∈ NotInvariant.O50 ↔ Θ x ∈ O50Hemisphere.O50` for every `x : A`.
* `exists_preimage`, `image_eq : Θ '' NotInvariant.O50 = O50Hemisphere.O50`.
* `O50_equiv : toSubring NotInvariant.O50 _ ≃+* O50Hemisphere.O50`, the ring isomorphism
  induced by `Θ` (`O50_equiv_apply`).
* `isVec_iff : Cl.IsVec x ↔ Θ x ∈ Vec (Q 4)` (the two notions of Clifford vector agree) and
  `vec_mem_iff : (x ∈ NotInvariant.O50 ∧ Cl.IsVec x) ↔ Θ x ∈ O50Hemisphere.VecO50`.

## Method

`Mq` is the `16 × 16` integer matrix whose row `k` is the 16 real coordinates (`cd`) of
`ψ(Θ(e_k))` for the blade `e_k`; `cd_blade` proves this by induction over blades
(`e_k = i_{low k} e_{rest k}`, one product per step, checked by `decide +kernel`), and
`cd_Θ` gives `cd (ψ (Θ x)) = x Mq`. With `hzV` the Hurwitz coordinates of each entry
(`HZ q ↔ 2 re q, imI q - re q, imJ q - re q, imK q - re q ∈ ℤ`, `HZ_iff4`), membership in
`ψ⁻¹(M₂(Hur))` becomes `x N ∈ ℤ¹⁶` for `N` with `hzV (y Mq) = y N` (`hz_eq`), and membership
in `lat O50B` is `x O50D ∈ ℤ¹⁶` (`mem_lat_iff`). The certificates are `O50B_N_int`
(`O50B · N` integral: `ψ` maps the basis of `𝒪_{5,0}` into `M₂(Hur)`, `⊆`),
`Ninv_O50D_int` (`N⁻¹ · O50D` integral: the Hurwitz basis of `M₂(Hur)` is an integral
combination of `ψΘ(O50B)`, `⊇`) and `N_Ninv`; together they say the index is `1`. All
matrices were computed by the agent in Python (`fractions`, `sympy`) and are re-checked by
the kernel.

## Divergences

* `Θ` is a `ℚ`-algebra map `(-1,-1,-1,-1 / ℚ) → C 4 = (-1,-1,-1,-1 / ℚ) ⊗ ℝ`, not an
  isomorphism of the two ambient algebras (they have different base fields); its real
  extension `ΘrEquiv` is a linear isomorphism, and `O50_equiv` is a ring isomorphism of the
  two orders.
* The paper's description of `𝒪_{5,0}` (maximal order containing `∑ i_j/2`) is not used
  here; maximality is `NotInvariant.maximal_O50`, transported by `O50_equiv`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The Lean
statements, proofs and certificate matrices are AI-generated and checked by the Lean kernel;
no human has reviewed this file yet. Responsibility for the mathematics stays with the human
authors of the manuscript.
-/

set_option linter.style.longLine false

noncomputable section

namespace CliffAuto.CasesO5.O50Bridge

open CliffCases Matrix CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses
open scoped Quaternion

/-! ### The blade model and its generators -/

/-- The blade model `A = CliffCases.Cl 4 (fun _ => -1)` of `(-1,-1,-1,-1 / ℚ)` used in
`CasesO5/NotInvariant.lean`. -/
abbrev A := CliffAuto.CasesO5.NotInvariant.A

/-- Bitmask indices of the generators `i₁, …, i₄`. -/
def pw : Fin 4 → Fin (2 ^ 4) := ![1, 2, 4, 8]

/-- The generator `i_{j+1}` of the blade model. -/
def gen (j : Fin 4) : A := Cl.blade (pw j).val

theorem rels : gen 0 * gen 0 = -1 ∧ gen 1 * gen 1 = -1 ∧ gen 2 * gen 2 = -1 ∧
    gen 3 * gen 3 = -1 ∧ gen 1 * gen 0 = -(gen 0 * gen 1) ∧ gen 2 * gen 0 = -(gen 0 * gen 2) ∧
    gen 3 * gen 0 = -(gen 0 * gen 3) ∧ gen 2 * gen 1 = -(gen 1 * gen 2) ∧
    gen 3 * gen 1 = -(gen 1 * gen 3) ∧ gen 3 * gen 2 = -(gen 2 * gen 3) := by
  decide +kernel

theorem algebraMap_A (r : ℚ) : algebraMap ℚ A r = r • (1 : A) :=
  Algebra.algebraMap_eq_smul_one r

/-- `w ↦ w₀ i₁ + w₁ i₂ + w₂ i₃ + w₃ i₄`. -/
def fvec : (Fin 4 → ℚ) →ₗ[ℚ] A where
  toFun w := w 0 • gen 0 + w 1 • gen 1 + w 2 • gen 2 + w 3 • gen 3
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

/-- The form `x₁² + ⋯ + x₄²` on `ℚ⁴`. -/
abbrev qQ : QuadraticForm ℚ (Fin 4 → ℚ) := CliffAuto.Orders.EuclideanOrders.sumSq 4

theorem fvec_sq (w : Fin 4 → ℚ) : fvec w * fvec w = algebraMap ℚ A ((-qQ) w) := by
  obtain ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩ := rels
  have hq : (-qQ) w = -(w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) := by
    rw [_root_.neg_apply, CliffAuto.Orders.EuclideanOrders.sumSq_apply, Fin.sum_univ_four]
  rw [hq, algebraMap_A]
  change (w 0 • gen 0 + w 1 • gen 1 + w 2 • gen 2 + w 3 • gen 3) *
    (w 0 • gen 0 + w 1 • gen 1 + w 2 • gen 2 + w 3 • gen 3) = _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h11, h22, h33, h10, h20,
    h30, h21, h31, h32]
  module

/-- The rational Clifford algebra `Clf(ℚ⁴, x₁² + ⋯ + x₄²)` (Mathlib's
`CliffordAlgebra (-(x₁² + ⋯ + x₄²))`). -/
abbrev KQ := Clf qQ

/-- The algebra map `Clf(ℚ⁴, ∑ xⱼ²) → A`, `ι(w) ↦ ∑ wⱼ i_{j+1}`. -/
def Φh : KQ →ₐ[ℚ] A := CliffordAlgebra.lift (-qQ) ⟨fvec, fvec_sq⟩

theorem Φh_ι (w : Fin 4 → ℚ) : Φh (clfι qQ w) = fvec w := by simp [Φh, clfι]

/-- The generators `ι(e_j)` of `KQ`. -/
def e (j : Fin 4) : KQ := clfι qQ (Pi.single j 1)

theorem Φh_e (j : Fin 4) : Φh (e j) = gen j := by
  rw [e, Φh_ι]; fin_cases j <;> simp [fvec]

/-- The lowest generator of a nonzero blade. -/
def low (k : Fin (2 ^ 4)) : Fin 4 :=
  if k.val % 2 = 1 then 0 else if k.val % 4 = 2 then 1 else if k.val % 8 = 4 then 2 else 3

/-- The blade `k` with its lowest generator removed. -/
def rest (k : Fin (2 ^ 4)) : Fin (2 ^ 4) :=
  ⟨k.val - (pw (low k)).val, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

theorem rest_lt : ∀ k : Fin (2 ^ 4), k ≠ 0 → (rest k).val < k.val := by decide +kernel

/-- `e_k = i_{low k} e_{rest k}` (one product per blade; no nested products, to keep the
kernel computation small). -/
theorem blade_step : ∀ k : Fin (2 ^ 4), k ≠ 0 →
    (Cl.blade k.val : A) = gen (low k) * Cl.blade (rest k).val := by
  decide +kernel

theorem blade_zero : (Cl.blade (0 : Fin (2 ^ 4)).val : A) = 1 := by decide +kernel

/-- Induction over blades along `rest`. -/
theorem blade_induction (P : Fin (2 ^ 4) → Prop) (h0 : P 0)
    (hs : ∀ k, k ≠ 0 → P (rest k) → P k) : ∀ k, P k := by
  intro k
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact h0
    · exact hs k hk0 (ih _ (hk ▸ rest_lt k hk0) _ rfl)

theorem Φh_surjective : Function.Surjective Φh := by
  intro x
  have hb : ∀ k : Fin (2 ^ 4), (Cl.blade k.val : A) ∈ Φh.range := by
    refine blade_induction _ ?_ fun k hk ih => ?_
    · rw [blade_zero]; exact Subalgebra.one_mem _
    · rw [blade_step k hk]; exact Subalgebra.mul_mem _ ⟨e _, Φh_e _⟩ ih
  have : x ∈ Φh.range := by
    rw [Cl.eq_sum_blade x]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hb k) _
  exact this

theorem finrank_A : Module.finrank ℚ A = 16 :=
  show Module.finrank ℚ (Fin (2 ^ 4) → ℚ) = 16 by simp

instance : FiniteDimensional ℚ KQ :=
  Module.Basis.finiteDimensional_of_finite (clfBasis qQ (Pi.basisFun ℚ (Fin 4)))

theorem finrank_KQ : Module.finrank ℚ KQ = 16 := by
  rw [Module.finrank_eq_card_basis (clfBasis qQ (Pi.basisFun ℚ (Fin 4)))]
  simp [Fintype.card_finset]

theorem Φh_bijective : Function.Bijective Φh :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_KQ.trans finrank_A.symm) (f := Φh.toLinearMap)).2 Φh_surjective, Φh_surjective⟩

/-- `Clf(ℚ⁴, ∑ xⱼ²) ≃ A`. -/
def Φ : KQ ≃ₐ[ℚ] A := AlgEquiv.ofBijective Φh Φh_bijective

theorem Φ_apply (x : KQ) : Φ x = Φh x := rfl

/-! ### The map `Θ : A → C 4 = Clf(ℝ⁴, ∑ xⱼ²)`, `i_j ↦ i_j` -/

/-- `ℚ`-scalars act on `C 4` through `ℝ`. -/
theorem smul_eq_real (q : ℚ) (y : C 4) : q • y = (q : ℝ) • y := by
  rw [ratCast_smul_eq ℝ ℚ q y, Rat.cast_id]

/-- `ℚ⁴ ⊂ ℝ⁴`. -/
def castW (w : Fin 4 → ℚ) : W 4 := fun i => (w i : ℝ)

/-- `w ↦ ι(w)` for `w ∈ ℚ⁴ ⊂ ℝ⁴`. -/
def fR : (Fin 4 → ℚ) →ₗ[ℚ] C 4 where
  toFun w := clfι (Q 4) (castW w)
  map_add' x y := by
    rw [← map_add]; congr 1; funext i; simp [castW]
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_real, ← map_smul]; congr 1; funext i; simp [castW]

theorem fR_sq (w : Fin 4 → ℚ) : fR w * fR w = algebraMap ℚ (C 4) ((-qQ) w) := by
  change clfι (Q 4) (castW w) * clfι (Q 4) (castW w) = _
  rw [clfι_sq, IsScalarTower.algebraMap_apply ℚ ℝ (C 4), ← map_neg]
  congr 1
  rw [Q_apply, _root_.neg_apply, CliffAuto.Orders.EuclideanOrders.sumSq_apply]
  simp [castW]

/-- The lift `Clf(ℚ⁴, ∑ xⱼ²) → C 4` of `ℚ⁴ ⊂ ℝ⁴`. -/
def Ψ0 : KQ →ₐ[ℚ] C 4 := CliffordAlgebra.lift (-qQ) ⟨fR, fR_sq⟩

/-- **The natural map** `Θ : (-1,-1,-1,-1 / ℚ) → C_5`, `i_j ↦ i_j`, from the blade model of
`NotInvariant.lean` to the model `C 4` of `O50Hemisphere.lean`. -/
def Θ : A →ₐ[ℚ] C 4 := Ψ0.comp Φ.symm.toAlgHom

/-- `Θ(i_j) = i_j`. -/
theorem Θ_gen (j : Fin 4) : Θ (gen j) = clfι (Q 4) (Pi.single j 1) := by
  have h : Φ.symm (gen j) = e j := by
    rw [AlgEquiv.symm_apply_eq, Φ_apply, Φh_e]
  change Ψ0 (Φ.symm (gen j)) = _
  rw [h, Ψ0, e, clfι, CliffordAlgebra.lift_ι_apply]
  change clfι (Q 4) (castW _) = _
  congr 1; funext i
  by_cases hij : i = j
  · subst hij; simp [castW]
  · simp [castW, hij]

theorem Θ_one : Θ 1 = 1 := map_one Θ

/-! ### Coordinates on `M₂(ℍ)` -/

/-- `M₂(ℍ)`. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℍ[ℝ]

/-- The `16` real coordinates of `Z ∈ M₂(ℍ)`: index `8i + 4j + t` is the `t`-th coordinate
(`re, imI, imJ, imK`) of the entry `Z i j`. -/
def cd (Z : M2) : Fin 16 → ℝ := ![(Z 0 0).re, (Z 0 0).imI, (Z 0 0).imJ, (Z 0 0).imK,
    (Z 0 1).re, (Z 0 1).imI, (Z 0 1).imJ, (Z 0 1).imK,
    (Z 1 0).re, (Z 1 0).imI, (Z 1 0).imJ, (Z 1 0).imK,
    (Z 1 1).re, (Z 1 1).imI, (Z 1 1).imJ, (Z 1 1).imK]

/-- The product of `M₂(ℍ)` in coordinates, over any commutative ring. -/
def mulV {R : Type*} [CommRing R] (u v : Fin 16 → R) : Fin 16 → R := ![(u 0*v 0 - u 1*v 1 - u 2*v 2 - u 3*v 3) + (u 4*v 8 - u 5*v 9 - u 6*v 10 - u 7*v 11),
    (u 0*v 1 + u 1*v 0 + u 2*v 3 - u 3*v 2) + (u 4*v 9 + u 5*v 8 + u 6*v 11 - u 7*v 10),
    (u 0*v 2 - u 1*v 3 + u 2*v 0 + u 3*v 1) + (u 4*v 10 - u 5*v 11 + u 6*v 8 + u 7*v 9),
    (u 0*v 3 + u 1*v 2 - u 2*v 1 + u 3*v 0) + (u 4*v 11 + u 5*v 10 - u 6*v 9 + u 7*v 8),
    (u 0*v 4 - u 1*v 5 - u 2*v 6 - u 3*v 7) + (u 4*v 12 - u 5*v 13 - u 6*v 14 - u 7*v 15),
    (u 0*v 5 + u 1*v 4 + u 2*v 7 - u 3*v 6) + (u 4*v 13 + u 5*v 12 + u 6*v 15 - u 7*v 14),
    (u 0*v 6 - u 1*v 7 + u 2*v 4 + u 3*v 5) + (u 4*v 14 - u 5*v 15 + u 6*v 12 + u 7*v 13),
    (u 0*v 7 + u 1*v 6 - u 2*v 5 + u 3*v 4) + (u 4*v 15 + u 5*v 14 - u 6*v 13 + u 7*v 12),
    (u 8*v 0 - u 9*v 1 - u 10*v 2 - u 11*v 3) + (u 12*v 8 - u 13*v 9 - u 14*v 10 - u 15*v 11),
    (u 8*v 1 + u 9*v 0 + u 10*v 3 - u 11*v 2) + (u 12*v 9 + u 13*v 8 + u 14*v 11 - u 15*v 10),
    (u 8*v 2 - u 9*v 3 + u 10*v 0 + u 11*v 1) + (u 12*v 10 - u 13*v 11 + u 14*v 8 + u 15*v 9),
    (u 8*v 3 + u 9*v 2 - u 10*v 1 + u 11*v 0) + (u 12*v 11 + u 13*v 10 - u 14*v 9 + u 15*v 8),
    (u 8*v 4 - u 9*v 5 - u 10*v 6 - u 11*v 7) + (u 12*v 12 - u 13*v 13 - u 14*v 14 - u 15*v 15),
    (u 8*v 5 + u 9*v 4 + u 10*v 7 - u 11*v 6) + (u 12*v 13 + u 13*v 12 + u 14*v 15 - u 15*v 14),
    (u 8*v 6 - u 9*v 7 + u 10*v 4 + u 11*v 5) + (u 12*v 14 - u 13*v 15 + u 14*v 12 + u 15*v 13),
    (u 8*v 7 + u 9*v 6 - u 10*v 5 + u 11*v 4) + (u 12*v 15 + u 13*v 14 - u 14*v 13 + u 15*v 12)]

theorem cd_mul (Z Y : M2) : cd (Z * Y) = mulV (cd Z) (cd Y) := by
  funext c
  fin_cases c <;>
  simp only [cd, mulV, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

theorem mulV_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v : Fin 16 → R) :
    mulV (fun c => f (u c)) (fun c => f (v c)) = fun c => f (mulV u v c) := by
  funext c; fin_cases c <;> simp [mulV]

/-- `cd` as a linear map. -/
def cdL : M2 →ₗ[ℝ] (Fin 16 → ℝ) where
  toFun := cd
  map_add' Z Y := by funext c; fin_cases c <;> simp [cd]
  map_smul' r Z := by funext c; fin_cases c <;> simp [cd]

/-- Coordinates of `ψ(i_j)`. -/
def gV : Fin 4 → Fin 16 → ℚ := ![![0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]]

/-- Coordinates of `1`. -/
def oneV : Fin 16 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The matrix of `ψ ∘ Θ`: row `k` holds the coordinates of `ψ(Θ(e_k))`. -/
def Mq : Matrix (Fin (2 ^ 4)) (Fin 16) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The rows of `Mq`. -/
def MqF (k : Fin (2 ^ 4)) : Fin 16 → ℚ := fun c => Mq k c

theorem Mq_step : ∀ k : Fin (2 ^ 4), k ≠ 0 → ∀ c : Fin 16,
    mulV (gV (low k)) (MqF (rest k)) c = MqF k c := by decide +kernel

theorem Mq_zero : ∀ c : Fin 16, oneV c = MqF 0 c := by decide +kernel

open CliffAuto.CasesO5.O50Hemisphere (psi psi_ι fP qv) in
theorem cd_psi_gen (j : Fin 4) :
    cd (psi (clfι (Q 4) (Pi.single j 1))) = fun c => (gV j c : ℝ) := by
  rw [psi_ι]; funext c; fin_cases j <;> fin_cases c <;> simp [cd, fP, qv, gV]

theorem cd_one : cd 1 = fun c => (oneV c : ℝ) := by
  funext c; fin_cases c <;> simp [cd, oneV]

open CliffAuto.CasesO5.O50Hemisphere (psi) in
/-- The coordinates of `ψ(Θ(e_k))` are the row `k` of `Mq`. -/
theorem cd_blade : ∀ k : Fin (2 ^ 4),
    cd (psi (Θ (Cl.blade k.val))) = fun c => (Mq k c : ℝ) := by
  refine blade_induction _ ?_ fun k hk ih => ?_
  · rw [blade_zero, map_one, map_one, cd_one]; funext c; rw [Mq_zero c]; rfl
  · rw [blade_step k hk, map_mul, map_mul, cd_mul, Θ_gen, cd_psi_gen, ih]
    have := mulV_map (Rat.castHom ℝ) (gV (low k)) (MqF (rest k))
    simp only [Rat.coe_castHom] at this
    change mulV (fun c => ((gV (low k) c : ℚ) : ℝ)) (fun c => ((MqF (rest k) c : ℚ) : ℝ)) = _
    rw [this]; funext c; rw [Mq_step k hk c]; rfl

/-! ### `Θ` in coordinates; `Θ` extended to `ℝ` is bijective -/

open CliffAuto.CasesO5.O50Hemisphere (psi)

/-- `Θ(e_k)` for the blades `e_k` of `A`. -/
def bC (k : Fin (2 ^ 4)) : C 4 := Θ (Cl.blade k.val)

/-- The `ℝ`-linear extension of `Θ`: `a ↦ ∑ a_k Θ(e_k)`. -/
def Θr : (Fin (2 ^ 4) → ℝ) →ₗ[ℝ] C 4 where
  toFun a := ∑ k, a k • bC k
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

/-- `Mq` over `ℝ`. -/
def MqR : Matrix (Fin (2 ^ 4)) (Fin 16) ℝ := Mq.map (Rat.castHom ℝ)

theorem cd_Θr (a : Fin (2 ^ 4) → ℝ) : cd (psi (Θr a)) = a ᵥ* MqR := by
  change cdL (psi (∑ k, a k • bC k)) = _
  rw [map_sum, map_sum, vecMul_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul]
  congr 1
  exact cd_blade k

theorem Θ_eq (x : A) : Θ x = Θr (fun k => (x k : ℝ)) := by
  change Θ x = ∑ k, (x k : ℝ) • bC k
  conv_lhs => rw [Cl.eq_sum_blade x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_real]; rfl

theorem cd_Θ (x : A) : cd (psi (Θ x)) = fun c => ((Cl.coords x ᵥ* Mq) c : ℝ) := by
  rw [Θ_eq, cd_Θr]; funext c
  simp [Matrix.vecMul, dotProduct, MqR, Cl.coords]

/-- The inverse of `Mq`. -/
def Minv : Matrix (Fin 16) (Fin (2 ^ 4)) ℚ := !![1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2;
    0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 0;
    0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 0, 0, 0, 0, 0;
    0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1/2, 1/2, 0, 0, 0, 0, 0, 0, 0;
    1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2;
    0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, -1/2, 0, 0, 0, 0, 0, 0]

theorem Mq_Minv : Mq * Minv = 1 := by apply eq_of_matBeq; decide +kernel

/-- `Minv` over `ℝ`. -/
def MinvR : Matrix (Fin 16) (Fin (2 ^ 4)) ℝ := Minv.map (Rat.castHom ℝ)

theorem MqR_MinvR : MqR * MinvR = 1 := by
  rw [MqR, MinvR, ← Matrix.map_mul, Mq_Minv, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Θr_injective : Function.Injective Θr := by
  intro a b h
  have h1 := congrArg (fun y => cd (psi y) ᵥ* MinvR) h
  simp only [cd_Θr, vecMul_vecMul, MqR_MinvR, vecMul_one] at h1
  exact h1

instance : FiniteDimensional ℝ (C 4) :=
  Module.Basis.finiteDimensional_of_finite (clfBasis (Q 4) (Pi.basisFun ℝ (Fin 4)))

theorem finrank_C4 : Module.finrank ℝ (C 4) = 16 := by
  rw [Module.finrank_eq_card_basis (clfBasis (Q 4) (Pi.basisFun ℝ (Fin 4)))]
  simp [Fintype.card_finset]

theorem Θr_bijective : Function.Bijective Θr :=
  ⟨Θr_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_C4]; simp)).1 Θr_injective⟩

/-- `Θ ⊗ ℝ`: the images `Θ(e_k)` of the `16` blades form an `ℝ`-basis of `C 4`. -/
def ΘrEquiv : (Fin (2 ^ 4) → ℝ) ≃ₗ[ℝ] C 4 := LinearEquiv.ofBijective Θr Θr_bijective

theorem Θ_injective : Function.Injective Θ := by
  intro x y h
  rw [Θ_eq, Θ_eq] at h
  have h2 := Θr_injective h
  funext k
  exact_mod_cast congrFun h2 k


/-! ### Hurwitz conditions in coordinates -/

open CliffAuto.CasesO4.O4Spheres (HZ)

theorem HZ_iff4 (q : ℍ[ℝ]) : HZ q ↔ (∃ n : ℤ, 2 * q.re = n) ∧ (∃ n : ℤ, q.imI - q.re = n) ∧
    (∃ n : ℤ, q.imJ - q.re = n) ∧ (∃ n : ℤ, q.imK - q.re = n) := by
  constructor
  · rintro ⟨m0, m1, m2, m3, rfl⟩
    exact ⟨⟨m0, by simp; ring⟩, ⟨m1, by simp⟩, ⟨m2, by simp⟩, ⟨m3, by simp⟩⟩
  · rintro ⟨⟨n0, h0⟩, ⟨n1, h1⟩, ⟨n2, h2⟩, ⟨n3, h3⟩⟩
    refine ⟨n0, n1, n2, n3, ?_⟩
    ext <;> simp <;> linarith

/-- The Hurwitz coordinates `(2a, b - a, c - a, d - a)` of each entry `a + bi + cj + dk`:
`a + bi + cj + dk ∈ Hur` iff all four are integers. -/
def hzV {R : Type*} [CommRing R] (u : Fin 16 → R) : Fin 16 → R := ![2 * u 0, u 1 - u 0, u 2 - u 0, u 3 - u 0, 2 * u 4, u 5 - u 4, u 6 - u 4, u 7 - u 4, 2 * u 8, u 9 - u 8, u 10 - u 8, u 11 - u 8, 2 * u 12, u 13 - u 12, u 14 - u 12, u 15 - u 12]

/-- The inverse of `hzV`. -/
def hzInv {R : Type*} [Field R] (u : Fin 16 → R) : Fin 16 → R := ![u 0 / 2, u 1 + u 0 / 2, u 2 + u 0 / 2, u 3 + u 0 / 2, u 4 / 2, u 5 + u 4 / 2, u 6 + u 4 / 2, u 7 + u 4 / 2, u 8 / 2, u 9 + u 8 / 2, u 10 + u 8 / 2, u 11 + u 8 / 2, u 12 / 2, u 13 + u 12 / 2, u 14 + u 12 / 2, u 15 + u 12 / 2]

theorem hzV_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 16 → R) :
    hzV (fun c => f (u c)) = fun c => f (hzV u c) := by
  funext c; fin_cases c <;> simp [hzV, map_ofNat]

theorem hzInv_cast (u : Fin 16 → ℚ) :
    hzInv (fun c => (u c : ℝ)) = fun c => ((hzInv u c : ℚ) : ℝ) := by
  funext c; fin_cases c <;> simp [hzInv]

theorem hzInv_hzV (u : Fin 16 → ℝ) : hzInv (hzV u) = u := by
  funext c; fin_cases c <;> simp [hzInv, hzV]

/-- `Z ∈ M₂(Hur)` iff its Hurwitz coordinates are integers. -/
theorem M2Hur_iff (Z : M2) : (∀ i j, HZ (Z i j)) ↔ ∀ c, ∃ n : ℤ, hzV (cd Z) c = n := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := (HZ_iff4 _).1 (h 0 0)
    obtain ⟨h4, h5, h6, h7⟩ := (HZ_iff4 _).1 (h 0 1)
    obtain ⟨h8, h9, h10, h11⟩ := (HZ_iff4 _).1 (h 1 0)
    obtain ⟨h12, h13, h14, h15⟩ := (HZ_iff4 _).1 (h 1 1)
    intro c
    fin_cases c
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · intro h i j
    rw [HZ_iff4]
    fin_cases i <;> fin_cases j
    exacts [⟨h 0, h 1, h 2, h 3⟩, ⟨h 4, h 5, h 6, h 7⟩, ⟨h 8, h 9, h 10, h 11⟩,
      ⟨h 12, h 13, h 14, h 15⟩]

/-- `Θ x ∈ ψ⁻¹(M₂(Hur))` in rational coordinates. -/
theorem Θ_mem_iff (x : A) : Θ x ∈ CliffAuto.CasesO5.O50Hemisphere.O50 ↔
    ∀ c, (hzV (Cl.coords x ᵥ* Mq) c).den = 1 := by
  change (∀ i j, HZ (psi (Θ x) i j)) ↔ _
  rw [M2Hur_iff, cd_Θ]
  have h := hzV_map (Rat.castHom ℝ) (Cl.coords x ᵥ* Mq)
  simp only [Rat.coe_castHom] at h
  rw [h]
  refine forall_congr' fun c => ?_
  constructor
  · rintro ⟨n, hn⟩
    simp only at hn
    have : hzV (Cl.coords x ᵥ* Mq) c = (n : ℚ) := by exact_mod_cast hn
    rw [this]; exact Rat.den_intCast n
  · intro hc
    refine ⟨(hzV (Cl.coords x ᵥ* Mq) c).num, ?_⟩
    have e := ((Rat.den_eq_one_iff _).1 hc).symm
    simp only
    exact_mod_cast e

/-! ### The lattice certificate -/

/-- The matrix of `y ↦ hzV (y Mq)`. -/
def N : Matrix (Fin (2 ^ 4)) (Fin 16) ℚ := !![2, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 2, -1, -1, -1, -2, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 1, 1, 1, -2, 1, 1, 1, 0, 0, 0, 0;
    -2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1]

/-- Its inverse. -/
def Ninv : Matrix (Fin 16) (Fin (2 ^ 4)) ℚ := !![1/4, 0, 0, 1/4, 0, 1/4, 1/4, 0, 0, 1/4, -1/4, 0, 1/4, 0, 0, -1/4;
    0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 0;
    0, 1/4, 1/4, 0, 1/4, 0, 0, 1/4, 1/4, 0, 0, -1/4, 0, 1/4, -1/4, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 0, 0, 0, 0, 0;
    0, -1/4, 1/4, 0, 1/4, 0, 0, -1/4, 1/4, 0, 0, 1/4, 0, -1/4, -1/4, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/2, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1/2, 1/2, 0, 0, 0, 0, 0, 0, 0;
    1/4, 0, 0, -1/4, 0, -1/4, 1/4, 0, 0, -1/4, -1/4, 0, 1/4, 0, 0, 1/4;
    0, 0, 0, -1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, -1/2, 0, 0, 0, 0, 0, 0]

theorem N_Ninv : N * Ninv = 1 := by apply eq_of_matBeq; decide +kernel

/-- `⊆`: the basis `O50B` of `𝒪_{5,0}` has integral Hurwitz coordinates. -/
theorem O50B_N_int : ∀ i : Fin (2 ^ 4), ∀ c : Fin 16,
    ((CliffAuto.CasesO5.NotInvariant.O50B * N) i c).den = 1 := by decide +kernel

/-- `⊇`: the Hurwitz basis of `M₂(Hur)` has integral coordinates in the basis `O50B`. -/
theorem Ninv_O50D_int : ∀ c : Fin 16, ∀ j : Fin (2 ^ 4),
    ((Ninv * CliffAuto.CasesO5.NotInvariant.O50D) c j).den = 1 := by decide +kernel

theorem hz_basis : ∀ k : Fin (2 ^ 4), ∀ c : Fin 16,
    hzV (Pi.single k 1 ᵥ* Mq) c = (Pi.single k 1 ᵥ* N) c := by decide +kernel

/-- `hzV` as a linear map. -/
def hzL : (Fin 16 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ) where
  toFun := hzV
  map_add' u v := by funext c; fin_cases c <;> simp [hzV] <;> ring
  map_smul' r u := by funext c; fin_cases c <;> simp [hzV] <;> ring

theorem hz_eq (y : Fin (2 ^ 4) → ℚ) : hzV (y ᵥ* Mq) = y ᵥ* N := by
  have h : hzL ∘ₗ Matrix.vecMulLinear Mq = Matrix.vecMulLinear N := by
    refine (Pi.basisFun ℚ (Fin (2 ^ 4))).ext fun k => ?_
    funext c
    simp only [LinearMap.comp_apply, Matrix.coe_vecMulLinear, Pi.basisFun_apply]
    exact hz_basis k c
  exact congrArg (fun f => f y) h

theorem den_one_iff (q : ℚ) : q.den = 1 ↔ q ∈ (Int.castRingHom ℚ).range :=
  ⟨fun h => ⟨q.num, (Rat.den_eq_one_iff q).1 h⟩, by rintro ⟨n, rfl⟩; exact Rat.den_intCast n⟩

theorem vecMul_den {m n : ℕ} (w : Fin m → ℚ) (U : Matrix (Fin m) (Fin n) ℚ)
    (hw : ∀ i, (w i).den = 1) (hU : ∀ i j, (U i j).den = 1) (j : Fin n) :
    ((w ᵥ* U) j).den = 1 := by
  rw [den_one_iff]
  simp only [Matrix.vecMul, dotProduct]
  exact Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ ((den_one_iff _).1 (hw i)) ((den_one_iff _).1 (hU i j))

/-- The two lattices agree in coordinates. -/
theorem lattice_iff (y : Fin (2 ^ 4) → ℚ) :
    (∀ c, (hzV (y ᵥ* Mq) c).den = 1) ↔
      ∀ j, ((y ᵥ* CliffAuto.CasesO5.NotInvariant.O50D) j).den = 1 := by
  rw [hz_eq]
  constructor
  · intro h j
    have e : y ᵥ* CliffAuto.CasesO5.NotInvariant.O50D =
        (y ᵥ* N) ᵥ* (Ninv * CliffAuto.CasesO5.NotInvariant.O50D) := by
      rw [vecMul_vecMul, ← Matrix.mul_assoc, N_Ninv, Matrix.one_mul]
    rw [e]; exact vecMul_den _ _ h Ninv_O50D_int j
  · intro h c
    have e : y ᵥ* N = (y ᵥ* CliffAuto.CasesO5.NotInvariant.O50D) ᵥ*
        (CliffAuto.CasesO5.NotInvariant.O50B * N) := by
      rw [vecMul_vecMul, ← Matrix.mul_assoc, CliffAuto.CasesO5.NotInvariant.O50_inv.2,
        Matrix.one_mul]
    rw [e]; exact vecMul_den _ _ h O50B_N_int c

/-! ### The bridge -/

/-- **The two models of `𝒪_{5,0}` agree**: `x ∈ 𝒪_{5,0}` (the lattice `lat O50B` of
`NotInvariant.lean`) iff `Θ x ∈ ψ⁻¹(M₂(Hur))` (the order of `O50Hemisphere.lean`). -/
theorem mem_iff (x : A) :
    x ∈ CliffAuto.CasesO5.NotInvariant.O50 ↔ Θ x ∈ CliffAuto.CasesO5.O50Hemisphere.O50 := by
  rw [Θ_mem_iff, lattice_iff]
  exact mem_lat_iff _ _ CliffAuto.CasesO5.NotInvariant.O50_inv.1
    CliffAuto.CasesO5.NotInvariant.O50_inv.2 x

/-- Every element of `ψ⁻¹(M₂(Hur))` is `Θ` of an element of `A`. -/
theorem exists_preimage {y : C 4} (hy : y ∈ CliffAuto.CasesO5.O50Hemisphere.O50) :
    ∃ x : A, Θ x = y := by
  obtain ⟨a, rfl⟩ := Θr_bijective.2 y
  have h := (M2Hur_iff _).1 hy
  rw [cd_Θr] at h
  choose n hn using h
  set r : Fin 16 → ℚ := hzInv (fun c => (n c : ℚ))
  have ha : a ᵥ* MqR = fun c => (r c : ℝ) := by
    rw [← hzInv_hzV (a ᵥ* MqR), show hzV (a ᵥ* MqR) = fun c => (((n c : ℚ)) : ℝ) from
      funext fun c => by rw [hn c]; simp, hzInv_cast]
  refine ⟨Cl.mk (r ᵥ* Minv), ?_⟩
  rw [Θ_eq]
  congr 1
  have e : a = (a ᵥ* MqR) ᵥ* MinvR := by rw [vecMul_vecMul, MqR_MinvR, vecMul_one]
  rw [e, ha]
  funext k
  simp [Matrix.vecMul, dotProduct, MinvR, Cl.mk]

/-- `Θ(𝒪_{5,0}) = ψ⁻¹(M₂(Hur))`. -/
theorem image_eq : Θ '' (CliffAuto.CasesO5.NotInvariant.O50 : Set A) =
    (CliffAuto.CasesO5.O50Hemisphere.O50 : Set (C 4)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_iff x).1 hx
  · intro hy
    obtain ⟨x, rfl⟩ := exists_preimage hy
    exact ⟨x, (mem_iff x).2 hy, rfl⟩

/-- `Θ` restricted to `𝒪_{5,0}`. -/
def ΘO : CliffAuto.CasesO5.NotInvariant.toSubring CliffAuto.CasesO5.NotInvariant.O50
    CliffAuto.CasesO5.NotInvariant.orders.1 →+* CliffAuto.CasesO5.O50Hemisphere.O50 :=
  (Θ.toRingHom.comp (Subring.subtype _)).codRestrict _ fun x => (mem_iff x.1).1 x.2

/-- **The ring isomorphism** `𝒪_{5,0} (NotInvariant) ≃ 𝒪_{5,0} (O50Hemisphere)` induced by
`Θ`. -/
def O50_equiv : CliffAuto.CasesO5.NotInvariant.toSubring CliffAuto.CasesO5.NotInvariant.O50
    CliffAuto.CasesO5.NotInvariant.orders.1 ≃+* CliffAuto.CasesO5.O50Hemisphere.O50 :=
  RingEquiv.ofBijective ΘO
    ⟨fun x y h => Subtype.ext (Θ_injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := exists_preimage y.2
      exact ⟨⟨x, (mem_iff x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩

theorem O50_equiv_apply (x) : (O50_equiv x : C 4) = Θ x.1 := rfl

/-! ### Clifford vectors -/

theorem E_succ : ∀ j : Fin 4, CliffAuto.CasesO5.NotInvariant.E j.succ = gen j := by
  decide +kernel

theorem E_zero : CliffAuto.CasesO5.NotInvariant.E 0 = 1 := by decide +kernel

theorem Θ_mem_Vec (x : A) (hx : Cl.IsVec x) : Θ x ∈ Vec (Q 4) := by
  rw [CliffAuto.CasesO5.NotInvariant.vec_expand x hx, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul, smul_eq_real]
  refine Submodule.smul_mem _ _ ?_
  induction k using Fin.cases with
  | zero => rw [E_zero, map_one]; exact Submodule.subset_span (Set.mem_insert _ _)
  | succ j => rw [E_succ j, Θ_gen]; exact clfι_mem_Vec _ _

theorem nonvec : ∀ k : Fin (2 ^ 4), 1 < CliffCases.grade 4 k.val →
    k ≠ 0 ∧ ∀ j : Fin 4, k ≠ pw j := by decide +kernel

theorem Θr_single (k : Fin (2 ^ 4)) : Θr (Pi.single k 1) = bC k := by
  change ∑ l, (Pi.single k 1 : Fin (2 ^ 4) → ℝ) l • bC l = _
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem isVec_of_Θ (x : A) (h : Θ x ∈ Vec (Q 4)) : Cl.IsVec x := by
  obtain ⟨r, w, hrw⟩ := (mem_Vec_iff (Q 4) _).1 h
  set a : Fin (2 ^ 4) → ℝ := r • Pi.single 0 1 + ∑ j, w j • Pi.single (pw j) 1 with ha_def
  have ha : Θr a = algebraMap ℝ (C 4) r + clfι (Q 4) w := by
    rw [ha_def, map_add, map_smul, map_sum, Θr_single]
    have hw : w = ∑ j, w j • Pi.single j 1 := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    rw [Algebra.algebraMap_eq_smul_one]
    congr 1
    · congr 1; change Θ (Cl.blade (0 : Fin (2 ^ 4)).val) = 1; rw [blade_zero, map_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Θr_single, map_smul]; congr 1; exact Θ_gen j
  have hx := Θr_injective ((Θ_eq x).symm.trans (hrw.trans ha.symm))
  intro k hk
  obtain ⟨h0, hj⟩ := nonvec k hk
  have hk' := congrFun hx k
  have : a k = 0 := by
    simp [ha_def, h0, Finset.sum_apply, fun j => (hj j)]
  exact_mod_cast hk'.trans this

/-- **`Θ` matches the Clifford vectors**: `x ∈ Vec` (blade model) iff `Θ x ∈ Vec(C 4)`. -/
theorem isVec_iff (x : A) : Cl.IsVec x ↔ Θ x ∈ Vec (Q 4) :=
  ⟨Θ_mem_Vec x, isVec_of_Θ x⟩

/-- `Vec(𝒪_{5,0})` in the two models: `x ∈ 𝒪_{5,0} ∩ V` iff `Θ x ∈ VecO50`. -/
theorem vec_mem_iff (x : A) : (x ∈ CliffAuto.CasesO5.NotInvariant.O50 ∧ Cl.IsVec x) ↔
    Θ x ∈ CliffAuto.CasesO5.O50Hemisphere.VecO50 :=
  and_congr (mem_iff x) (isVec_iff x)

end CliffAuto.CasesO5.O50Bridge
