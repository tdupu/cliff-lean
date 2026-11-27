import Mathlib
import CliffAuto.BlackBox.RealCliffordTable
import CliffAuto.BlackBox.ReinerLocal
import CliffAuto.Clifford.CSA2
import CliffAuto.Orders.MaximalOrdersFinal2

/-!
# The ramified real places of `C = Clf(q)` (NIGHT-QUEUE item 92)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`prop:maximal-orders-unique` (2), L2678-2682: for `r` odd and `δ` not a square, a real place `w` of
the centre `K = ℚ(√δ)` ramifies in `C` iff `s₊ - s₋ ≡ 3 (mod 8)`.

This file proves the black box `CliffAuto.BlackBox.ReinerLocal.CliffordRealPlaceRamification`
(`cliffordRealPlaceRamification`) from the smaller black box
`CliffAuto.BlackBox.RealClifford.RealCliffordTable` (the even-rank half of the classification of
real Clifford algebras `Cl_{p,q}`), and re-proves the four consumers in
`CliffAuto.Orders.MaximalOrdersFinal2` with `RealCliffordTable` in place of
`CliffordRealPlaceRamification` (`*_table`).

## Proof (differs from the manuscript's sketch, same mathematics)

Write `r = m + 1` (`m` even), `d_j = q(b_j)`, `γ_j` the basis vectors, `V = ⟨γ_1,…,γ_m⟩`.
1. `jscalar_pos`: a real embedding `σ` of `K` forces `J^2 > 0` (`J ∈ Z(C) = K`, so
   `J^2 = σ(J)^2`); with `r = 2k+1` this gives `s₊ - s₋ ≡ 3 (mod 4)` (`sub_emod_four_of_pos`).
2. `nonempty_realEquiv`: `ℝ ⊗_{K,σ} C ≅ Cl(Σ ε_j x_j²)` with `ε_j = sign(-d_r d_j)`, `j ≤ m`
   (Mathlib convention). The map `ℝ ⊗_ℚ Clf(d_r q|_V) → ℝ ⊗_K C`, `a ⊗ γ_j ↦ a ⊗ γ_j γ_r`, is
   injective because the source is `Cl_ℝ(-(d_r q|_V)_ℝ)` (`CliffordAlgebra.equivBaseChange`), a
   simple ring (`CSA2.isSimpleRing_of_even`), and onto because `C = C_+ · Z(C)`
   (`CSA2.tensorMap_surjective`) and `Z(C) = K` acts through `σ`. The real form is then
   diagonalised to `±1` weights (`isometryEquivBasisRepr`, `isometryEquivSignWeightedSumSquares`).
   This replaces the manuscript's "the parity involution identifies the two completions"
   (bundled item (i) of the old black box): both completions are `ℝ ⊗_ℚ C_+`.
3. `evenWeight_count`: `#{ε_j = 1} - #{ε_j = -1} = ∓(s₊ - s₋) + 1` (sign according to `d_r`).
4. `RealCliffordTable` (`m` even): the real algebra is `M_k(ℝ)` iff that difference is
   `≡ 0, 2 (mod 8)`, i.e. iff `s₊ - s₋ ≡ 1, 7 (mod 8)`. With step 1, ramified iff
   `s₊ - s₋ ≡ 3 (mod 8)`.

## Divergences

* The hypothesis "`δ` not a square" of the black box is not used: a field `K` over which `C` is
  central with a real place already forces what is needed.
* The classification of real Clifford algebras is NOT proved; it is the new black box
  `RealCliffordTable` (`CliffAuto/BlackBox/RealCliffordTable.lean`), only its even-rank,
  "is `M_k(ℝ)`" part.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.CliffordRealPlace

open NumberField Module TensorProduct QuadraticMap
open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal CliffAuto.BlackBox.RealClifford

section Sign

/-- The sign of a product of nonzero rationals. -/
theorem prod_eq_neg_one_pow_mul {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∏ i, f i = (-1) ^ (Finset.univ.filter fun i => f i < 0).card * ∏ i, |f i| := by
  have hf : ∀ i, f i = (if f i < 0 then (-1 : ℚ) else 1) * |f i| := by
    intro i
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  conv_lhs => rw [Finset.prod_congr rfl (fun i _ => hf i)]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem pos_prod_iff {ι : Type*} [Fintype ι] (f : ι → ℚ) (hf : ∀ i, f i ≠ 0) (e : ℕ) :
    0 < (-1) ^ e * ∏ i, f i ↔ Even (e + (Finset.univ.filter fun i => f i < 0).card) := by
  have hP : 0 < ∏ i, |f i| := Finset.prod_pos fun i _ => abs_pos.mpr (hf i)
  rw [prod_eq_neg_one_pow_mul, ← mul_assoc, ← pow_add]
  rcases Nat.even_or_odd (e + (Finset.univ.filter fun i => f i < 0).card) with h | h
  · rw [h.neg_one_pow, one_mul]; exact ⟨fun _ => h, fun _ => hP⟩
  · rw [h.neg_one_pow, neg_one_mul]
    exact ⟨fun h' => absurd h' (not_lt.mpr (neg_nonpos.mpr hP.le)),
      fun h' => absurd h' (Nat.not_even_iff_odd.mpr h)⟩

end Sign

section Counting

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) {r : ℕ}
  (b : Module.Basis (Fin r) ℚ W)

theorem sPlus_add_sMinus (hnd : ∀ j, q (b j) ≠ 0) : sPlus q b + sMinus q b = r := by
  unfold sPlus sMinus
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < q (b j))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' : (Finset.univ.filter fun j => q (b j) < 0) =
      Finset.univ.filter fun j => ¬ 0 < q (b j) :=
    Finset.filter_congr fun j _ =>
      ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) (hnd j)⟩
  rw [h', h]

theorem sub_emod_four_of_pos (hnd : ∀ j, q (b j) ≠ 0) {k : ℕ} (hr : r = 2 * k + 1)
    (hpos : 0 < Jscalar q b) : ((sPlus q b : ℤ) - sMinus q b) % 4 = 3 := by
  subst hr
  have hsum := sPlus_add_sMinus q b hnd
  unfold Jscalar at hpos
  rw [pos_prod_iff (fun i => q (b i)) hnd] at hpos
  have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = 2 * (k * (k + 1)) + (k + 1) := by
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * (2 * (k * (k + 1)) + (k + 1)) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  rw [h1, Nat.even_iff] at hpos
  change (2 * (k * (k + 1)) + (k + 1) + sMinus q b) % 2 = 0 at hpos
  omega

end Counting

section EvenCount

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℚ W)

/-- The weights `-(d_r d_j)`, `j < r`, of the even part `C_+ ≅ Clf(d_r q|_V)` in Mathlib's sign
convention. -/
noncomputable def evenWeight (j : Fin m) : ℚ := -(q (b (Fin.last m)) * q (b j.castSucc))

theorem card_pos_split :
    sPlus q b = (Finset.univ.filter fun j : Fin m => 0 < q (b j.castSucc)).card +
      if 0 < q (b (Fin.last m)) then 1 else 0 := by
  unfold sPlus; rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]

theorem card_neg_split :
    sMinus q b = (Finset.univ.filter fun j : Fin m => q (b j.castSucc) < 0).card +
      if q (b (Fin.last m)) < 0 then 1 else 0 := by
  unfold sMinus; rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]

/-- The signature of the even part: `p - q = ∓(s₊ - s₋) + 1`. -/
theorem evenWeight_count (hnd : ∀ j, q (b j) ≠ 0) :
    (((Finset.univ.filter fun j => 0 < evenWeight q b j).card : ℤ) -
        (Finset.univ.filter fun j => evenWeight q b j < 0).card =
      -((sPlus q b : ℤ) - sMinus q b) + 1) ∨
    (((Finset.univ.filter fun j => 0 < evenWeight q b j).card : ℤ) -
        (Finset.univ.filter fun j => evenWeight q b j < 0).card =
      ((sPlus q b : ℤ) - sMinus q b) + 1) := by
  rw [card_pos_split, card_neg_split]
  unfold evenWeight
  set d := q (b (Fin.last m)) with hd
  rcases lt_or_gt_of_ne (hnd (Fin.last m)) with h | h
  · right
    have e1 : (Finset.univ.filter fun j : Fin m => 0 < -(d * q (b j.castSucc))) =
        Finset.univ.filter fun j : Fin m => 0 < q (b j.castSucc) :=
      Finset.filter_congr fun j _ => by constructor <;> intro h' <;> nlinarith
    have e2 : (Finset.univ.filter fun j : Fin m => -(d * q (b j.castSucc)) < 0) =
        Finset.univ.filter fun j : Fin m => q (b j.castSucc) < 0 :=
      Finset.filter_congr fun j _ => by constructor <;> intro h' <;> nlinarith
    rw [e1, e2, ite_eq_right_iff.mpr (fun h' => absurd h' (not_lt.mpr h.le)), ite_eq_left_iff.mpr (fun h' => absurd h h')]
    push_cast; ring
  · left
    have e1 : (Finset.univ.filter fun j : Fin m => 0 < -(d * q (b j.castSucc))) =
        Finset.univ.filter fun j : Fin m => q (b j.castSucc) < 0 :=
      Finset.filter_congr fun j _ => by constructor <;> intro h' <;> nlinarith
    have e2 : (Finset.univ.filter fun j : Fin m => -(d * q (b j.castSucc)) < 0) =
        Finset.univ.filter fun j : Fin m => 0 < q (b j.castSucc) :=
      Finset.filter_congr fun j _ => by constructor <;> intro h' <;> nlinarith
    rw [e1, e2, ite_eq_left_iff.mpr (fun h' => absurd h h'), ite_eq_right_iff.mpr (fun h' => absurd h' (not_lt.mpr h.le))]
    push_cast; ring

end EvenCount

section RealForm

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {m : ℕ}
  {b : Module.Basis (Fin (m + 1)) ℚ W}

/-- `2` is invertible in `ℚ` (local). -/
local instance instInvTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
/-- `2` is invertible in `ℝ` (local). -/
noncomputable local instance instInvTwoReal : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

variable (q b) in
/-- The real form of `C_+`: the base change to `ℝ` of `-(d_r q|_V)` (Mathlib convention), on
`ℝ ⊗_ℚ V`. -/
noncomputable abbrev realForm : QuadraticForm ℝ (ℝ ⊗[ℚ] Vsub b) := (-(qV q b)).baseChange ℝ

variable (b) in
/-- The basis `1 ⊗ γ_j` (`j < r`) of `ℝ ⊗_ℚ V`. -/
noncomputable abbrev realBasis : Module.Basis (Fin m) ℝ (ℝ ⊗[ℚ] Vsub b) := (bV b).baseChange ℝ

theorem realForm_basis (j : Fin m) :
    realForm q b (realBasis b j) = (evenWeight q b j : ℝ) := by
  rw [Module.Basis.baseChange_apply, QuadraticForm.baseChange_tmul, mul_one, Rat.smul_one_eq_cast]
  simp [bV_apply, evenWeight]

theorem polar_realForm (hb : IsOrthoBasis q b) {i j : Fin m} (hij : i ≠ j) :
    polar (realForm q b) (realBasis b i) (realBasis b j) = 0 := by
  have h := isOrthoBasis_bV hb i j hij
  simp only [polar, Module.Basis.baseChange_apply] at h ⊢
  rw [← TensorProduct.tmul_add, QuadraticForm.baseChange_tmul, QuadraticForm.baseChange_tmul,
    QuadraticForm.baseChange_tmul, ← sub_smul, ← sub_smul]
  simp only [neg_apply]
  rw [show -(qV q b) (bV b i + bV b j) - -(qV q b) (bV b i) - -(qV q b) (bV b j) =
    -((qV q b) (bV b i + bV b j) - (qV q b) (bV b i) - (qV q b) (bV b j)) by ring, h, neg_zero,
    zero_smul]

theorem isOrtho_realForm (hb : IsOrthoBasis q b) :
    (associated (R := ℝ) (realForm q b)).IsOrthoᵢ (realBasis b) := by
  intro i j hij
  change associated (realForm q b) (realBasis b i) (realBasis b j) = 0
  rw [associated_apply]
  have := polar_realForm hb hij
  simp only [polar] at this
  rw [this, smul_zero]

variable (q b) in
/-- The signs `ε_j = sign(-(d_r d_j))`. -/
noncomputable def evenSign (j : Fin m) : SignType := SignType.sign (evenWeight q b j : ℝ)

/-- `realForm ≅ Σ ε_j x_j²`. -/
noncomputable def realFormIso (hb : IsOrthoBasis q b) :
    (realForm q b).IsometryEquiv (weightedSumSquares ℝ fun j => (evenSign q b j : ℝ)) :=
  let e₁ : (realForm q b).IsometryEquiv
      (weightedSumSquares ℝ fun j => realForm q b (realBasis b j)) :=
    ⟨(realForm q b).isometryEquivBasisRepr (realBasis b), fun x => by
      convert ((realForm q b).isometryEquivBasisRepr (realBasis b)).map_app x using 2
      rw [basisRepr_eq_of_iIsOrtho _ _ (isOrtho_realForm hb)]⟩
  (e₁.trans (QuadraticForm.weightedSumSquaresCongr (funext realForm_basis))).trans
    (QuadraticForm.isometryEquivSignWeightedSumSquares _)

theorem evenWeight_ne_zero (hnd : ∀ i, q (b i) ≠ 0) (j : Fin m) : evenWeight q b j ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (hnd _) (hnd _))

theorem evenSign_ne_zero (hnd : ∀ i, q (b i) ≠ 0) (j : Fin m) : evenSign q b j ≠ 0 := by
  unfold evenSign
  rw [sign_ne_zero]
  exact_mod_cast evenWeight_ne_zero hnd j

/-- `Cl(realForm)` is simple (`m` even). -/
theorem isSimpleRing_realForm (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) (hm : Even m) :
    IsSimpleRing (CliffordAlgebra (realForm q b)) := by
  have hb' : IsOrthoBasis (-realForm q b) (realBasis b) := by
    intro i j hij
    have := polar_realForm hb hij
    simp only [polar, neg_apply] at this ⊢
    linear_combination -this
  have hnd' : ∀ i, (-realForm q b) (realBasis b i) ≠ 0 := by
    intro i
    rw [neg_apply, realForm_basis, neg_ne_zero]
    exact_mod_cast evenWeight_ne_zero hnd i
  have := isSimpleRing_of_even (two_ne_zero) hb' hnd' hm
  change IsSimpleRing (CliffordAlgebra (-(-realForm q b))) at this
  rwa [neg_neg] at this

variable (q b) in
/-- `Cl(Σ ε_j x_j²) ≅ ℝ ⊗_ℚ Clf(d_r q|_V)` as `ℝ`-algebras. -/
noncomputable def signEquiv (hb : IsOrthoBasis q b) :
    CliffordAlgebra (weightedSumSquares ℝ fun j => (evenSign q b j : ℝ)) ≃ₐ[ℝ]
      ℝ ⊗[ℚ] Clf (qV q b) :=
  (CliffordAlgebra.equivOfIsometry (realFormIso hb).symm).trans
    (CliffordAlgebra.equivBaseChange ℝ (-(qV q b)))

theorem isSimpleRing_tensor (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) (hm : Even m) :
    IsSimpleRing (ℝ ⊗[ℚ] Clf (qV q b)) :=
  have := isSimpleRing_realForm hb hnd hm
  IsSimpleRing.of_ringEquiv (CliffordAlgebra.equivBaseChange ℝ (-(qV q b))).toRingEquiv this

end RealForm

section Place

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {m : ℕ}
  {b : Module.Basis (Fin (m + 1)) ℚ W}

/-- `Clf(d_r q|_V) → C`, `γ_j ↦ γ_j γ_r` (onto `C_+`). -/
noncomputable def evenIncl (hb : IsOrthoBasis q b) : Clf (qV q b) →ₐ[ℚ] Clf q :=
  (CliffordAlgebra.even (-q)).val.comp (toEvenB hb)

variable {K : Type*} [Field K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]

/-- **`C ⊗_{K,σ} ℝ ≅ Cl(Σ ε_j x_j²)`** for any ring map `σ : K → ℝ` (`m` even): the map
`ℝ ⊗_ℚ Clf(d_r q|_V) → ℝ ⊗_K C`, `a ⊗ y ↦ a ⊗ y γ_r`, is injective (simple source) and onto
(`C = C_+ · Z(C)` and `Z(C) = K`). -/
theorem nonempty_realEquiv (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) (hm : Even m)
    (σ : K →+* ℝ) :
    letI : Algebra K ℝ := σ.toAlgebra
    Nonempty (ℝ ⊗[K] Clf q ≃ₐ[ℝ]
      CliffordAlgebra (weightedSumSquares ℝ fun j => (evenSign q b j : ℝ))) := by
  let _ : Algebra K ℝ := σ.toAlgebra
  let g : Clf (qV q b) →ₐ[ℚ] ℝ ⊗[K] Clf q :=
    ((Algebra.TensorProduct.includeRight : Clf q →ₐ[K] ℝ ⊗[K] Clf q).toRingHom.comp
      (evenIncl hb).toRingHom).toRatAlgHom
  let Ψ : ℝ ⊗[ℚ] Clf (qV q b) →ₐ[ℝ] ℝ ⊗[K] Clf q :=
    Algebra.TensorProduct.lift (Algebra.ofId ℝ _) g (fun x y => by
      rw [Algebra.ofId_apply]; exact Algebra.commutes x (g y))
  have hΨ : ∀ (a : ℝ) (y : Clf (qV q b)), Ψ (a ⊗ₜ y) = a ⊗ₜ evenIncl hb y := by
    intro a y
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
      Algebra.TensorProduct.algebraMap_apply]
    change a ⊗ₜ[K] (1 : Clf q) * (1 ⊗ₜ evenIncl hb y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hsimple := isSimpleRing_tensor hb hnd hm
  have hinj : Function.Injective Ψ := Ψ.toRingHom.injective
  have key : ∀ c : Clf q, (1 : ℝ) ⊗ₜ[K] c ∈ Ψ.range := by
    intro c
    obtain ⟨t, rfl⟩ := tensorMap_surjective hb hnd hm c
    induction t using TensorProduct.inductionOn with
    | tmul e z =>
      rw [tensorMap_tmul]
      obtain ⟨κ, hκ⟩ : ∃ κ : K, algebraMap K (Clf q) κ = z :=
        (Algebra.IsCentral.mem_center_iff K).mp
          (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp z.2)) |>.imp
          fun _ h => h.symm
      obtain ⟨y, hy⟩ := toEvenB_surjective hb hnd e
      have he : (e : Clf q) * z = κ • evenIncl hb y := by
        rw [← hκ, Algebra.smul_def, ← Algebra.commutes, ← hy]; rfl
      rw [he, ← TensorProduct.smul_tmul]
      exact ⟨(κ • (1 : ℝ)) ⊗ₜ y, hΨ _ _⟩
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add]; exact add_mem hx hy
  have hsurj : Function.Surjective Ψ := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      have : a ⊗ₜ[K] c = a • ((1 : ℝ) ⊗ₜ[K] c) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Subalgebra.smul_mem _ (key c) a
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
  exact ⟨((AlgEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm.trans (signEquiv q b hb).symm)⟩

end Place

section Main

universe u v

/-- A ring map `σ : K → ℝ` from a field over which `C` is central forces `J^2 > 0`: `J` is central,
so `J = κ` for some `κ ∈ K`, and `J^2 = σ(κ)^2 ≥ 0` in `ℝ`. -/
theorem jscalar_pos {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
    {b : Module.Basis (Fin r) ℚ W} (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    {K : Type*} [Field K] [CharZero K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (σ : K →+* ℝ) :
    0 < Jscalar q b := by
  have hJ := Jelt_mem_center (q := q) (γ := b) hb b.span_eq hr
  obtain ⟨κ, hκ⟩ := (Algebra.IsCentral.mem_center_iff K).mp
    (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hJ))
  have hJJ := Jelt_mul_Jelt (q := q) (γ := b) hb
  rw [hκ, ← map_mul, IsScalarTower.algebraMap_apply ℚ K (Clf q)] at hJJ
  have h1 := congrArg σ ((algebraMap K (Clf q)).injective hJJ)
  rw [map_mul, eq_ratCast (algebraMap ℚ K), map_ratCast] at h1
  have h0 : (0 : ℝ) ≤ ((Jscalar q b : ℚ) : ℝ) := h1 ▸ mul_self_nonneg _
  exact lt_of_le_of_ne (by exact_mod_cast h0) (Jscalar_ne_zero hnd).symm

/-- **The ramified real places of `C`** (auto tex L2678-2682, inside the proof of
`prop:maximal-orders-unique` (2)): the black box `CliffordRealPlaceRamification` holds, given only
the classification of real Clifford algebras of even rank (`RealCliffordTable`). -/
theorem cliffordRealPlaceRamification (hT : RealCliffordTable) :
    CliffordRealPlaceRamification.{u, v} := by
  intro W _ _ q r b hb hnd hr _ K _ _ _ _ w hw
  have hpos := jscalar_pos hb hnd hr (w.embedding_of_isReal hw)
  obtain ⟨k, rfl⟩ := hr
  have h4 := sub_emod_four_of_pos q b hnd rfl hpos
  have hcount := evenWeight_count q b hnd
  have hTk := hT (2 * k) (evenSign q b) (even_two_mul k) (evenSign_ne_zero hnd)
  have e1 : (Finset.univ.filter fun j => evenSign q b j = 1) =
      Finset.univ.filter fun j => 0 < evenWeight q b j :=
    Finset.filter_congr fun j _ => by
      unfold evenSign; rw [sign_eq_one_iff]; exact Rat.cast_pos
  have e2 : (Finset.univ.filter fun j => evenSign q b j = -1) =
      Finset.univ.filter fun j => evenWeight q b j < 0 :=
    Finset.filter_congr fun j _ => by
      unfold evenSign; rw [sign_eq_neg_one_iff]; exact Rat.cast_lt_zero
  rw [e1, e2] at hTk
  obtain ⟨Φ⟩ := nonempty_realEquiv hb hnd (even_two_mul k) (w.embedding_of_isReal hw)
  have hram : IsRamifiedRealPlace K (Clf q) w ↔
      ¬ ∃ n : ℕ, Nonempty (CliffordAlgebra (weightedSumSquares ℝ fun j => (evenSign q b j : ℝ))
        ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
    constructor
    · rintro ⟨_, h⟩ ⟨n, ⟨e⟩⟩
      exact (h n).false (Φ.trans e)
    · intro h
      exact ⟨hw, fun n => ⟨fun e => h ⟨n, ⟨Φ.symm.trans e⟩⟩⟩⟩
  rw [hram, hTk]
  omega

end Main

section Corollaries

open IsDedekindDomain nonZeroDivisors
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **`prop:maximal-orders-unique` (2), bijection (tex L2622)**, with the black box `CliffordRealPlaceRamification` replaced by
`RealCliffordTable` (via `cliffordRealPlaceRamification`). Otherwise identical to
`MaximalOrdersFinal2.maximal_orders_unique_part2`. -/
theorem maximal_orders_unique_part2_table (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hT : RealCliffordTable)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
        (∀ (Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}) (M : AddSubgroup (Clf q))
          (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsConnecting K Λ Λ'.1 M →
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = latticeNrd nrd M →
          d Λ' = gcMk q b K I) ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d :=
  MaximalOrdersFinal2.maximal_orders_unique_part2 hRN hCE hWD hMul hE hS hLD hLB
    (cliffordRealPlaceRamification hT) hb hnd hr hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (2), "in particular" (tex L2623)**, with the black box `CliffordRealPlaceRamification` replaced by
`RealCliffordTable` (via `cliffordRealPlaceRamification`). Otherwise identical to
`MaximalOrdersFinal2.maximal_orders_conj_iff_odd`. -/
theorem maximal_orders_conj_iff_odd_table (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hT : RealCliffordTable)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      Odd (Nat.card (ClC q b K)) :=
  MaximalOrdersFinal2.maximal_orders_conj_iff_odd hRN hCE hWD hMul hE hS hLD hLB
    (cliffordRealPlaceRamification hT) hb hnd hr hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (3) (tex L2624)**, with the black box `CliffordRealPlaceRamification` replaced by
`RealCliffordTable` (via `cliffordRealPlaceRamification`). Otherwise identical to
`MaximalOrdersFinal2.maximal_orders_unique_part3`. -/
theorem maximal_orders_unique_part3_table (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hT : RealCliffordTable) (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  MaximalOrdersFinal2.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD hLB
    (cliffordRealPlaceRamification hT) hSL hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

/-- **`prop:maximal-orders-unique` (3), "in particular" (tex L2625)**, with the black box `CliffordRealPlaceRamification` replaced by
`RealCliffordTable` (via `cliffordRealPlaceRamification`). Otherwise identical to
`MaximalOrdersFinal2.iso_implies_conj_iff`. -/
theorem iso_implies_conj_iff_table (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hT : RealCliffordTable) (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  MaximalOrdersFinal2.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB
    (cliffordRealPlaceRamification hT) hSL hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

end Corollaries

end CliffAuto.Orders.CliffordRealPlace
