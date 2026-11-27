import CliffAuto.Orders.Clifford
import CliffAuto.Clifford.NormsOverQ
import CliffAuto.Clifford.BigForm

/-!
# `lem:units-norm-1` and `prop:units-finite`: Clifford units of rational definite orders

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`lem:units-norm-1` (L2975-2979) and `prop:units-finite` (L2995-3000).

Main declarations:
* `CliffAuto.Orders.Units.units_norm_one`, `CliffAuto.Orders.Units.units_finite`: the two
  claims in the `CliffAuto.Clifford` framework (`Clf (wSumSq d)`, `cliffordGroup`, `nrd`).
* `CliffAuto.Orders.Units.cliffordUnits_norm_eq_one'`,
  `CliffAuto.Orders.Units.cliffordUnits_finite'`: the same claims, with exactly the types of
  the `sorry`-ed `CliffAuto.Orders.Clifford.cliffordUnits_norm_eq_one` and
  `cliffordUnits_finite` (that file is not edited).

`O^×` is the group of *Clifford units* `U(O) ∩ Clf^×` (G2 E49 / L1505, referee's S03-13).

## Proof

The proof is not the manuscript's (which uses `N_A(x) = nrd(x)^{2^{n-1}}` and the embedding in
`CC_{n+1}`). It is an elementary bounded-coordinates argument (`Core` section), for any
`ℚ`-algebra `A` with an anti-involution `σ` and a basis `B` in which every `a` with
`a σ(a) = s ∈ ℚ` has `s = ∑ B.repr(a)_i² w_i` with all `w_i > 0`:
1. an order is a finitely generated `ℤ`-module, so the `B`-coordinates of its elements have a
   common denominator `D` (`exists_den`);
2. if `x ∈ U(O)` with `x σ(x) = s`, then `s ≠ 0`, and `x^m`, `x^{-m} ∈ O` have norms
   `s^m`, `s^{-m}`, so `N s^{±m}` is a positive integer for a fixed `N` and every `m`; as
   `t^m → 0` for `0 < t < 1`, this forces `s = 1` (`norm_eq_one`);
3. `∑ B.repr(x)_i² w_i = 1` bounds the integers `D · B.repr(x)_i`, so there are finitely many
   such `x` (`finite`).
The coordinate formula is `nrd_eq_sum_of_isScalar` (`SameNorms.lean`, the identity behind
`norms_over_q` in `NormsOverQ.lean`), for the orthogonal basis `γ_S` with weights
`∏_{i∈S} d_i`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Orders.Units

open Module CliffAuto.Orders

section Core

variable {A : Type*} [Ring A] [Algebra ℚ A] {ι : Type*} [Fintype ι]

/-- The coordinates of the elements of an order in a fixed `ℚ`-basis have a common
denominator. -/
theorem exists_den (B : Basis ι ℚ A) {O : Subring A} (hO : IsOrder O) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ O, ∀ i, ∃ z : ℤ, (D : ℚ) * B.repr x i = z := by
  classical
  obtain ⟨S0, hS, hfin⟩ := (AddSubgroup.fg_iff _).1 hO.1
  let S := hfin.toFinset
  let D : ℕ := ∏ g ∈ S, ∏ i, (B.repr g i).den
  have hD : 0 < D := Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => (B.repr g i).pos
  let H : AddSubgroup A :=
    { carrier := {x | ∀ i, ∃ z : ℤ, (D : ℚ) * B.repr x i = z}
      add_mem' := by
        intro a b ha hb i
        obtain ⟨z, hz⟩ := ha i
        obtain ⟨w, hw⟩ := hb i
        exact ⟨z + w, by simp [mul_add, hz, hw]⟩
      zero_mem' := fun i => ⟨0, by simp⟩
      neg_mem' := by
        intro a ha i
        obtain ⟨z, hz⟩ := ha i
        exact ⟨-z, by simp [hz]⟩ }
  have hSH : S0 ⊆ H := by
    intro g hg0 i
    have hg : g ∈ S := hfin.mem_toFinset.2 hg0
    have hdvd : (B.repr g i).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun i => (B.repr g i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun g : A => ∏ i, (B.repr g i).den) hg)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c * (B.repr g i).num, ?_⟩
    show (D : ℚ) * B.repr g i = _
    rw [hc, Nat.cast_mul, mul_comm ((B.repr g i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast; ring
  have hle : O.toAddSubgroup ≤ H := by
    rw [← hS]; exact (AddSubgroup.closure_le H).2 hSH
  exact ⟨D, hD, fun x hx => hle hx⟩

variable (σ : A →ₗ[ℚ] A) (hσmul : ∀ a b, σ (a * b) = σ b * σ a) (hσσ : ∀ a, σ (σ a) = a)
  (hσ1 : σ 1 = 1)

include hσmul hσ1 in
theorem σ_pow (a : A) (m : ℕ) : σ (a ^ m) = σ a ^ m := by
  induction m with
  | zero => simp [hσ1]
  | succ m ih => rw [pow_succ, hσmul, ih, ← pow_succ']

include hσmul hσ1 in
theorem pow_mul_σ_pow {a : A} {t : ℚ} (h : a * σ a = algebraMap ℚ A t) (m : ℕ) :
    a ^ m * σ (a ^ m) = algebraMap ℚ A (t ^ m) := by
  rw [σ_pow σ hσmul hσ1]
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * σ a ^ (m + 1) = a ^ m * (a * σ a) * σ a ^ m := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = algebraMap ℚ A t * (a ^ m * σ a ^ m) := by
          rw [h, ← Algebra.commutes, mul_assoc]
      _ = _ := by rw [ih, ← map_mul, pow_succ', mul_comm]

/-- If `N t^m` is a positive integer for every `m`, then `t ≥ 1`. -/
theorem one_le_of_forall_int {t : ℚ} (ht : 0 < t) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ m : ℕ, ∃ z : ℤ, (N : ℚ) * t ^ m = z) : 1 ≤ t := by
  by_contra hlt
  push Not at hlt
  have hN0' : (0 : ℚ) < N := by exact_mod_cast hN0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < 1 / N by positivity) hlt
  obtain ⟨z, hz⟩ := hN m
  have hpos : (0 : ℚ) < z := hz ▸ mul_pos hN0' (pow_pos ht m)
  have h1 : (1 : ℚ) ≤ z := by exact_mod_cast (show (0 : ℤ) < z by exact_mod_cast hpos)
  have : (N : ℚ) * t ^ m < 1 := by
    calc (N : ℚ) * t ^ m < N * (1 / N) := mul_lt_mul_of_pos_left hm hN0'
      _ = 1 := by field_simp
  linarith

variable (B : Basis ι ℚ A) (w : ι → ℚ) (hw : ∀ i, 0 < w i)
  (hnorm : ∀ (a : A) (s : ℚ), a * σ a = algebraMap ℚ A s → s = ∑ i, B.repr a i ^ 2 * w i)

/-- A common denominator for the weights. -/
theorem exists_den_weights : ∃ L : ℕ, 0 < L ∧ ∀ i, ∃ z : ℤ, (L : ℚ) * w i = z := by
  classical
  refine ⟨∏ i, (w i).den, Finset.prod_pos fun i _ => (w i).pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (w i).den) (Finset.mem_univ i)
  refine ⟨c * (w i).num, ?_⟩
  rw [hc, Nat.cast_mul, mul_comm ((w i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  push_cast; ring

include hnorm in
/-- The norms of elements of an order have a common denominator. -/
theorem exists_den_norm {O : Subring A} (hO : IsOrder O) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ O, ∀ s : ℚ, a * σ a = algebraMap ℚ A s → ∃ z : ℤ, (N : ℚ) * s = z := by
  classical
  obtain ⟨D, hD, hDO⟩ := exists_den B hO
  obtain ⟨L, hL, hLw⟩ := exists_den_weights w
  refine ⟨D ^ 2 * L, by positivity, fun a ha s hs => ?_⟩
  choose z hz using hDO a ha
  choose y hy using hLw
  refine ⟨∑ i, z i ^ 2 * y i, ?_⟩
  rw [hnorm a s hs, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hz i, ← hy i]; ring

/-- The "Clifford units" in the abstract setting: units of `O` whose norm is a scalar. -/
def units (O : Subring A) : Set A :=
  {x | ∃ hx : x ∈ O, IsUnit (⟨x, hx⟩ : O) ∧ ∃ s : ℚ, x * σ x = algebraMap ℚ A s}

include hσσ in
/-- A unit of `O` with scalar norm `s` has `s ≠ 0`, and its inverse `y ∈ O` has norm `s⁻¹`. -/
theorem inv_norm [Nontrivial A] {O : Subring A} {x : A} (hx : x ∈ units σ O) {s : ℚ}
    (hs : x * σ x = algebraMap ℚ A s) :
    s ≠ 0 ∧ ∃ y ∈ O, y * σ y = algebraMap ℚ A s⁻¹ := by
  obtain ⟨hxO, ⟨u, hu⟩, -⟩ := hx
  set y : A := (((u⁻¹ : Oˣ) : O) : A) with hy_def
  have hyO : y ∈ O := ((u⁻¹ : Oˣ) : O).2
  have hxy : x * y = 1 := by
    have := congrArg Subtype.val u.mul_inv; rw [hu] at this; exact this
  have hyx : y * x = 1 := by
    have := congrArg Subtype.val u.inv_mul; rw [hu] at this; exact this
  have hσx : σ x = s • y := by
    calc σ x = y * (x * σ x) := by rw [← mul_assoc, hyx, one_mul]
      _ = _ := by rw [hs, ← Algebra.commutes, ← Algebra.smul_def]
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : x = 0 := by rw [← hσσ x, hσx, zero_smul, map_zero]
    exact one_ne_zero (by rw [← hxy, this, zero_mul] : (0 : A) = 1).symm
  have hy : y = s⁻¹ • σ x := by rw [hσx, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  refine ⟨hs0, y, hyO, ?_⟩
  have hσy : σ y = s⁻¹ • x := by rw [hy, map_smul, hσσ]
  rw [hσy, mul_smul_comm, hy, smul_mul_assoc, hσx, smul_mul_assoc, hyx, smul_smul, smul_smul,
    Algebra.algebraMap_eq_smul_one]
  congr 1
  field_simp

include hσmul hσσ hσ1 hw hnorm in
/-- Abstract `lem:units-norm-1`. -/
theorem norm_eq_one [Nontrivial A] {O : Subring A} (hO : IsOrder O) {x : A}
    (hx : x ∈ units σ O) {s : ℚ} (hs : x * σ x = algebraMap ℚ A s) : s = 1 := by
  obtain ⟨hs0, y, hyO, hy⟩ := inv_norm σ hσσ hx hs
  obtain ⟨N, hN0, hN⟩ := exists_den_norm σ B w hnorm hO
  have hspos : 0 ≤ s := by
    rw [hnorm x s hs]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw i).le
  have hspos : 0 < s := lt_of_le_of_ne hspos (Ne.symm hs0)
  have h1 : 1 ≤ s := one_le_of_forall_int hspos hN0 fun m =>
    hN _ (O.pow_mem hx.1 m) _ (pow_mul_σ_pow σ hσmul hσ1 hs m)
  have h2 : 1 ≤ s⁻¹ := one_le_of_forall_int (inv_pos.2 hspos) hN0 fun m =>
    hN _ (O.pow_mem hyO m) _ (pow_mul_σ_pow σ hσmul hσ1 hy m)
  have : s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 hspos.le
    rwa [mul_inv_cancel₀ hs0, mul_one] at this
  linarith

include hσmul hσσ hσ1 hw hnorm in
/-- Abstract `prop:units-finite`: bounded integer coordinates. -/
theorem finite [Nontrivial A] [Finite ι] {O : Subring A} (hO : IsOrder O) :
    (units σ O).Finite := by
  classical
  obtain ⟨D, hD, hDO⟩ := exists_den B hO
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  let M : ι → ℤ := fun i => ⌈(D : ℚ) ^ 2 / w i⌉
  let T : Set (ι → ℤ) := Set.univ.pi fun i => Set.Icc (-M i) (M i)
  let g : (ι → ℤ) → A := fun z => ∑ i, ((z i : ℚ) / D) • B i
  have hT : T.Finite := Set.Finite.pi fun i => Set.finite_Icc _ _
  refine (hT.image g).subset ?_
  intro x hx
  obtain ⟨s, hs⟩ := hx.2.2
  have hs1 := norm_eq_one σ hσmul hσσ hσ1 B w hw hnorm hO hx hs
  have hsum : ∑ i, B.repr x i ^ 2 * w i = 1 := by rw [← hnorm x s hs, hs1]
  choose z hz using hDO x hx.1
  refine ⟨z, fun i _ => ?_, ?_⟩
  · have hle : B.repr x i ^ 2 * w i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun i => B.repr x i ^ 2 * w i)
        (fun j _ => mul_nonneg (sq_nonneg _) (hw j).le) (Finset.mem_univ i)
    have hz2 : ((z i : ℚ)) ^ 2 ≤ (D : ℚ) ^ 2 / w i := by
      rw [le_div_iff₀ (hw i), ← hz i]
      nlinarith [sq_nonneg (D : ℚ)]
    have habs : ((|z i| : ℤ) : ℚ) ≤ (z i : ℚ) ^ 2 := by
      have := Int.natAbs_le_self_sq (z i)
      rw [Int.natCast_natAbs] at this
      exact_mod_cast this
    have : |z i| ≤ M i := by
      have h := (habs.trans hz2).trans (Int.le_ceil _)
      exact_mod_cast h
    exact abs_le.1 this
  · show ∑ i, ((z i : ℚ) / D) • B i = x
    conv_rhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hz i, mul_div_cancel_left₀ _ hD'.ne']

end Core

/-! ### The `CliffAuto.Clifford` framework: `Clf (wSumSq d) = (-d_1,…,-d_n / ℚ)` -/

section CliffordFramework

open CliffAuto.Clifford

variable {n : ℕ} (d : Fin n → ℚ)

/-- The Clifford units `O^× = U(O) ∩ Clf^×` of a subring `O` (G2 E49 / L1505, S03-13). -/
def cliffordUnits (O : Subring (Clf (wSumSq d))) : Set (Clf (wSumSq d)) :=
  {x | ∃ hx : x ∈ O, IsUnit (⟨x, hx⟩ : O) ∧ x ∈ cliffordGroup (wSumSq d)}

/-- The coordinate formula of `norms_over_q` for every `a` with `a ā ∈ ℚ`. -/
theorem hnorm_wSumSq (a : Clf (wSumSq d)) (s : ℚ)
    (h : a * bar (wSumSq d) a = algebraMap ℚ (Clf (wSumSq d)) s) :
    s = ∑ S, (clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin n))).repr a S ^ 2 * ∏ i ∈ S, d i := by
  rw [nrd_eq_sum_of_isScalar two_ne_zero (isOrthoBasis_wSumSq d) h]
  simp only [wSumSq_basisFun]

instance nontrivial_wSumSq : Nontrivial (Clf (wSumSq d)) :=
  (algebraMap_injective_of_basis (wSumSq d) (Pi.basisFun ℚ (Fin n))).nontrivial

theorem mem_units_of_cliffordUnits {O : Subring (Clf (wSumSq d))} {x : Clf (wSumSq d)}
    (hx : x ∈ cliffordUnits d O) : x ∈ units (bar (wSumSq d)) O := by
  obtain ⟨hxO, hu, hg⟩ := hx
  obtain ⟨⟨r, hr⟩, -⟩ := (Submonoid.mem_inf.1 hg).1
  exact ⟨hxO, hu, r, hr⟩

/-- `lem:units-norm-1` (auto tex L2975-2979):
"Let `O` be an order in `(-d_1,…,-d_n / ℚ)`. Let `x ∈ O^×`. Then `nrd(x) = 1`."

Formalized as: for `d_i > 0` rational, `O` an order (`IsOrder`: a subring, finitely generated
as a `ℤ`-module, generating the algebra over `ℚ`, L2290), and `x` a Clifford unit
(`x ∈ U(O) ∩ Clf^×`), `nrd(x) = x x̄ = 1`.

Divergences:
* Added `0 < d_i`. The manuscript's proof uses it (`|x|² ≥ 0` in `CC_{n+1}`), and the lemma is
  false without it: for `d = (-1,-1)` the algebra is `M_2(ℚ)`, and `diag(1,-1) ∈ M_2(ℤ)^×` has
  `nrd = det = -1` (the quaternion Clifford group is the whole unit group).
* `O^×` is `U(O) ∩ Clf^×` (G2 E49 / L1505).
* `d_i ∈ ℚ` (positive integers are a special case); indices are `Fin n`.
* Different proof: bounded denominators of `x^{±m}` instead of the algebra norm
  (see the module docstring). Only `x x̄ ∈ ℚ` is used, not the `Vec` condition. -/
theorem units_norm_one (hd : ∀ i, 0 < d i) {O : Subring (Clf (wSumSq d))} (hO : IsOrder O)
    {x : Clf (wSumSq d)} (hx : x ∈ cliffordUnits d O) : nrd (wSumSq d) x = 1 := by
  have hxu := mem_units_of_cliffordUnits d hx
  obtain ⟨-, -, s, hs⟩ := id hxu
  have := norm_eq_one (bar (wSumSq d)) (bar_mul _) (bar_bar _) (bar_one _)
    (clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin n))) (fun S => ∏ i ∈ S, d i)
    (fun _ => Finset.prod_pos fun i _ => hd i) (hnorm_wSumSq d) hO hxu hs
  rw [nrd, hs, this, map_one]

/-- `prop:units-finite` (auto tex L2995-3000):
"Let `d_1, …, d_n` be positive integers. Then the group of Clifford units `O^×` of any order in
`(-d_1,…,-d_n / ℚ)` is finite."

Divergences: `d_i` positive rationals (integers are a special case); `O^×` is
`U(O) ∩ Clf^×`; the proof bounds the integer coordinates `D · x_S` (with `D` a common
denominator of `O` in the basis `γ_S`) using `∑ x_S² ∏_{i∈S} d_i = 1`, instead of the
discrete/compact argument in `CC_{n+1}`. -/
theorem units_finite (hd : ∀ i, 0 < d i) {O : Subring (Clf (wSumSq d))} (hO : IsOrder O) :
    (cliffordUnits d O).Finite :=
  (finite (bar (wSumSq d)) (bar_mul _) (bar_bar _) (bar_one _)
    (clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin n))) (fun S => ∏ i ∈ S, d i)
    (fun _ => Finset.prod_pos fun i _ => hd i) (hnorm_wSumSq d) hO).subset
    fun _ hx => mem_units_of_cliffordUnits d hx

end CliffordFramework

/-! ### The `CliffAuto.Orders.Clifford` framework: `CliffordAlgebra (mathlibForm d)` -/

section OrdersFramework

open CliffordAlgebra

variable {k : ℕ} (d : Fin k → ℚ)

/-- `mathlibForm d = weightedSumSquares (-d)` equals `-(wSumSq d)`. -/
def isoForm : (Clifford.mathlibForm d).IsometryEquiv (-(Clifford.wSumSq d)) where
  toLinearEquiv := LinearEquiv.refl ℚ _
  map_app' v := by
    simp [Clifford.mathlibForm, Clifford.wSumSq, QuadraticMap.weightedSumSquares_apply,
      Finset.sum_neg_distrib]

/-- The algebra isomorphism `CliffordAlgebra (mathlibForm d) ≃ Clf (wSumSq d)`. -/
noncomputable def clfEquiv :
    Clifford.Clf d ≃ₐ[ℚ] CliffAuto.Clifford.Clf (Clifford.wSumSq d) :=
  equivOfIsometry (isoForm d)

theorem clfEquiv_ι (v : Fin k → ℚ) :
    clfEquiv d (ι _ v) = ι _ v := by
  show map (isoForm d).toIsometry (ι _ v) = _
  rw [map_apply_ι]; rfl

theorem clfEquiv_involute (x : Clifford.Clf d) :
    clfEquiv d (involute x) = involute (clfEquiv d x) := by
  have : ((clfEquiv d).toAlgHom.comp involute) = (involute.comp (clfEquiv d).toAlgHom) := by
    ext v
    simp [clfEquiv_ι]
  exact AlgHom.congr_fun this x

theorem clfEquiv_reverse (x : Clifford.Clf d) :
    clfEquiv d (reverse x) = reverse (clfEquiv d x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [clfEquiv_ι]
  | mul a b ha hb => simp [reverse.map_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem clfEquiv_bar (x : Clifford.Clf d) :
    clfEquiv d (Clifford.bar x) = CliffAuto.Clifford.bar _ (clfEquiv d x) := by
  rw [Clifford.bar, clfEquiv_reverse, clfEquiv_involute, CliffAuto.Clifford.bar_apply,
    reverse_involute]

/-- Clifford conjugation of `CliffAuto.Orders.Clifford` as a linear map. -/
noncomputable def barL : Clifford.Clf d →ₗ[ℚ] Clifford.Clf d :=
  reverse ∘ₗ (involute : Clifford.Clf d →ₐ[ℚ] Clifford.Clf d).toLinearMap

theorem barL_apply (x : Clifford.Clf d) : barL d x = Clifford.bar x := rfl

/-- The basis `γ_S` transported to `CliffordAlgebra (mathlibForm d)`. -/
noncomputable def basisO : Basis (Finset (Fin k)) ℚ (Clifford.Clf d) :=
  (CliffAuto.Clifford.clfBasis (Clifford.wSumSq d) (Pi.basisFun ℚ (Fin k))).map
    (clfEquiv d).symm.toLinearEquiv

theorem hnorm_O (a : Clifford.Clf d) (s : ℚ)
    (h : a * barL d a = algebraMap ℚ (Clifford.Clf d) s) :
    s = ∑ S, (basisO d).repr a S ^ 2 * ∏ i ∈ S, d i := by
  have h' : clfEquiv d a * CliffAuto.Clifford.bar _ (clfEquiv d a) =
      algebraMap ℚ _ s := by
    rw [← clfEquiv_bar, ← barL_apply, ← map_mul, h, AlgEquiv.commutes]
  rw [hnorm_wSumSq d _ s h']
  rfl

instance nontrivial_O : Nontrivial (Clifford.Clf d) :=
  (clfEquiv d).symm.injective.nontrivial

theorem barL_mul (a b : Clifford.Clf d) : barL d (a * b) = barL d b * barL d a := by
  simp [barL, reverse.map_mul]

theorem barL_barL (a : Clifford.Clf d) : barL d (barL d a) = a := by
  simp [barL, reverse_involute]

theorem barL_one : barL d 1 = 1 := by simp [barL]

theorem mem_units_of_cliffordUnits' {O : Subring (Clifford.Clf d)} {x : Clifford.Clf d}
    (hx : x ∈ Clifford.cliffordUnits O) : x ∈ units (barL d) O := by
  obtain ⟨hxO, hu, ⟨⟨r, hr⟩, -⟩, -⟩ := hx
  exact ⟨hxO, hu, r, hr.symm⟩

/-- `lem:units-norm-1` (auto tex L2975-2979), with exactly the type of the `sorry`-ed
`CliffAuto.Orders.Clifford.cliffordUnits_norm_eq_one`. Divergences as at `units_norm_one`
(added `d_i > 0`; `O^× = U(O) ∩ Clf^×`; `d_i ∈ ℚ`; `nrd(x) = 1` stated as `x x̄ = 1`). -/
theorem cliffordUnits_norm_eq_one' {d : Fin k → ℚ} (hd : ∀ j, 0 < d j)
    {O : Subring (Clifford.Clf d)} (hO : IsOrder O) {x : Clifford.Clf d}
    (hx : x ∈ Clifford.cliffordUnits O) : x * Clifford.bar x = 1 := by
  have hxu := mem_units_of_cliffordUnits' d hx
  obtain ⟨-, -, s, hs⟩ := id hxu
  have := norm_eq_one (barL d) (barL_mul d) (barL_barL d) (barL_one d) (basisO d)
    (fun S => ∏ i ∈ S, d i) (fun _ => Finset.prod_pos fun i _ => hd i) (hnorm_O d) hO hxu hs
  rw [← barL_apply, hs, this, map_one]

/-- `prop:units-finite` (auto tex L2995-3000), with exactly the type of the `sorry`-ed
`CliffAuto.Orders.Clifford.cliffordUnits_finite`. Divergences as at `units_finite`. -/
theorem cliffordUnits_finite' {d : Fin k → ℚ} (hd : ∀ j, 0 < d j)
    {O : Subring (Clifford.Clf d)} (hO : IsOrder O) : (Clifford.cliffordUnits O).Finite :=
  (finite (barL d) (barL_mul d) (barL_barL d) (barL_one d) (basisO d)
    (fun S => ∏ i ∈ S, d i) (fun _ => Finset.prod_pos fun i _ => hd i) (hnorm_O d) hO).subset
    fun _ hx => mem_units_of_cliffordUnits' d hx

end OrdersFramework

end CliffAuto.Orders.Units
