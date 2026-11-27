import CliffAuto.Representability.GroupSchemes
import CliffAuto.Clifford.SameNorms
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Introduction theorems `thm:representability-main` and `thm:mcinroy-correction`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorems at
lines 780 (`thm:representability-main`) and 789 (`thm:mcinroy-correction`). Both restate body
results; they are derived here from the proved body theorems:

* `thm_representability_main` from `thm:group-schemes` (`GroupSchemes.lean`: `clfIso`,
  `sl2GrpIso`, `specRepresentableBy`, `sl2GroupScheme`, as in `thm_group_schemes` and
  `thm_group_schemes_on_schemes`);
* `thm_mcinroy_correction` from `thm:mcinroy` (`McInroy.lean`: `mcinroyIso`, `thm_mcinroy`) and
  `thm_mcinroy_representable` (`GroupSchemes.lean`), plus the real computations proved here:
  `bigQ_equivalent_stdQ` and `bigQ_signature` (the signature of `Q_ℝ`, via Mathlib's
  Sylvester law `sigPos_of_equiv_weightedSumSquares`), `real_points` (the chain of real points),
  and `bigQ_degenerate` (polar-degeneracy of `Q` at the primes dividing `2 d_1 ⋯ d_{n-1}`).

Conventions: `q = q_ℤ` is the form `x ↦ xᵀ M x` of an integer matrix `M` on `ℤ^m`, `m = n - 1`
(`qR`; every quadratic form over `ℤ` arises, `exists_matrix_qR`), with base changes `q_R`. The
paper's `Clf(q)` is Mathlib's `CliffordAlgebra (-q)` (`Clf`), and the paper's `Clf(Q)` for
`Q = x^2 - yz + q` is `CliffordAlgebra (glgQ q)` with `glgQ q = -Q` (`bigQ M R = -(glgQ (q_R))`
is the paper's `Q_R`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Intro

open CategoryTheory Opposite CliffordAlgebra CliffordAlgebra.EquivEven AlgebraicGeometry
open CliffAuto.Clifford CliffAuto.Representability

universe u

noncomputable section

/-! ## The paper's form `Q = x^2 - yz + q` -/

section BigForm

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The paper's form `Q_R = x^2 - yz + q_R` on `W_Q = (R^m × (R × R)) × R`. In Mathlib's
convention it is `-(glgQ (q_R))`, and `CliffordAlgebra (glgQ (q_R))` is the paper's `Clf(Q_R)`. -/
abbrev bigQ (R : Type*) [CommRing R] : QuadraticForm R (((Fin m → R) × (R × R)) × R) :=
  -(glgQ (qR M R))

theorem bigQ_apply (R : Type*) [CommRing R] (v : ((Fin m → R) × (R × R)) × R) :
    bigQ M R v = v.2 ^ 2 - v.1.2.1 * v.1.2.2 + qR M R v.1.1 := by
  simp only [bigQ, glgQ, neg_apply, Q'_apply, bott1Form_apply]
  ring

/-- `Q` is a `ℤ`-form: `Q_R` is the base change of `Q_ℤ` along `ℤ → R`. -/
theorem bigQ_baseChange (R : Type*) [CommRing R] (v : ((Fin m → ℤ) × (ℤ × ℤ)) × ℤ) :
    bigQ M R (gQ (Int.castRingHom R) v) = (bigQ M ℤ v : R) := by
  have := hgQ M (Int.castRingHom R) v
  simp only [bigQ, neg_apply, this, eq_intCast, Int.cast_neg]

end BigForm

/-! ## Real forms -/

section Real

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The weights `(-1, 1, …, 1)` of the real form of signature `(1, n+1)`, `n + 2 = m + 3`. -/
def sigW (m : ℕ) : Fin (m + 3) → ℝ := Matrix.vecCons (-1) (fun _ => 1)

/-- The standard real form `-t_0^2 + t_1^2 + ⋯ + t_{n+1}^2` of signature `(1, n+1)`. -/
abbrev stdQ (m : ℕ) : QuadraticForm ℝ (Fin (m + 3) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (sigW m)

/-- A positive definite real form `q_ℝ` on `ℝ^m` is isometric to `y_1^2 + ⋯ + y_m^2`. -/
theorem qR_isometry_sumSq (hpos : (qR M ℝ).PosDef) :
    Nonempty ((qR M ℝ).IsometryEquiv (sumSq (Fin m))) := by
  obtain ⟨w, hw, ⟨e⟩⟩ := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared (qR M ℝ)
  have h1 : ∀ i, w i = 1 := by
    intro i
    have hne : e.symm (Pi.single i 1) ≠ 0 := by
      intro h
      have := congrArg e h
      simp at this
    have := hpos _ hne
    rw [e.symm.map_app] at this
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply] at this
    rcases hw i with h | h | h <;> [linarith; linarith; exact h]
  have hk : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  let L : (Fin (Module.finrank ℝ (Fin m → ℝ)) → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr hk).symm
  refine ⟨e.trans ⟨L, fun x => ?_⟩⟩
  simp only [L, QuadraticMap.weightedSumSquares_apply, h1, smul_eq_mul, one_mul]
  exact Equiv.sum_comp (finCongr hk).symm (fun i => x i * x i)

/-- An isometry `q₁ ≅ q₂` induces an isometry of the big forms `glgQ q₁ ≅ glgQ q₂`. -/
def glgQIsometry {R : Type*} [CommRing R] {W W' : Type*} [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] {q₁ : QuadraticForm R W} {q₂ : QuadraticForm R W'}
    (e : q₁.IsometryEquiv q₂) : (glgQ q₁).IsometryEquiv (glgQ q₂) where
  toLinearEquiv := (e.toLinearEquiv.prodCongr (LinearEquiv.refl R (R × R))).prodCongr
    (LinearEquiv.refl R R)
  map_app' v := by
    obtain ⟨⟨w, y, z⟩, x⟩ := v
    have := e.map_app w
    simp only [glgQ, Q'_apply, neg_apply, bott1Form_apply]
    change -(q₂ (e w) - y * z) - x * x = _
    rw [this]

/-- The linear coordinates `((w, (y, z)), x) ↦ ((y+z)/2, (y-z)/2, x, w)`. -/
def stdCoords (m : ℕ) : (((Fin m → ℝ) × (ℝ × ℝ)) × ℝ) ≃ₗ[ℝ] (Fin (m + 3) → ℝ) where
  toFun v := Matrix.vecCons ((v.1.2.1 + v.1.2.2) / 2)
    (Matrix.vecCons ((v.1.2.1 - v.1.2.2) / 2) (Matrix.vecCons v.2 v.1.1))
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; ring
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; ring
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' r v := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; ring
    refine Fin.cases ?_ (fun i => ?_) i
    · simp; ring
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  invFun c := ((fun i => c i.succ.succ.succ, (c 0 + c (Fin.succ 0), c 0 - c (Fin.succ 0))),
    c (Fin.succ (Fin.succ 0)))
  left_inv v := by
    obtain ⟨⟨w, y, z⟩, x⟩ := v
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;> simp <;> ring
  right_inv c := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- `x^2 - yz + (y_1^2 + ⋯ + y_m^2) ≅ -t_0^2 + t_1^2 + ⋯ + t_{m+2}^2` over `ℝ`, in Mathlib's sign
convention: `glgQ (sumSq) ≅ -(stdQ)`. -/
def glgQSumSqIsometry (m : ℕ) : (glgQ (sumSq (Fin m))).IsometryEquiv (-(stdQ m)) where
  toLinearEquiv := stdCoords m
  map_app' v := by
    obtain ⟨⟨w, y, z⟩, x⟩ := v
    simp only [glgQ, Q'_apply, neg_apply, bott1Form_apply, QuadraticMap.weightedSumSquares_apply,
      stdQ, sigW, Fin.sum_univ_succ, smul_eq_mul]
    simp [stdCoords]
    ring

/-- `Q_ℝ ≅ -t_0^2 + t_1^2 + ⋯ + t_{n+1}^2` for positive definite `q_ℝ`. -/
theorem bigQ_equivalent_stdQ (hpos : (qR M ℝ).PosDef) :
    QuadraticMap.Equivalent (bigQ M ℝ) (stdQ m) := by
  obtain ⟨e⟩ := qR_isometry_sumSq M hpos
  let E := (glgQIsometry e).trans (glgQSumSqIsometry m)
  exact ⟨⟨E.toLinearEquiv, fun v => by
    have := E.map_app v
    change stdQ m (E v) = -(glgQ (qR M ℝ)) v
    rw [← this, neg_apply, neg_neg]⟩⟩

theorem sigW_pos_set (m : ℕ) : {i | 0 < sigW m i} = Set.range Fin.succ := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [sigW]

theorem sigW_neg_set (m : ℕ) : {i | sigW m i < 0} = {0} := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [sigW, Fin.succ_ne_zero]

/-- `Q_ℝ` has signature `(1, n+1)`: `n+1 = m+2` positive and `1` negative square. -/
theorem bigQ_signature (hpos : (qR M ℝ).PosDef) :
    sigPos (bigQ M ℝ) = m + 2 ∧ sigNeg (bigQ M ℝ) = 1 := by
  have h := bigQ_equivalent_stdQ M hpos
  refine ⟨?_, ?_⟩
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h, sigW_pos_set,
      Set.ncard_range_of_injective (Fin.succ_injective _), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares h, sigW_neg_set, Set.ncard_singleton]

end Real

/-! ## Spin groups along isometries -/

section SpinIso

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  {Q₁ : QuadraticForm ℝ V} {Q₂ : QuadraticForm ℝ V'}

/-- The ring isomorphism `CliffordAlgebra Q₁ → CliffordAlgebra Q₂` of an isometry. -/
def isoMap (e : Q₁.IsometryEquiv Q₂) : CliffordAlgebra Q₁ →+* CliffordAlgebra Q₂ :=
  cliffMap (RingHom.id ℝ) Q₁ Q₂ e.toLinearEquiv.toLinearMap (fun v => e.map_app v)

theorem isoMap_symm_apply (e : Q₁.IsometryEquiv Q₂) (x : CliffordAlgebra Q₁) :
    isoMap e.symm (isoMap e x) = x := by
  have := cliff_ringHom_ext (F := (isoMap e.symm).comp (isoMap e)) (G := RingHom.id _)
    (fun r => by simp [isoMap, cliffMap_algebraMap])
    (fun v => by
      simp only [RingHom.comp_apply, isoMap, cliffMap_ι, RingHom.id_apply]
      congr 1
      exact e.symm_apply_apply v)
  exact congrArg (fun F => F x) this

theorem isoMap_apply_symm (e : Q₁.IsometryEquiv Q₂) (x : CliffordAlgebra Q₂) :
    isoMap e (isoMap e.symm x) = x := by
  have := cliff_ringHom_ext (F := (isoMap e).comp (isoMap e.symm)) (G := RingHom.id _)
    (fun r => by simp [isoMap, cliffMap_algebraMap])
    (fun v => by
      simp only [RingHom.comp_apply, isoMap, cliffMap_ι, RingHom.id_apply]
      congr 1
      exact e.apply_symm_apply v)
  exact congrArg (fun F => F x) this

theorem isoMap_mem_spin (e : Q₁.IsometryEquiv Q₂) {a : CliffordAlgebra Q₁}
    (ha : a ∈ glgSpin Q₁) : isoMap e a ∈ glgSpin Q₂ := by
  refine cliffMap_mem_spin _ _ ?_ ha
  rw [show Set.range (⇑(e.toLinearEquiv : V →ₗ[ℝ] V')) = Set.univ from
    e.toLinearEquiv.surjective.range_eq, Submodule.span_univ]

/-- An isometry `Q₁ ≅ Q₂` induces an isomorphism of the Spin groups (as monoids carried by
`glgSpin`). -/
def spinEquiv (e : Q₁.IsometryEquiv Q₂) (S₁ : Submonoid (CliffordAlgebra Q₁))
    (h₁ : (S₁ : Set _) = glgSpin Q₁) (S₂ : Submonoid (CliffordAlgebra Q₂))
    (h₂ : (S₂ : Set _) = glgSpin Q₂) : S₁ ≃* S₂ where
  toFun a := ⟨isoMap e a, by
    rw [← SetLike.mem_coe, h₂]; exact isoMap_mem_spin e (h₁ ▸ a.2)⟩
  invFun a := ⟨isoMap e.symm a, by
    rw [← SetLike.mem_coe, h₁]; exact isoMap_mem_spin e.symm (h₂ ▸ a.2)⟩
  left_inv a := Subtype.ext (isoMap_symm_apply e a)
  right_inv a := Subtype.ext (isoMap_apply_symm e a)
  map_mul' a b := Subtype.ext (by
    simp only [Submonoid.coe_mul]; exact map_mul (isoMap e) (a : CliffordAlgebra Q₁) b)

end SpinIso

section Spin1n

/-- `Spin_{1,n+1}(ℝ)`: the Spin group (`defn:spin`) of the standard real form
`-t_0^2 + t_1^2 + ⋯ + t_{n+1}^2` of signature `(1, n+1)` (paper's `Clf(stdQ)` is Mathlib's
`CliffordAlgebra (-(stdQ))`). Its carrier is `glgSpin (-(stdQ m))` (`spin1n_coe`); the monoid
structure is transported from `Spin(x^2 - yz + y_1^2 + ⋯ + y_m^2)`. -/
def spin1n (m : ℕ) : Submonoid (CliffordAlgebra (-(stdQ m))) :=
  (glgSpinSubmonoid (sumSq (Fin m))).map (isoMap (glgQSumSqIsometry m))

theorem spin1n_coe (m : ℕ) : (spin1n m : Set (CliffordAlgebra (-(stdQ m)))) =
    glgSpin (-(stdQ m)) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact isoMap_mem_spin _ hb
  · intro ha
    refine ⟨isoMap (glgQSumSqIsometry m).symm a, isoMap_mem_spin _ ha, ?_⟩
    exact isoMap_apply_symm (glgQSumSqIsometry m) a

end Spin1n

/-! ## Degeneracy of `Q` at the primes dividing `2 d_1 ⋯ d_{n-1}` -/

section Degenerate

variable {m : ℕ}

theorem qR_diagonal_apply (d : Fin m → ℤ) (R : Type*) [CommRing R] (x : Fin m → R) :
    qR (Matrix.diagonal d) R x = ∑ i, (d i : R) * x i ^ 2 := by
  rw [qR_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp only [Matrix.diagonal_apply_eq]
  ring

/-- For diagonal `q = d_1 y_1^2 + ⋯ + d_{n-1} y_{n-1}^2` and a prime `p ∣ 2 d_1 ⋯ d_{n-1}`, the
reduction `Q_{𝔽_p}` of `Q = x^2 - yz + q` is polar-degenerate: its polar bilinear form has a nonzero
radical vector. -/
theorem bigQ_degenerate (d : Fin m → ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hdvd : (p : ℤ) ∣ 2 * ∏ i, d i) :
    ∃ v : ((Fin m → ZMod p) × (ZMod p × ZMod p)) × ZMod p, v ≠ 0 ∧
      ∀ w, QuadraticMap.polar (bigQ (Matrix.diagonal d) (ZMod p)) v w = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hpZ.dvd_or_dvd hdvd with h2 | hd
  · have h2' : (2 : ZMod p) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).2 h2
      simpa using this
    refine ⟨((0, (0, 0)), 1), by simp [Prod.ext_iff], fun w => ?_⟩
    rw [QuadraticMap.polar, bigQ_apply, bigQ_apply, bigQ_apply]
    simp [qR_diagonal_apply]
    linear_combination w.2 * h2'
  · obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpZ _).1 hd
    have hi' : ((d i : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hi
    refine ⟨((Pi.single i 1, (0, 0)), 0), ?_, fun w => ?_⟩
    · intro h
      have := congrFun (congrArg (fun v => v.1.1) h) i
      simp at this
    · rw [QuadraticMap.polar, bigQ_apply, bigQ_apply, bigQ_apply]
      simp only [qR_diagonal_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      set s : Fin m → ZMod p := Pi.single i 1
      have key : ∑ x, ((d x : ℤ) : ZMod p) * (s x + w.1.1 x) ^ 2 =
          ∑ x, ((d x : ℤ) : ZMod p) * s x ^ 2 + ∑ x, ((d x : ℤ) : ZMod p) * w.1.1 x ^ 2 +
            ∑ x, 2 * ((d x : ℤ) : ZMod p) * s x * w.1.1 x := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have key2 : ∑ x, 2 * ((d x : ℤ) : ZMod p) * s x * w.1.1 x =
          2 * ((d i : ℤ) : ZMod p) * w.1.1 i := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [s, hj]) (by simp)]
        simp [s]
      rw [key, key2, hi']
      ring

end Degenerate

/-! ## Real points -/

section RealPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The chain `SL_2(CC_n) ≅ SL_2(Clf_q)(ℝ) ≅ Spin_Q(ℝ) ≅ Spin_{1,n+1}(ℝ)` of group
isomorphisms, for positive definite `q`. Here `CC_n = Clf(ℝ^{n-1}, y_1^2 + ⋯ + y_{n-1}^2)`
(`sumSq (Fin m)`, `m = n - 1`), `SL_2(Clf_q)(ℝ) = SL_2(Clf(q_ℝ))`, `Spin_Q(ℝ) = Spin(Q_ℝ)`. The
middle isomorphism is the component at `ℝ` of `mcinroyIso` (`glgSL2EquivSpin`). -/
theorem real_points (hpos : (qR M ℝ).PosDef) :
    Nonempty (glgSL2Subgroup (sumSq (Fin m)) ≃* glgSL2Subgroup (qR M ℝ)) ∧
    Nonempty (glgSL2Subgroup (qR M ℝ) ≃* glgSpinSubmonoid (qR M ℝ)) ∧
    Nonempty (glgSpinSubmonoid (qR M ℝ) ≃* spin1n m) := by
  obtain ⟨e⟩ := qR_isometry_sumSq M hpos
  let spinA : glgSpinSubmonoid (qR M ℝ) ≃* glgSpinSubmonoid (sumSq (Fin m)) :=
    spinEquiv (glgQIsometry e) _ rfl _ rfl
  refine ⟨⟨((glgSL2EquivSpin (sumSq (Fin m))).trans spinA.symm).trans
      (glgSL2EquivSpin (qR M ℝ)).symm⟩, ⟨glgSL2EquivSpin (qR M ℝ)⟩,
    ⟨spinA.trans (spinEquiv (glgQSumSqIsometry m) _ rfl (spin1n m) (spin1n_coe m))⟩⟩

end RealPoints

/-! ## The introduction theorems -/

section Main

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- **`thm:representability-main`** (auto tex, theorem at line 780).

> Let `q` be an integral positive definite quadratic form.
> 1. There exists a `ℤ`-ring scheme `Clf_q` such that for every commutative ring `R` we have
>    `Clf_q(R) = Clf(q_R)`, where `q_R` is the quadratic form base changed to `R`.
> 2. There exists a `ℤ`-group scheme `SL_2(Clf_q)` such that for every commutative ring `R` we
>    have `SL_2(Clf_q)(R) = SL_2(Clf(q_R))`.

Formalized as: (1) the functor `Clf_q = (CFq M).clfFunctor` on commutative rings has value
`Clf(q_R)` at `R` (definitionally), and it is represented by an affine scheme `Spec A`, both on
affine test schemes (`Hom(A, R) ≅ Clf(q_R)`, naturally) and on all schemes
(`X ↦ Clf_q(Γ(X, 𝒪_X))`); (2) the same for the group functor `SL_2(Clf_q) = sl2GrpFunctor M`
(`def:gl2`, a group by `lem:gl-is-group`), and `Spec A` carries a group-object structure in
`Scheme` (`sl2GroupScheme`, obtained from the represented group functor by
`GrpObj.ofRepresentableBy`, so its group law on points is that of `SL_2(Clf(q_R))`).

Divergences:
1. "Integral" is read as "given by an integer matrix" and "positive definite" as positive
   definiteness of the real form `q_ℝ` (`(qR M ℝ).PosDef`). The hypothesis is not used: the body
   theorem `thm:group-schemes` holds for every quadratic form over `ℤ`.
2. "Ring scheme" is stated as representability of the ring-valued functor `R ↦ Clf(q_R)` (the
   ring structure of the representing scheme then comes from Yoneda, as in
   `thm_group_schemes`, divergence 2); no ring-object structure on `Spec A` is constructed.
3. Schemes are affine; the paper's `\S weil-restriction` route (`representability`,
   `Main.lean`) is not used, the body proof in `GroupSchemes.lean` works in coordinates. -/
theorem thm_representability_main (_hpos : (qR M ℝ).PosDef) :
    ((∀ R : CommRingCat.{u}, (CFq.{u} M).clfFunctor.obj R = RingCat.of (Clf (qR M R))) ∧
      ∃ A : CommRingCat.{u},
        Nonempty (coyoneda.obj (op A) ≅ (CFq.{u} M).clfFunctor ⋙ forget RingCat) ∧
        Nonempty ((Scheme.Γ ⋙ (CFq.{u} M).clfFunctor ⋙ forget RingCat).RepresentableBy
          (Spec A))) ∧
    ((∀ R : CommRingCat.{u},
        (sl2GrpFunctor.{u} M).obj R = GrpCat.of (glgSL2Subgroup (qR M R))) ∧
      ∃ A : CommRingCat.{u},
        Nonempty (coyoneda.obj (op A) ≅ sl2GrpFunctor.{u} M ⋙ forget GrpCat) ∧
        Nonempty ((Scheme.Γ ⋙ sl2GrpFunctor.{u} M ⋙ forget GrpCat).RepresentableBy (Spec A)) ∧
        Nonempty (GrpObj (Spec A))) :=
  ⟨⟨fun _ => rfl, _, ⟨(CFq M).clfIso⟩, ⟨specRepresentableBy _ _ (CFq M).clfIso⟩⟩,
    ⟨fun _ => rfl, _, ⟨sl2GrpIso M⟩, ⟨specRepresentableBy _ _ (sl2GrpIso M)⟩,
      ⟨sl2GroupScheme M⟩⟩⟩

/-- **`thm:mcinroy-correction`** (auto tex, theorem at line 789).

> For every positive definite integral quadratic `(n-1)`-form `q` there exists an `n+2`-form `Q`,
> which is a `ℤ`-form of the real quadratic form of signature `(1,n+1)`, such that
> `SL_2(Clf_q) ≅ Spin_Q` as `ℤ`-group schemes. Here `Spin_Q` is the group functor of
> Definition `defn:spin`; at the primes dividing `2d_1⋯d_{n-1}` the form `Q` is degenerate, and
> there `Spin_Q` is not the spin group of a non-degenerate quadratic space in the sense of
> [Conrad2014, Appendix C]. In particular, we have
> `SL_2(CC_n) ≅ SL_2(Clf_q)(ℝ) ≅ Spin_Q(ℝ) ≅ Spin_{1,n+1}(ℝ)`.

The form is the one of the body theorem `thm:mcinroy`, `Q = x^2 - yz + q` on
`W_Q = (ℤ^m × (ℤ × ℤ)) × ℤ`, `m = n - 1` (`bigQ M`). Conjuncts:
* `W_Q` has rank `m + 3 = n + 2`, and `Q_ℝ` is the base change of `Q_ℤ` (`Q` is a `ℤ`-form);
* `Q_ℝ ≅ -t_0^2 + t_1^2 + ⋯ + t_{n+1}^2` (`stdQ m`), and by Sylvester's law its signature is
  `sigPos = n + 1`, `sigNeg = 1`;
* the natural isomorphism `mcinroyIso M : SL_2(Clf_q) ≅ Spin_Q` of group functors on commutative
  rings (`Spin_Q(R) = Spin(Q_R)` of `defn:spin`, `glgSpinSubmonoid`), and the induced
  isomorphism `Spec φ` of the representing affine schemes over `ℤ`, compatible with `ψ_R` on
  points (`thm_mcinroy_representable`);
* the real points: `SL_2(CC_n) ≅ SL_2(Clf(q_ℝ))`, `SL_2(Clf(q_ℝ)) ≅ Spin(Q_ℝ)` (the component
  `ψ_ℝ` of `mcinroyIso`), `Spin(Q_ℝ) ≅ Spin_{1,n+1}(ℝ)` (`spin1n m`), as groups.

The polar-degeneracy clause is `bigQ_degenerate` (stated separately, for diagonal `q`).

Divergences:
1. **Not formalized (PARTIAL):** "there `Spin_Q` is not the spin group of a non-degenerate
   quadratic space in the sense of [Conrad2014, Appendix C]". Conrad's notion (including the
   half-discriminant at `2` for odd rank) is not available in Mathlib.
2. The degeneracy clause names `d_1, …, d_{n-1}`, which the theorem does not define; it is
   formalized for diagonal `q = d_1 y_1^2 + ⋯ + d_{n-1} y_{n-1}^2` (the case of
   `thm:arithmeticity-main`), with "degenerate" read as polar-degenerate: the polar bilinear form of `Q_{𝔽_p}`
   has a nonzero radical vector (`bigQ_degenerate`). For the Knus/EKM notion (Mathlib `QuadraticMap.Nondegenerate`) see `Representability/McInroyNondegenerate.lean`. At `p = 2` this is weaker than Conrad's
   notion of degeneracy for odd rank.
3. "Positive definite integral" as in `thm_representability_main`, divergence 1. The existential
   "there exists `Q`" is witnessed by the explicit `Q = x^2 - yz + q`.
4. Signature `(1, n+1)` is read as one negative and `n+1` positive squares for the paper's `Q`
   (`x^2 - yz + q` with `q` positive definite); in Mathlib's sign convention `glgQ = -Q` the
   signs are reversed.
5. `Spin_{1,n+1}(ℝ)` is read as `Spin` of `defn:spin` for the standard form `stdQ m` (`spin1n`);
   its comparison with the classical spin group (the Lemma after `defn:spin`) is not used.
   `CC_n` is `Clf(ℝ^{n-1}, y_1^2 + ⋯ + y_{n-1}^2)` (`sumSq (Fin m)`, line 370), and
   `SL_2(CC_n)` is `def:gl2` for it (line 413). The real isomorphisms are isomorphisms of
   abstract groups.
6. As in `thm_mcinroy`, the functors take values in `MonCat` (their values are groups), and
   schemes are compared through their points on affine test schemes. -/
theorem thm_mcinroy_correction (hpos : (qR M ℝ).PosDef) :
    -- `Q` is an `(n+2)`-ary form over `ℤ` (`n + 2 = m + 3`) ...
    Module.finrank ℤ (((Fin m → ℤ) × (ℤ × ℤ)) × ℤ) = m + 3 ∧
    -- ... whose base change to `ℝ` is `Q_ℝ` ...
    (∀ v, bigQ M ℝ (gQ (Int.castRingHom ℝ) v) = (bigQ M ℤ v : ℝ)) ∧
    -- ... and `Q_ℝ` is the real form of signature `(1, n+1)`.
    QuadraticMap.Equivalent (bigQ M ℝ) (stdQ m) ∧
    sigPos (bigQ M ℝ) = m + 2 ∧ sigNeg (bigQ M ℝ) = 1 ∧
    -- `SL_2(Clf_q) ≅ Spin_Q` as group functors ...
    Nonempty (sl2Functor.{u} M ≅ CliffAuto.Clifford.spinFunctor.{u} M) ∧
    -- ... and as representing affine schemes over `ℤ`.
    (∃ (A B : CommRingCat.{u}) (eA : coyoneda.obj (op A) ≅ sl2Functor.{u} M ⋙ forget MonCat)
      (eB : coyoneda.obj (op B) ≅ CliffAuto.Clifford.spinFunctor.{u} M ⋙ forget MonCat)
      (φ : B ≅ A),
      (∀ (R : CommRingCat.{u}) (x : A ⟶ R),
        eB.hom.app R (φ.hom ≫ x) = ((mcinroyIso M).hom.app R).hom (eA.hom.app R x)) ∧
      IsIso (Spec.map φ.hom)) ∧
    -- In particular `SL_2(CC_n) ≅ SL_2(Clf_q)(ℝ) ≅ Spin_Q(ℝ) ≅ Spin_{1,n+1}(ℝ)`.
    Nonempty (glgSL2Subgroup (sumSq (Fin m)) ≃* glgSL2Subgroup (qR M ℝ)) ∧
    Nonempty (glgSL2Subgroup (qR M ℝ) ≃* glgSpinSubmonoid (qR M ℝ)) ∧
    Nonempty (glgSpinSubmonoid (qR M ℝ) ≃* spin1n m) := by
  have hsig := bigQ_signature M hpos
  have hreal := real_points M hpos
  refine ⟨?_, bigQ_baseChange M ℝ, bigQ_equivalent_stdQ M hpos, hsig.1, hsig.2,
    ⟨mcinroyIso M⟩, thm_mcinroy_representable M, hreal⟩
  simp [Module.finrank_prod]

end Main

end

end CliffAuto.Intro

