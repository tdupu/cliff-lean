import CliffAuto.Clifford.GL2
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# `lem:inverses`: a Möbius matrix has the Clifford adjugate as inverse up to a real scalar

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`lem:inverses`, line 3931 (§`sec:mobius`):

> There is `Δ ∈ ℝ^×` with `g₁g = gg₁ = Δ I₂`. Equivalently, `c^*a = a^*c`, `b^*d = d^*b`,
> `ab^* = ba^*`, `cd^* = dc^*` and `d^*a - b^*c = ad^* - bc^* = Δ`. In particular
> `Δ(g) = Δ(g₁) = Δ`, and `Δ^{-1}g₁` is the inverse of `g` in `M₂(C_n)`.

Here `g = (a b; c d) ∈ M₂(C_n)` is "as in `def:moebius`" in the weakest sense fixed in the
paragraph before the lemma (formalised as `IsMoebiusMatrix`), and `g₁ = (d^*, -b^*; -c^*, a^*)`.

Main results: `inverses` (the first sentence), `adj_mul_eq_iff` (the "Equivalently"),
`inverses_relations` (all assertions together).

The proof follows the tex: `eqn:star-identity` on `D_m` (`starF_eq_zero_of_mem`), extension
to all of `V_m` (`starF_eq_zero_everywhere`; the tex says "because `D_m` is dense", we argue
along lines, using that invertibility fails at finitely many points of a line through a point
of `D_m`), comparison of powers of `t` (`relations_of_starF`), the centre step for `m = n+1`
(`eq_algebraMap_of_comm`, through the twisted-centre lemma of Tau Ceti instead of
`eqn:center`), the exclusion of `P = 0` via the open set `g_n(D_n)` (`false_of_P_eq_zero`),
and the finite-dimensional left-inverse argument (`mul_eq_one_symm_of_finite`).

Self-contained auxiliary facts proved here: `C_n` is finite-dimensional (`instFiniteC`, through
the exterior algebra), `C_n → C_{n+1}` is injective (`step_injective`, through an auxiliary
representation `C_{n+1} → M₂(C_n)`), `D_n` is open (`isOpen_units_line`, through the
determinant of left multiplication).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.Inverses

open CliffordAlgebra CliffAuto.Clifford

noncomputable section

/-- `ℝ^p`, the span of `i₁,…,i_p` (so `p = n - 1` for `C_n`). -/
abbrev W (p : ℕ) : Type := Fin p → ℝ

/-- The sum of squares on `ℝ^p`; the paper's `C_n` is `Clf(ℝ^{n-1}, Q)`, so `i_j² = -1`. -/
def Q (p : ℕ) : QuadraticForm ℝ (W p) := QuadraticMap.weightedSumSquares ℝ (fun _ => (1 : ℝ))

theorem Q_apply {p : ℕ} (v : W p) : Q p v = ∑ i, v i * v i := by
  simp [Q, QuadraticMap.weightedSumSquares_apply]

/-- The paper's `C_n` for `n = p + 1`. -/
abbrev C (p : ℕ) : Type := Clf (Q p)
/-- Coordinates `(x₀, x₁, …, x_p)` of a Clifford vector in `V_n`, `n = p + 1`. -/
abbrev E (p : ℕ) : Type := ℝ × W p

local instance instInvertibleTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-! ### Finite dimensionality -/

theorem exterior_finite (p : ℕ) : Module.Finite ℝ (ExteriorAlgebra ℝ (W p)) := by
  have htop : (⊤ : Submodule ℝ (ExteriorAlgebra ℝ (W p))) ≤
      ⨆ i : Fin (p + 1), ⋀[ℝ]^(i : ℕ) (W p) := by
    rw [← ExteriorAlgebra.ιMulti_span, Submodule.span_le]
    rintro _ ⟨⟨n, x⟩, rfl⟩
    by_cases hn : n ≤ p
    · exact Submodule.mem_iSup_of_mem (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (p + 1))
        (ExteriorAlgebra.ιMulti_range ℝ n ⟨x, rfl⟩)
    · have hs : Subsingleton (⋀[ℝ]^n (W p)) :=
        exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun ℝ (Fin p))
          (Pi.basisFun ℝ (Fin p)).span_eq n (by simp; omega)
      have : (⟨ExteriorAlgebra.ιMulti ℝ n x, ExteriorAlgebra.ιMulti_range ℝ n ⟨x, rfl⟩⟩ :
          ⋀[ℝ]^n (W p)) = 0 := Subsingleton.elim _ _
      have h0 : ExteriorAlgebra.ιMulti ℝ n x = 0 := congrArg Subtype.val this
      simp only [SetLike.mem_coe]
      rw [h0]
      exact Submodule.zero_mem _
  rw [Module.finite_def, ← top_le_iff.mp htop]
  exact Submodule.fg_iSup _ fun i => Module.Finite.iff_fg.mp inferInstance

instance instFiniteC (p : ℕ) : Module.Finite ℝ (C p) :=
  have := exterior_finite p
  Module.Finite.equiv (equivExterior (-(Q p))).symm

/-! ### Clifford vectors and the inclusion `C_n ⊂ C_{n+1}` -/

/-- Coordinates of Clifford vectors: `(x₀, (x₁,…,x_p)) ↦ x₀ + x₁ i₁ + ⋯ + x_p i_p`. -/
def vec (p : ℕ) : E p →ₗ[ℝ] C p :=
  (Algebra.linearMap ℝ (C p)) ∘ₗ LinearMap.fst ℝ ℝ (W p) + clfι (Q p) ∘ₗ LinearMap.snd ℝ ℝ (W p)

theorem vec_apply {p : ℕ} (x : E p) : vec p x = algebraMap ℝ (C p) x.1 + clfι (Q p) x.2 := rfl

theorem reverse_vec {p : ℕ} (x : E p) : reverse (vec p x) = vec p x := by
  simp [vec_apply]

theorem vec_one_zero (p : ℕ) : vec p (1, 0) = 1 := by simp [vec_apply]

theorem vec_zero_w {p : ℕ} (w : W p) : vec p (0, w) = clfι (Q p) w := by simp [vec_apply]

/-- Extension by a zero last coordinate, `ℝ^p → ℝ^{p+1}`. -/
def snocL (p : ℕ) : W p →ₗ[ℝ] W (p + 1) where
  toFun w := Fin.snoc (α := fun _ => ℝ) w 0
  map_add' v w := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' r w := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snocL_apply {p : ℕ} (w : W p) : snocL p w = Fin.snoc (α := fun _ => ℝ) w 0 := rfl

/-- The isometry `(ℝ^p, -q) → (ℝ^{p+1}, -q)` inducing `C_n ⊂ C_{n+1}`. -/
def stepIso (p : ℕ) : (-(Q p)) →qᵢ (-(Q (p + 1))) where
  toLinearMap := snocL p
  map_app' w := by
    simp [Q_apply, Fin.sum_univ_castSucc, snocL_apply]

/-- The inclusion `C_n ⊂ C_{n+1}`. -/
def step (p : ℕ) : C p →ₐ[ℝ] C (p + 1) := CliffordAlgebra.map (stepIso p)

theorem step_ι {p : ℕ} (w : W p) : step p (clfι (Q p) w) = clfι (Q (p + 1)) (snocL p w) :=
  map_apply_ι _ w

theorem step_reverse {p : ℕ} (y : C p) : step p (reverse y) = reverse (step p y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [step_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [reverse.map_mul, map_mul, hx, hy]

/-- The inclusion on coordinates of Clifford vectors. -/
def stepE (p : ℕ) : E p →ₗ[ℝ] E (p + 1) := LinearMap.prodMap LinearMap.id (snocL p)

theorem step_vec {p : ℕ} (x : E p) : step p (vec p x) = vec (p + 1) (stepE p x) := by
  simp [vec_apply, stepE, step_ι, AlgHom.commutes]

/-- An auxiliary representation `C_{n+1} → M₂(C_n)`, used only to show `C_n → C_{n+1}`
is injective. -/
def psiL (p : ℕ) : W (p + 1) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (C p) where
  toFun v := !![clfι (Q p) (LinearMap.funLeft ℝ ℝ Fin.castSucc v), -(v (Fin.last p)) • 1;
    (v (Fin.last p)) • 1, -clfι (Q p) (LinearMap.funLeft ℝ ℝ Fin.castSucc v)]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_smul] <;> abel
  map_smul' r w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_smul]

theorem psiL_sq {p : ℕ} (v : W (p + 1)) :
    psiL p v * psiL p v = algebraMap ℝ _ ((-(Q (p + 1))) v) := by
  set u := LinearMap.funLeft ℝ ℝ Fin.castSucc v with hu
  have h1 : clfι (Q p) u * clfι (Q p) u = algebraMap ℝ (C p) (-(Q p u)) := by
    rw [clfι, ι_sq_scalar]; simp
  have hQ : Q (p + 1) v = Q p u + v (Fin.last p) * v (Fin.last p) := by
    simp [hu, Q_apply, Fin.sum_univ_castSucc, LinearMap.funLeft_apply]
  have hpsi : psiL p v = !![clfι (Q p) u, -(v (Fin.last p)) • 1;
    (v (Fin.last p)) • 1, -clfι (Q p) u] := rfl
  rw [hpsi]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, hQ, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, smul_smul, add_smul]; try abel

def psi (p : ℕ) : C (p + 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (C p) :=
  CliffordAlgebra.lift (-(Q (p + 1))) ⟨psiL p, psiL_sq⟩

theorem psi_step {p : ℕ} (y : C p) : psi p (step p y) = !![y, 0; 0, involute y] := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
  | ι m =>
    have hm : LinearMap.funLeft ℝ ℝ Fin.castSucc (Fin.snoc (α := fun _ => ℝ) m 0) = m := by
      funext k; simp [LinearMap.funLeft_apply]
    rw [step_ι, psi, lift_ι_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [psiL, hm, snocL_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, map_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem step_injective (p : ℕ) : Function.Injective (step p) := by
  intro y z h
  have := congrArg (fun M => psi p M 0 0) h
  simpa [psi_step] using this

/-- The new generator `i_n ∈ C_{n+1}`. -/
def e (p : ℕ) : C (p + 1) := clfι (Q (p + 1)) (Pi.single (Fin.last p) 1)

theorem e_eq_vec (p : ℕ) : e p = vec (p + 1) (0, Pi.single (Fin.last p) 1) := by
  rw [vec_zero_w]; rfl

theorem e_mul_e (p : ℕ) : e p * e p = -1 := by
  rw [e, clfι, ι_sq_scalar]
  simp [Q_apply, Pi.single_apply]

theorem e_anticomm {p : ℕ} (w : W p) :
    e p * clfι (Q (p + 1)) (snocL p w) = -(clfι (Q (p + 1)) (snocL p w) * e p) := by
  have h := ι_mul_ι_add_swap (Q := -(Q (p + 1))) (Pi.single (Fin.last p) 1) (snocL p w)
  have hpol : QuadraticMap.polar (-(Q (p + 1))) (Pi.single (Fin.last p) 1) (snocL p w) = 0 := by
    simp [QuadraticMap.polar, Q_apply, Fin.sum_univ_castSucc, snocL_apply, Pi.single_apply,
      Fin.castSucc_ne_last]
  rw [hpol, map_zero] at h
  rw [e, clfι, eq_neg_iff_add_eq_zero]; exact h

theorem e_mul_step {p : ℕ} (y : C p) : e p * step p y = step p (involute y) * e p := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes, Algebra.commutes]
  | ι m =>
    rw [step_ι, e_anticomm, involute_ι, map_neg, step_ι]; simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]

theorem nondegenerate_negQ (p : ℕ) : (-(Q p)).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro m hm
  have h0 := (QuadraticMap.mem_radical_iff'.mp hm).1
  rw [neg_apply, neg_eq_zero, Q_apply] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (m i))).mp h0
  rw [Submodule.mem_bot]
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- The centre step: an element of `C_n` commuting with every Clifford vector of `C_{n+1}` is
real. Only `V_n` and `i_n` are used. -/
theorem eq_algebraMap_of_comm {p : ℕ} {P : C p}
    (h1 : ∀ w : W p, P * clfι (Q p) w = clfι (Q p) w * P)
    (h2 : step p P * e p = e p * step p P) : ∃ r : ℝ, P = algebraMap ℝ (C p) r := by
  have h3 : step p P * e p = step p (involute P) * e p := by rw [h2, e_mul_step]
  have h4 : step p P = step p (involute P) := by
    have := congrArg (· * e p) h3
    simp only [mul_assoc, e_mul_e, mul_neg, mul_one, neg_inj] at this
    exact this
  have hinv : involute P = P := (step_injective p h4).symm
  exact exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (-(Q p)) (nondegenerate_negQ p) P
    (fun v => by rw [hinv]; exact h1 v)

/-! ### The identity `eqn:star-identity` and its consequences -/

section StarIdentity

variable {p : ℕ}

/-- The difference of the two sides of `eqn:star-identity`:
`(X c^* + d^*)(aX + b) - (X a^* + b^*)(cX + d)`. -/
def starF (a b c d X : C p) : C p :=
  (X * reverse c + reverse d) * (a * X + b) - (X * reverse a + reverse b) * (c * X + d)

/-- Quadratic part of `starF`, polarised. -/
def Kf (a c X Y : C p) : C p := X * reverse c * a * Y - X * reverse a * c * Y

/-- Linear part of `starF`. -/
def Lf (a b c d X : C p) : C p :=
  X * reverse c * b + reverse d * a * X - X * reverse a * d - reverse b * c * X

theorem starF_line (a b c d X U : C p) (t : ℝ) :
    starF a b c d (X + t • U) =
      starF a b c d X + t • (Kf a c X U + Kf a c U X + Lf a b c d U) + (t ^ 2) • Kf a c U U := by
  simp only [starF, Kf, Lf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    sub_eq_add_neg, neg_add, smul_add, smul_neg, pow_two, mul_smul]
  module

theorem starF_eq_zero_of_mem {a b c d X y : C p} (hw : IsUnit (c * X + d))
    (hX : reverse X = X) (hyrev : reverse y = y)
    (hy : y = (a * X + b) * Ring.inverse (c * X + d)) : starF a b c d X = 0 := by
  have h1 : y * (c * X + d) = a * X + b := by
    rw [hy, mul_assoc, Ring.inverse_mul_cancel _ hw, mul_one]
  have h2 : (X * reverse c + reverse d) * y = X * reverse a + reverse b := by
    have := congrArg reverse h1
    simpa [reverse.map_mul, hX, hyrev] using this
  unfold starF
  rw [← h1, ← mul_assoc, h2, sub_self]

theorem quad_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {A0 A1 A2 : M} {t1 t2 t3 : ℝ}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (h1 : A0 + t1 • A1 + (t1 ^ 2) • A2 = 0) (h2 : A0 + t2 • A1 + (t2 ^ 2) • A2 = 0)
    (h3 : A0 + t3 • A1 + (t3 ^ 2) • A2 = 0) : A0 = 0 ∧ A1 = 0 ∧ A2 = 0 := by
  have e12 : (t1 - t2) • (A1 + (t1 + t2) • A2) = 0 := by
    rw [← sub_self (0 : M)]; nth_rewrite 1 [← h1]; rw [← h2]; module
  have e13 : (t1 - t3) • (A1 + (t1 + t3) • A2) = 0 := by
    rw [← sub_self (0 : M)]; nth_rewrite 1 [← h1]; rw [← h3]; module
  have f12 := (smul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr h12)
  have f13 := (smul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr h13)
  have g : (t2 - t3) • A2 = 0 := by
    rw [← sub_self (0 : M)]; nth_rewrite 1 [← f12]; rw [← f13]; module
  have hA2 := (smul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr h23)
  have hA1 : A1 = 0 := by simpa [hA2] using f12
  refine ⟨?_, hA1, hA2⟩
  simpa [hA1, hA2] using h1

/-- Along a line through an invertible element, invertibility fails for finitely many
parameters. -/
theorem finite_nonunit {w0 z : C p} (hw : IsUnit w0) :
    {t : ℝ | ¬ IsUnit (w0 + t • z)}.Finite := by
  set u' : C p := ↑hw.unit⁻¹ * z
  set L : Module.End ℝ (C p) := LinearMap.mulLeft ℝ u'
  have hS : {μ | L.HasEigenvalue μ}.Finite := Module.End.finite_hasEigenvalue L
  refine (hS.image fun μ => -μ⁻¹).subset ?_
  intro t ht
  have hfac : w0 + t • z = w0 * (1 + t • u') := by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hnu : ¬ IsUnit (1 + t • u') := fun h => ht (hfac ▸ hw.mul h)
  have hninj : ¬ Function.Injective (LinearMap.mulLeft ℝ (1 + t • u')) := by
    intro hinj
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨v, hv⟩ := hsurj 1
    have hv' : (1 + t • u') * v = 1 := hv
    exact hnu ⟨⟨_, v, hv', mul_eq_one_symm_of_finite (R := ℝ) hv'⟩, rfl⟩
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨v, hv0, hvne⟩ := hninj
  have hv1 : v + t • (u' * v) = 0 := by
    simpa [add_mul, smul_mul_assoc] using hv0
  have ht0 : t ≠ 0 := by
    rintro rfl; simp at hv1; exact hvne hv1
  refine ⟨-t⁻¹, ?_, by simp⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨?_, hvne⟩
  rw [Module.End.mem_eigenspace_iff]
  change u' * v = -t⁻¹ • v
  have : t • (u' * v) = t • (-t⁻¹ • v) := by
    rw [smul_smul, mul_neg, mul_inv_cancel₀ ht0, neg_one_smul]; exact eq_neg_of_add_eq_zero_right hv1
  exact smul_right_injective _ ht0 this

/-- The density step: if `starF` vanishes at every `x` with `cx+d` invertible, and one such `x`
exists, it vanishes everywhere on `V`. -/
theorem starF_eq_zero_everywhere {a b c d : C p} (x0 : E p) (h0 : IsUnit (c * vec p x0 + d))
    (hD : ∀ x, IsUnit (c * vec p x + d) → starF a b c d (vec p x) = 0) (x : E p) :
    starF a b c d (vec p x) = 0 := by
  set U := vec p (x - x0)
  have hline : ∀ t : ℝ, vec p (x0 + t • (x - x0)) = vec p x0 + t • U := by
    intro t; simp [U, map_add, map_smul]
  have hB := finite_nonunit (z := c * U) h0
  have hinf := hB.infinite_compl
  have key : ∀ t ∈ {t : ℝ | ¬ IsUnit (c * vec p x0 + d + t • (c * U))}ᶜ,
      starF a b c d (vec p x0) + t • (Kf a c (vec p x0) U + Kf a c U (vec p x0) + Lf a b c d U)
        + (t ^ 2) • Kf a c U U = 0 := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at ht
    rw [← starF_line, ← hline]
    apply hD
    rw [hline, mul_add, mul_smul_comm]
    convert ht using 1; abel
  obtain ⟨t1, ht1⟩ := hinf.nonempty
  obtain ⟨t2, ht2, ht2'⟩ := (hinf.sdiff (Set.toFinite {t1})).nonempty
  obtain ⟨t3, ht3, ht3'⟩ := (hinf.sdiff (Set.toFinite {t1, t2})).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at ht2' ht3'
  obtain ⟨hA0, hA1, hA2⟩ := quad_zero (Ne.symm ht2') (Ne.symm ht3'.1) (Ne.symm ht3'.2)
    (key t1 ht1) (key t2 ht2) (key t3 ht3)
  have hx : vec p x = vec p x0 + (1 : ℝ) • U := by simp [U, map_sub]
  rw [hx, starF_line, hA0, hA1, hA2]; simp

/-- Comparing powers of `t` in `starF (t x) = 0`. -/
theorem relations_of_starF {a b c d : C p} (h : ∀ x, starF a b c d (vec p x) = 0) :
    reverse c * a = reverse a * c ∧ reverse d * b = reverse b * d ∧
      ∀ x, (reverse d * a - reverse b * c) * vec p x = vec p x * (reverse a * d - reverse c * b) := by
  have hcoef : ∀ x : E p, starF a b c d 0 = 0 ∧ Lf a b c d (vec p x) = 0 ∧
      Kf a c (vec p x) (vec p x) = 0 := by
    intro x
    have ht : ∀ t : ℝ, starF a b c d 0 + t • (Kf a c 0 (vec p x) + Kf a c (vec p x) 0 +
        Lf a b c d (vec p x)) + (t ^ 2) • Kf a c (vec p x) (vec p x) = 0 := by
      intro t
      rw [← starF_line, zero_add, ← map_smul]; exact h _
    obtain ⟨h0, h1, h2⟩ := quad_zero (t1 := 0) (t2 := 1) (t3 := -1) (by norm_num) (by norm_num)
      (by norm_num) (ht 0) (ht 1) (ht (-1))
    refine ⟨h0, ?_, h2⟩
    simpa [Kf] using h1
  obtain ⟨h0, -, -⟩ := hcoef 0
  obtain ⟨-, -, hK1⟩ := hcoef (1, 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [vec_one_zero] at hK1
    simpa [Kf, sub_eq_zero] using hK1
  · simpa [starF, sub_eq_zero] using h0
  · intro x
    obtain ⟨-, hL, -⟩ := hcoef x
    simp only [Lf] at hL
    rw [← sub_eq_zero, ← hL]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel

end StarIdentity

/-! ### The Möbius hypothesis -/

/-- The inclusion `C_n ⊂ C_{n+k}`. -/
def incl (p : ℕ) : (k : ℕ) → C p →ₐ[ℝ] C (p + k)
  | 0 => AlgHom.id ℝ (C p)
  | k + 1 => (step (p + k)).comp (incl p k)

theorem incl_zero {p : ℕ} (y : C p) : incl p 0 y = y := rfl
theorem incl_one {p : ℕ} (y : C p) : incl p 1 y = step p y := rfl

/-- `D_m = {x ∈ V_m : cx + d ∈ U(C_m)}` for `m = n + k`. -/
def Dset (p k : ℕ) (c d : C p) : Set (E (p + k)) :=
  {x | IsUnit (incl p k c * vec (p + k) x + incl p k d)}

/-- `g = (a b; c d) ∈ M₂(C_n)` is "as in `def:moebius`", read in the weakest sense stated
before `lem:inverses`: `D_n ≠ ∅`, and for every `m = n + k ≥ n` there is a homeomorphism
`g_m` of `S^m = V_m ∪ {∞}` with `g_m(x) = (ax+b)(cx+d)^{-1} ∈ V_m` for `x ∈ D_m`. -/
structure IsMoebiusMatrix (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (C p)) : Prop where
  nonempty : (Dset p 0 (g 1 0) (g 1 1)).Nonempty
  homeo : ∀ k : ℕ, ∃ G : OnePoint (E (p + k)) ≃ₜ OnePoint (E (p + k)),
    ∀ x ∈ Dset p k (g 1 0) (g 1 1), ∃ y : E (p + k), G x = y ∧
      vec (p + k) y = (incl p k (g 0 0) * vec (p + k) x + incl p k (g 0 1)) *
        Ring.inverse (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1))

/-! ### Openness of `D_n` -/

theorem isUnit_iff_det_ne_zero {p : ℕ} (y : C p) :
    IsUnit y ↔ LinearMap.det (LinearMap.mulLeft ℝ y) ≠ 0 := by
  constructor
  · intro hy
    have h : IsUnit (Algebra.lmul ℝ (C p) y) := hy.map _
    exact (LinearMap.isUnit_iff_isUnit_det _).mp h |>.ne_zero
  · intro hy
    have h : IsUnit (LinearMap.mulLeft ℝ y) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
    obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).mp h).2 1
    have hv' : y * v = 1 := hv
    exact ⟨⟨_, v, hv', mul_eq_one_symm_of_finite (R := ℝ) hv'⟩, rfl⟩

theorem isOpen_units_line {p : ℕ} (c d : C p) :
    IsOpen {x : E p | IsUnit (c * vec p x + d)} := by
  let b := Module.finBasis ℝ (C p)
  let Λ : E p →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ (C p))) (Fin (Module.finrank ℝ (C p))) ℝ :=
    (Algebra.leftMulMatrix b).toLinearMap ∘ₗ (LinearMap.mulLeft ℝ c) ∘ₗ vec p
  have hform : ∀ x : E p, LinearMap.det (LinearMap.mulLeft ℝ (c * vec p x + d)) =
      (Λ x + Algebra.leftMulMatrix b d).det := by
    intro x
    rw [← LinearMap.det_toMatrix b]
    congr 1
    simp [Λ, map_add, map_mul]
  have hcont : Continuous fun x : E p =>
      (Λ x + Algebra.leftMulMatrix b d).det :=
    (Λ.continuous_of_finiteDimensional.add continuous_const).matrix_det
  have : {x : E p | IsUnit (c * vec p x + d)} =
      (fun x : E p => (Λ x + Algebra.leftMulMatrix b d).det) ⁻¹' {0}ᶜ := by
    ext x; simp [isUnit_iff_det_ne_zero, hform]
  rw [this]
  exact isOpen_compl_singleton.preimage hcont

instance instNontrivialC (p : ℕ) : Nontrivial (C p) :=
  (algebraMap_injective (-(Q p))).nontrivial

/-- The case `P = 0` of the proof of `lem:inverses` is impossible. -/
theorem false_of_P_eq_zero {p : ℕ} {a b c d : C p}
    (G : OnePoint (E p) ≃ₜ OnePoint (E p))
    (hG : ∀ x : E p, IsUnit (c * vec p x + d) → ∃ y : E p, G x = y ∧
      vec p y = (a * vec p x + b) * Ring.inverse (c * vec p x + d))
    (x0 : E p) (h0 : IsUnit (c * vec p x0 + d))
    (hdb : reverse d * b = reverse b * d) (hca : reverse c * a = reverse a * c)
    (hP : reverse d * a - reverse b * c = 0) (hPs : reverse a * d - reverse c * b = 0) :
    False := by
  -- On the image of `D_n`, `d^* y = b^*` and `c^* y = a^*`.
  have hrel : ∀ x : E p, IsUnit (c * vec p x + d) → ∀ y : E p,
      vec p y = (a * vec p x + b) * Ring.inverse (c * vec p x + d) →
      reverse d * vec p y = reverse b ∧ reverse c * vec p y = reverse a := by
    intro x hx y hy
    have h1 : vec p y * (c * vec p x + d) = a * vec p x + b := by
      rw [hy, mul_assoc, Ring.inverse_mul_cancel _ hx, mul_one]
    have e1 : (reverse d * vec p y - reverse b) * (c * vec p x + d) = 0 := by
      rw [sub_mul, mul_assoc, h1]
      calc reverse d * (a * vec p x + b) - reverse b * (c * vec p x + d)
          = (reverse d * a - reverse b * c) * vec p x + (reverse d * b - reverse b * d) := by
            noncomm_ring
        _ = 0 := by rw [hP, hdb]; simp
    have e2 : (reverse a - reverse c * vec p y) * (c * vec p x + d) = 0 := by
      rw [sub_mul, mul_assoc, h1]
      calc reverse a * (c * vec p x + d) - reverse c * (a * vec p x + b)
          = (reverse a * c - reverse c * a) * vec p x + (reverse a * d - reverse c * b) := by
            noncomm_ring
        _ = 0 := by rw [hPs, hca]; simp
    exact ⟨sub_eq_zero.mp ((IsUnit.mul_left_eq_zero hx).mp e1),
      (sub_eq_zero.mp ((IsUnit.mul_left_eq_zero hx).mp e2)).symm⟩
  set D := {x : E p | IsUnit (c * vec p x + d)}
  set Ω : Set (E p) := (↑) ⁻¹' (G '' ((↑) '' D))
  have hΩ : IsOpen Ω :=
    (G.isOpenMap _ (OnePoint.isOpenMap_coe _ (isOpen_units_line c d))).preimage
      OnePoint.continuous_coe
  have hΩrel : ∀ z ∈ Ω, reverse d * vec p z = reverse b ∧ reverse c * vec p z = reverse a := by
    rintro z ⟨_, ⟨x, hx, rfl⟩, hxz⟩
    obtain ⟨y, hGy, hy⟩ := hG x hx
    rw [hGy] at hxz
    have hyz : y = z := OnePoint.coe_injective hxz
    subst hyz
    exact hrel x hx y hy
  obtain ⟨y0, hGy0, -⟩ := hG x0 h0
  have hy0 : y0 ∈ Ω := ⟨_, ⟨x0, h0, rfl⟩, hGy0⟩
  have hev : ∀ᶠ t : ℝ in nhds 0, y0 + t • ((1 : ℝ), (0 : W p)) ∈ Ω := by
    have hc : Continuous fun t : ℝ => y0 + t • ((1 : ℝ), (0 : W p)) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this (hΩ.mem_nhds hy0)
  obtain ⟨t, htΩ, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have ht0 : t ≠ 0 := ht0
  obtain ⟨hd1, hc1⟩ := hΩrel _ htΩ
  obtain ⟨hd0, hc0⟩ := hΩrel _ hy0
  have hvec : vec p (y0 + t • ((1 : ℝ), (0 : W p))) = vec p y0 + t • (1 : C p) := by
    rw [map_add, map_smul, vec_one_zero]
  rw [hvec, mul_add, mul_smul_comm, mul_one] at hd1 hc1
  have hd : reverse d = 0 := by
    exact (smul_eq_zero.mp (add_eq_left.mp (hd1.trans hd0.symm))).resolve_left ht0
  have hc : reverse c = 0 := by
    exact (smul_eq_zero.mp (add_eq_left.mp (hc1.trans hc0.symm))).resolve_left ht0
  have hd' : d = 0 := by rw [← reverse_reverse d, hd, map_zero]
  have hc' : c = 0 := by rw [← reverse_reverse c, hc, map_zero]
  rw [hd', hc', zero_mul, add_zero] at h0
  exact not_isUnit_zero h0

/-! ### `lem:inverses` -/

/-- `g₁ = (d^*, -b^*; -c^*, a^*)` is `cliffordAdj`, and `x^*` is `transpose = reverse`. The
"Equivalently" clause of `lem:inverses`: for `Δ ∈ ℝ`, `g₁g = gg₁ = Δ I₂` iff the listed
relations hold. -/
theorem adj_mul_eq_iff {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (C p)) (Δ : ℝ) :
    (cliffordAdj (Q p) g * g = Δ • 1 ∧ g * cliffordAdj (Q p) g = Δ • 1) ↔
      (reverse (g 1 0) * g 0 0 = reverse (g 0 0) * g 1 0 ∧
        reverse (g 0 1) * g 1 1 = reverse (g 1 1) * g 0 1 ∧
        g 0 0 * reverse (g 0 1) = g 0 1 * reverse (g 0 0) ∧
        g 1 0 * reverse (g 1 1) = g 1 1 * reverse (g 1 0) ∧
        reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0 = algebraMap ℝ (C p) Δ ∧
        g 0 0 * reverse (g 1 1) - g 0 1 * reverse (g 1 0) = algebraMap ℝ (C p) Δ) := by
  have hmat : ∀ M : Matrix (Fin 2) (Fin 2) (C p), M = Δ • 1 ↔
      (M 0 0 = algebraMap ℝ (C p) Δ ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = algebraMap ℝ (C p) Δ) := by
    intro M
    constructor
    · rintro rfl; simp [Algebra.algebraMap_eq_smul_one]
    · rintro ⟨h00, h01, h10, h11⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h01, h10, h11, Algebra.algebraMap_eq_smul_one]
  rw [hmat, hmat]
  simp only [cliffordAdj, transpose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, neg_mul, mul_neg]
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (eq_of_sub_eq_zero (by rw [← h3]; abel)).symm
    · exact (eq_of_sub_eq_zero (by rw [← h2]; abel)).symm
    · exact (eq_of_sub_eq_zero (by rw [← h6]; abel)).symm
    · exact eq_of_sub_eq_zero (by rw [← h7]; abel)
    · rw [← h1]; abel
    · rw [← h5]; abel
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h5' := congrArg reverse h5
    have h6' := congrArg reverse h6
    simp only [map_sub, reverse.map_mul, reverse_reverse, reverse.commutes] at h5' h6'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← h5]; abel
    · rw [h2]; abel
    · rw [h1]; abel
    · rw [← h5']; abel
    · rw [← h6]; abel
    · rw [h3]; abel
    · rw [h4]; abel
    · rw [← h6']; abel

/-- **`lem:inverses`** (auto tex `cliff-revised-revision-01-auto.tex`, label `lem:inverses`,
line 3931): if `g = (a b; c d) ∈ M₂(C_n)` is as in `def:moebius` (in the weakest sense stated
just before the lemma, `IsMoebiusMatrix`), there is `Δ ∈ ℝ^×` with `g₁g = gg₁ = Δ I₂`, where
`g₁ = (d^*, -b^*; -c^*, a^*)` (`cliffordAdj`).

Conventions and divergences:
* `C_n` (generators `i₁,…,i_{n-1}`, `i_j² = -1`) is `C p = Clf (Q p)` with `p = n - 1`, i.e.
  Mathlib's `CliffordAlgebra (-(∑ xᵢ²))` on `ℝ^p`; `x^*` is `CliffordAlgebra.reverse`.
* `V_m` is parametrised by `E (p+k) = ℝ × ℝ^{p+k}` via `vec`, and `S^m` is
  `OnePoint (E (p+k))`; the inclusion `C_n ⊂ C_m` is `incl p k` (`m = n + k`), induced by
  `ℝ^p ⊂ ℝ^{p+1} ⊂ ⋯` (new coordinates last). The topology on `V_m` is the product topology on
  `ℝ × ℝ^{p+k}`, which is the unique Hausdorff vector-space topology.
* The hypothesis is the "weakest sense" reading spelled out in the tex before the lemma; the
  homeomorphism condition is only used through its restriction to `D_m`. -/
theorem inverses {p : ℕ} {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    ∃ Δ : ℝ, Δ ≠ 0 ∧ cliffordAdj (Q p) g * g = Δ • 1 ∧ g * cliffordAdj (Q p) g = Δ • 1 := by
  set a := g 0 0 with ha; set b := g 0 1 with hb; set c := g 1 0 with hc; set d := g 1 1 with hd
  obtain ⟨x0, hx0⟩ := hg.nonempty
  obtain ⟨G0, hG0⟩ := hg.homeo 0
  obtain ⟨G1, hG1⟩ := hg.homeo 1
  change IsUnit (c * vec p x0 + d) at hx0
  -- `m = n`
  have hD0 : ∀ x : E p, IsUnit (c * vec p x + d) → starF a b c d (vec p x) = 0 := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hG0 x hx
    exact starF_eq_zero_of_mem hx (reverse_vec x) (reverse_vec y) hy
  obtain ⟨hca, hdb, hPx⟩ := relations_of_starF (starF_eq_zero_everywhere x0 hx0 hD0)
  -- `m = n + 1`
  have hx1 : IsUnit (step p c * vec (p + 1) (stepE p x0) + step p d) := by
    rw [← step_vec, ← map_mul, ← map_add]; exact hx0.map _
  have hD1 : ∀ x : E (p + 1), IsUnit (step p c * vec (p + 1) x + step p d) →
      starF (step p a) (step p b) (step p c) (step p d) (vec (p + 1) x) = 0 := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hG1 x hx
    exact starF_eq_zero_of_mem hx (reverse_vec x) (reverse_vec y) hy
  obtain ⟨-, -, hPx1⟩ := relations_of_starF (starF_eq_zero_everywhere _ hx1 hD1)
  set P := reverse d * a - reverse b * c with hP
  have hPs : reverse a * d - reverse c * b = P := by
    have := hPx (1, 0); rw [vec_one_zero, mul_one, one_mul] at this; exact this.symm
  have hcomm1 : ∀ w : W p, P * clfι (Q p) w = clfι (Q p) w * P := by
    intro w; have := hPx (0, w); rw [vec_zero_w, hPs] at this; exact this
  have hcomm2 : step p P * e p = e p * step p P := by
    have := hPx1 (0, Pi.single (Fin.last p) 1)
    rw [← e_eq_vec] at this
    simp only [← step_reverse, ← map_mul, ← map_sub] at this
    rwa [hPs] at this
  obtain ⟨r, hr⟩ := eq_algebraMap_of_comm hcomm1 hcomm2
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    exact false_of_P_eq_zero G0 (fun x hx => hG0 x hx) x0 hx0 hdb hca hr (hPs.trans hr)
  have hleft : cliffordAdj (Q p) g * g = r • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cliffordAdj, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, ← hd]
    · rw [← sub_eq_add_neg, ← hP, hr, Algebra.algebraMap_eq_smul_one]
    · rw [← sub_eq_add_neg, hdb, sub_self]
    · rw [neg_add_eq_sub, hca, sub_self]
    · rw [neg_add_eq_sub, hPs, hr, Algebra.algebraMap_eq_smul_one]
  refine ⟨r, hr0, hleft, ?_⟩
  have hl : (r⁻¹ • cliffordAdj (Q p) g) * g = 1 := by
    rw [smul_mul_assoc, hleft, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hr' := mul_eq_one_symm_of_finite (R := ℝ) hl
  rw [mul_smul_comm] at hr'
  calc g * cliffordAdj (Q p) g = r • (r⁻¹ • (g * cliffordAdj (Q p) g)) := by
        rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
    _ = r • 1 := by rw [hr']

/-- The remaining assertions of `lem:inverses`: the relations, `Δ(g) = Δ(g₁) = Δ`, and
`Δ^{-1} g₁` is the two-sided inverse of `g` in `M₂(C_n)`. -/
theorem inverses_relations {p : ℕ} {g : Matrix (Fin 2) (Fin 2) (C p)}
    (hg : IsMoebiusMatrix p g) :
    ∃ Δ : ℝ, Δ ≠ 0 ∧
      cliffordAdj (Q p) g * g = Δ • 1 ∧ g * cliffordAdj (Q p) g = Δ • 1 ∧
      reverse (g 1 0) * g 0 0 = reverse (g 0 0) * g 1 0 ∧
      reverse (g 0 1) * g 1 1 = reverse (g 1 1) * g 0 1 ∧
      g 0 0 * reverse (g 0 1) = g 0 1 * reverse (g 0 0) ∧
      g 1 0 * reverse (g 1 1) = g 1 1 * reverse (g 1 0) ∧
      reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0 = algebraMap ℝ (C p) Δ ∧
      g 0 0 * reverse (g 1 1) - g 0 1 * reverse (g 1 0) = algebraMap ℝ (C p) Δ ∧
      pseudodet (Q p) g = algebraMap ℝ (C p) Δ ∧
      pseudodet (Q p) (cliffordAdj (Q p) g) = algebraMap ℝ (C p) Δ ∧
      (Δ⁻¹ • cliffordAdj (Q p) g) * g = 1 ∧ g * (Δ⁻¹ • cliffordAdj (Q p) g) = 1 := by
  obtain ⟨Δ, hΔ, hl, hr⟩ := inverses hg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (adj_mul_eq_iff g Δ).mp ⟨hl, hr⟩
  refine ⟨Δ, hΔ, hl, hr, h1, h2, h3, h4, h5, h6, h6, ?_, ?_, ?_⟩
  · simp only [pseudodet, cliffordAdj, transpose, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      map_neg, reverse_reverse, neg_mul, mul_neg,
      neg_neg]
    rw [← h5]
  · rw [smul_mul_assoc, hl, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  · rw [mul_smul_comm, hr, smul_smul, inv_mul_cancel₀ hΔ, one_smul]

end
end CliffAuto.Mobius.Inverses
