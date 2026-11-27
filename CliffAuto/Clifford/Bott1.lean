import CliffAuto.Clifford.Bott
import CliffAuto.Clifford.GL2

/-!
# Section 2 of `cliff-revised-revision-01-auto.tex`: Second Bott periodicity (`thm:bott1`)

`thm:bott1` (Second Bott Periodicity, lemma environment at L2322-2333 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`): the map
`ι : M_2(Clf(q)) → Clf(q - yz)`, `A ↦ a fg + b f + c' g + d' gf`, is an isomorphism of
`R`-algebras, and `eqn:iota-involutions` holds:
`ι(A^τ) = ι(A)^*`, `ι(A^σ) = ι(A)'`, `ι(Adj(A)) = \overline{ι(A)}`.

Following the paper's proof, we build `Θ : Clf(q - yz) → M_2(Clf(q))` from the universal
property (`w + s f + t g ↦ (w s; t -w)`), show `Θ(x) = diag(x, x')` and `Θ ∘ ι = id`. In place
of the paper's basis count we prove `ι ∘ Θ = id` directly (by left induction, using
`f x = x' f`, `g x = x' g`, `f^2 = g^2 = 0`, `fg + gf = 1`), so `ι = Θ⁻¹` is an algebra
isomorphism. The involution identities are proved by direct computation with the same rules.

Conventions: the paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`;
`q - yz` is `bott1Form q = q.prod (-yz)` on `W × (R × R)`, with `f = (0,(1,0))`,
`g = (0,(0,1))`. The paper's `x^*`, `x'`, `x̄` are `transpose`/`reverse`, `parity`/`involute`
and `bar` of `CliffAuto.Clifford.Basic`; `A^τ`, `A^σ`, `Adj(A)` are `matTau`, `matSigma`,
`cliffordAdj` of `CliffAuto.Clifford.GL2`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code as a lean-auto child agent) on 2026-11-09, working for Taylor Dupuy.
All Lean statements and proofs in this file are AI-generated. The proofs are checked by the
Lean kernel; the fidelity of each statement to the manuscript has NOT been reviewed by a
human. Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-! ### The form `q - yz` and its Clifford algebra -/

/-- The form `yz` on `R f ⊕ R g = R × R`. -/
abbrev hypYZ : QuadraticForm R (R × R) :=
  QuadraticMap.linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R)

/-- The paper's form `Q = q - yz` on `W ⊕ R f ⊕ R g = W × (R × R)`. -/
abbrev bott1Form : QuadraticForm R (W × (R × R)) := q.prod (-hypYZ)

theorem bott1Form_apply (m : W × (R × R)) : bott1Form q m = q m.1 - m.2.1 * m.2.2 := by
  simp [QuadraticMap.prod_apply, QuadraticMap.linMulLin_apply, sub_eq_add_neg]

/-- The paper's `Clf(q - yz)` (paper convention: `Clf Q = CliffordAlgebra (-Q)`). -/
abbrev BigClf1 : Type _ := Clf (bott1Form q)

/-- The inclusion `Clf(q) ⊆ Clf(q - yz)`, `w ↦ w`. -/
def bott1Incl : Clf q →ₐ[R] BigClf1 q :=
  CliffordAlgebra.map
    { toLinearMap := LinearMap.inl R W (R × R)
      map_app' := fun w => by simp }

/-- The generator `f` of `Clf(-yz) ⊆ Clf(q - yz)`. -/
abbrev bottF : BigClf1 q := ι (-(bott1Form q)) (0, (1, 0))

/-- The generator `g` of `Clf(-yz) ⊆ Clf(q - yz)`. -/
abbrev bottG : BigClf1 q := ι (-(bott1Form q)) (0, (0, 1))

theorem bott1Incl_ι (w : W) : bott1Incl q (ι (-q) w) = ι (-(bott1Form q)) (w, 0) := by
  rw [bott1Incl, map_apply_ι]; rfl

theorem bottF_sq : bottF q * bottF q = 0 := by
  rw [ι_sq_scalar]; simp

theorem bottG_sq : bottG q * bottG q = 0 := by
  rw [ι_sq_scalar]; simp

/-- `fg + gf = 1`. -/
theorem bottF_bottG : bottF q * bottG q + bottG q * bottF q = 1 := by
  rw [ι_mul_ι_add_swap]
  simp [QuadraticMap.polar]

theorem bottG_bottF : bottG q * bottF q = 1 - bottF q * bottG q := by
  rw [← bottF_bottG q]; abel

theorem bottF_G_F : bottF q * (bottG q * bottF q) = bottF q := by
  rw [bottG_bottF, mul_sub, mul_one, ← mul_assoc, bottF_sq, zero_mul, sub_zero]

theorem bottG_F_G : bottG q * (bottF q * bottG q) = bottG q := by
  have : bottF q * bottG q = 1 - bottG q * bottF q := by rw [← bottF_bottG q]; abel
  rw [this, mul_sub, mul_one, ← mul_assoc, bottG_sq, zero_mul, sub_zero]

theorem bottF_F' (y : BigClf1 q) : bottF q * (bottF q * y) = 0 := by
  rw [← mul_assoc, bottF_sq, zero_mul]

theorem bottG_G' (y : BigClf1 q) : bottG q * (bottG q * y) = 0 := by
  rw [← mul_assoc, bottG_sq, zero_mul]

/-- `v x = x' v` for `v ∈ R f ⊕ R g` and `x ∈ Clf(q)`. -/
theorem ι0_mul_incl (u : R × R) (x : Clf q) :
    ι (-(bott1Form q)) (0, u) * bott1Incl q x =
      bott1Incl q (involute x) * ι (-(bott1Form q)) (0, u) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | ι w =>
    rw [involute_ι, map_neg, bott1Incl_ι, neg_mul, eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap]
    rw [show QuadraticMap.polar (-(bott1Form q)) (0, u) (w, 0) = (0 : R) by
      simp [QuadraticMap.polar], map_zero]
  | mul x y hx hy =>
    rw [map_mul (bott1Incl q), ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul involute,
      map_mul (bott1Incl q)]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add, add_mul]

theorem bottF_mul_incl (x : Clf q) :
    bottF q * bott1Incl q x = bott1Incl q (involute x) * bottF q := ι0_mul_incl q _ x

theorem bottG_mul_incl (x : Clf q) :
    bottG q * bott1Incl q x = bott1Incl q (involute x) * bottG q := ι0_mul_incl q _ x

theorem bottF_mul_incl' (x : Clf q) (y : BigClf1 q) :
    bottF q * (bott1Incl q x * y) = bott1Incl q (involute x) * (bottF q * y) := by
  rw [← mul_assoc, bottF_mul_incl, mul_assoc]

theorem bottG_mul_incl' (x : Clf q) (y : BigClf1 q) :
    bottG q * (bott1Incl q x * y) = bott1Incl q (involute x) * (bottG q * y) := by
  rw [← mul_assoc, bottG_mul_incl, mul_assoc]

theorem bottGF_mul_incl (x : Clf q) :
    bottG q * bottF q * bott1Incl q x = bott1Incl q x * (bottG q * bottF q) := by
  rw [mul_assoc, bottF_mul_incl, ← mul_assoc, bottG_mul_incl, involute_involute, mul_assoc]

theorem bottFG_mul_incl (x : Clf q) :
    bottF q * bottG q * bott1Incl q x = bott1Incl q x * (bottF q * bottG q) := by
  rw [mul_assoc, bottG_mul_incl, ← mul_assoc, bottF_mul_incl, involute_involute, mul_assoc]

theorem incl_involute (x : Clf q) : bott1Incl q (involute x) = involute (bott1Incl q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι w => rw [involute_ι, map_neg, bott1Incl_ι, involute_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem incl_reverse (x : Clf q) : bott1Incl q (reverse x) = reverse (bott1Incl q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, reverse.commutes]
  | ι w => rw [reverse_ι, bott1Incl_ι, reverse_ι]
  | mul x y hx hy => simp only [map_mul, reverse.map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The map `Θ : Clf(q - yz) → M_2(Clf(q))` -/

theorem algebraMap_fin_two (r : R) :
    algebraMap R (Matrix (Fin 2) (Fin 2) (Clf q)) r =
      !![algebraMap R (Clf q) r, 0; 0, algebraMap R (Clf q) r] := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_fin_two]; rfl

/-- `w + s f + t g ↦ (w s; t -w)`. -/
def bott1ThetaLin : W × (R × R) →ₗ[R] Matrix (Fin 2) (Fin 2) (Clf q) where
  toFun m := !![clfι q m.1, algebraMap R (Clf q) m.2.1; algebraMap R (Clf q) m.2.2, -clfι q m.1]
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_mul]

theorem bott1ThetaLin_apply (m : W × (R × R)) :
    bott1ThetaLin q m =
      !![clfι q m.1, algebraMap R (Clf q) m.2.1; algebraMap R (Clf q) m.2.2, -clfι q m.1] := rfl

theorem bott1Theta_cond (m : W × (R × R)) :
    bott1ThetaLin q m * bott1ThetaLin q m = algebraMap R _ ((-(bott1Form q)) m) := by
  obtain ⟨w, s, t⟩ := m
  have e : (-(bott1Form q)) (w, s, t) = -q w + s * t := by
    simp only [neg_apply, bott1Form_apply]; ring
  rw [bott1ThetaLin_apply, Matrix.mul_fin_two, algebraMap_fin_two, e, map_add, map_neg, map_mul]
  dsimp only
  have h00 : clfι q w * clfι q w + algebraMap R (Clf q) s * algebraMap R (Clf q) t =
      -algebraMap R (Clf q) (q w) + algebraMap R (Clf q) s * algebraMap R (Clf q) t := by
    rw [clfι_sq]
  have h01 : clfι q w * algebraMap R (Clf q) s + algebraMap R (Clf q) s * -clfι q w = 0 := by
    rw [mul_neg, Algebra.commutes, add_neg_cancel]
  have h10 : algebraMap R (Clf q) t * clfι q w + -clfι q w * algebraMap R (Clf q) t = 0 := by
    rw [neg_mul, Algebra.commutes, add_neg_cancel]
  have h11 : algebraMap R (Clf q) t * algebraMap R (Clf q) s + -clfι q w * -clfι q w =
      -algebraMap R (Clf q) (q w) + algebraMap R (Clf q) s * algebraMap R (Clf q) t := by
    rw [neg_mul_neg, clfι_sq, ← map_mul, ← map_mul, mul_comm t s]; abel
  ext i j; fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- `Θ : Clf(q - yz) → M_2(Clf(q))`, the algebra homomorphism given by the universal property
(proof of `thm:bott1`). -/
def bott1ThetaHom : BigClf1 q →ₐ[R] Matrix (Fin 2) (Fin 2) (Clf q) :=
  lift (-(bott1Form q)) ⟨bott1ThetaLin q, bott1Theta_cond q⟩

theorem bott1Theta_ι (m : W × (R × R)) :
    bott1ThetaHom q (ι (-(bott1Form q)) m) = bott1ThetaLin q m :=
  lift_ι_apply _ _ _

/-- `Θ(x) = diag(x, x')` for `x ∈ Clf(q)`. -/
theorem bott1Theta_incl (x : Clf q) :
    bott1ThetaHom q (bott1Incl q x) = !![x, 0; 0, involute x] := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, algebraMap_fin_two]
  | ι w =>
    rw [bott1Incl_ι, bott1Theta_ι, bott1ThetaLin_apply, involute_ι]
    simp
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, Matrix.mul_fin_two, map_mul]
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bott1Theta_F : bott1ThetaHom q (bottF q) = !![0, 1; 0, 0] := by
  rw [bott1Theta_ι, bott1ThetaLin_apply]; simp

theorem bott1Theta_G : bott1ThetaHom q (bottG q) = !![0, 0; 1, 0] := by
  rw [bott1Theta_ι, bott1ThetaLin_apply]; simp

/-! ### The map `ι : M_2(Clf(q)) → Clf(q - yz)` -/

/-- The formula `a fg + b f + c' g + d' gf` of `eqn:bott1`. -/
def bott1Formula (a b c d : Clf q) : BigClf1 q :=
  bott1Incl q a * (bottF q * bottG q) + bott1Incl q b * bottF q +
    bott1Incl q (involute c) * bottG q + bott1Incl q (involute d) * (bottG q * bottF q)

/-- `ι` of `eqn:bott1` as an `R`-linear map. -/
def bott1IotaLin : Matrix (Fin 2) (Fin 2) (Clf q) →ₗ[R] BigClf1 q where
  toFun A := bott1Formula q (A 0 0) (A 0 1) (A 1 0) (A 1 1)
  map_add' A B := by
    simp only [bott1Formula, Matrix.add_apply, map_add, add_mul]; abel
  map_smul' r A := by
    simp only [bott1Formula, Matrix.smul_apply, map_smul, smul_mul_assoc, smul_add,
      RingHom.id_apply]

theorem bott1IotaLin_apply (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1IotaLin q A = bott1Formula q (A 0 0) (A 0 1) (A 1 0) (A 1 1) := rfl

/-- `Θ(ι(A)) = A`. -/
theorem bott1Theta_iota (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1ThetaHom q (bott1IotaLin q A) = A := by
  simp only [bott1IotaLin_apply, bott1Formula, map_add, map_mul, bott1Theta_incl, bott1Theta_F,
    bott1Theta_G, involute_involute]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bottF_mul_formula (a b c d : Clf q) :
    bottF q * bott1Formula q a b c d = bott1Formula q c d 0 0 := by
  simp only [bott1Formula, mul_add, bottF_mul_incl', bottF_F', bottF_sq, bottF_G_F,
    involute_involute, mul_zero, add_zero, zero_add, map_zero, zero_mul]

theorem bottG_mul_formula (a b c d : Clf q) :
    bottG q * bott1Formula q a b c d = bott1Formula q 0 0 a b := by
  simp only [bott1Formula, mul_add, bottG_mul_incl', bottG_G', bottG_sq, bottG_F_G,
    involute_involute, mul_zero, add_zero, zero_add, map_zero, zero_mul]

theorem incl_w_mul_formula (w : W) (a b c d : Clf q) :
    bott1Incl q (clfι q w) * bott1Formula q a b c d =
      bott1Formula q (clfι q w * a) (clfι q w * b) (-(clfι q w * c)) (-(clfι q w * d)) := by
  simp only [bott1Formula, mul_add, map_neg, map_mul, involute_ι, neg_mul, neg_neg, mul_assoc]

theorem bott1IotaLin_eq (A : Matrix (Fin 2) (Fin 2) (Clf q)) (a b c d : Clf q)
    (h00 : A 0 0 = a) (h01 : A 0 1 = b) (h10 : A 1 0 = c) (h11 : A 1 1 = d) :
    bott1IotaLin q A = bott1Formula q a b c d := by
  rw [bott1IotaLin_apply, h00, h01, h10, h11]

theorem iota_F_mul (T : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1IotaLin q (!![0, 1; 0, 0] * T) = bottF q * bott1IotaLin q T := by
  rw [bott1IotaLin_apply q T, bottF_mul_formula]
  apply bott1IotaLin_eq <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem iota_G_mul (T : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1IotaLin q (!![0, 0; 1, 0] * T) = bottG q * bott1IotaLin q T := by
  rw [bott1IotaLin_apply q T, bottG_mul_formula]
  apply bott1IotaLin_eq <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem iota_w_mul (w : W) (T : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1IotaLin q (!![clfι q w, 0; 0, -clfι q w] * T) =
      bott1Incl q (clfι q w) * bott1IotaLin q T := by
  rw [bott1IotaLin_apply q T, incl_w_mul_formula]
  apply bott1IotaLin_eq <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem bott1ThetaLin_decomp (m : W × (R × R)) :
    bott1ThetaLin q m = !![clfι q m.1, 0; 0, -clfι q m.1] + m.2.1 • !![0, 1; 0, 0] +
      m.2.2 • !![0, 0; 1, 0] := by
  rw [bott1ThetaLin_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem ι_decomp (m : W × (R × R)) :
    ι (-(bott1Form q)) m = bott1Incl q (clfι q m.1) + m.2.1 • bottF q + m.2.2 • bottG q := by
  rw [bott1Incl_ι, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- `ι(Θ(z)) = z`. -/
theorem bott1Iota_theta (z : BigClf1 q) : bott1IotaLin q (bott1ThetaHom q z) = z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, algebraMap_fin_two, bott1IotaLin_apply]
    simp only [bott1Formula, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      AlgHom.commutes, map_zero, zero_mul, add_zero]
    rw [← mul_add, bottF_bottG, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x m hx =>
    rw [map_mul, bott1Theta_ι, bott1ThetaLin_decomp, add_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc, map_add, map_add, map_smul, map_smul, iota_w_mul, iota_F_mul, iota_G_mul,
      hx, ι_decomp, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]

/-- `Θ : Clf(q - yz) ≃ M_2(Clf(q))` as an `R`-algebra isomorphism. -/
def bott1Theta : BigClf1 q ≃ₐ[R] Matrix (Fin 2) (Fin 2) (Clf q) :=
  { bott1ThetaHom q with
    invFun := bott1IotaLin q
    left_inv := bott1Iota_theta q
    right_inv := bott1Theta_iota q }

/-- The Second Bott periodicity isomorphism `ι = Θ⁻¹ : M_2(Clf(q)) ≃ Clf(q - yz)`. -/
def bott1Iota : Matrix (Fin 2) (Fin 2) (Clf q) ≃ₐ[R] BigClf1 q := (bott1Theta q).symm

/-- `eqn:bott1`: `ι(A) = a fg + b f + c' g + d' gf`. -/
theorem bott1Iota_apply (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1Iota q A = bott1Incl q (A 0 0) * (bottF q * bottG q) + bott1Incl q (A 0 1) * bottF q +
      bott1Incl q (parity q (A 1 0)) * bottG q +
      bott1Incl q (parity q (A 1 1)) * (bottG q * bottF q) := rfl

/-! ### The involution identities `eqn:iota-involutions` -/

/-- `ι(A^σ) = ι(A)'`. -/
theorem bott1Iota_sigma (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1Iota q (matSigma q A) = parity (bott1Form q) (bott1Iota q A) := by
  rw [bott1Iota_apply, bott1Iota_apply]
  simp only [matSigma, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    map_add, map_mul, map_neg, ← incl_involute, involute_ι, involute_involute, neg_mul, mul_neg,
    neg_neg]

/-- `ι(A^τ) = ι(A)^*`. -/
theorem bott1Iota_tau (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1Iota q (matTau q A) = transpose (bott1Form q) (bott1Iota q A) := by
  rw [bott1Iota_apply, bott1Iota_apply]
  simp only [matTau, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    bar_apply, map_add, reverse.map_mul, reverse_ι, ← incl_reverse, bottGF_mul_incl,
    bottFG_mul_incl, bottF_mul_incl, bottG_mul_incl, involute_involute, reverse_involute]
  abel

/-- `ι(Adj(A)) = \overline{ι(A)}`. -/
theorem bott1Iota_adj (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    bott1Iota q (cliffordAdj q A) = bar (bott1Form q) (bott1Iota q A) := by
  rw [adj_eq_tau_sigma, bott1Iota_tau, bott1Iota_sigma, bar_apply, transpose, parity,
    reverse_involute]

/-- `thm:bott1` (Second Bott Periodicity, lemma at L2322-2333 of
`cliff-revised-revision-01-auto.tex`, with `eqn:bott1` and `eqn:iota-involutions`):

  "There is an isomorphism of `R`-algebras
  `ι : M_2(Clf(q)) → Clf(q-yz)`, `A ↦ a fg + b f + c' g + d' gf`, ... We have
  `ι(A^τ) = ι(A)^*`, `ι(A^σ) = ι(A)'`, `ι(Adj(A)) = \overline{ι(A)}`."

The isomorphism is `bott1Iota q : M_2(Clf q) ≃ₐ[R] Clf(q - yz)`; the conjuncts are
`eqn:bott1` and the three identities of `eqn:iota-involutions`.

Divergences: (1) the standing hypothesis that `q` lives on a free `R`-module of finite rank
(L2301) is not needed and is dropped (the statement is proved for any module; the proof
replaces the paper's basis count by an explicit two-sided inverse); (2) `Clf(q)` is identified
with its image in `Clf(q - yz)` through the explicit inclusion `bott1Incl q`; (3) sign
convention `Clf Q = CliffordAlgebra (-Q)`, with `q - yz` realized as
`q.prod (-yz)` on `W × (R × R)`. -/
theorem thm_bott1 :
    (∀ A : Matrix (Fin 2) (Fin 2) (Clf q), bott1Iota q A =
      bott1Incl q (A 0 0) * (bottF q * bottG q) + bott1Incl q (A 0 1) * bottF q +
        bott1Incl q (parity q (A 1 0)) * bottG q +
        bott1Incl q (parity q (A 1 1)) * (bottG q * bottF q)) ∧
    (∀ A, bott1Iota q (matTau q A) = transpose (bott1Form q) (bott1Iota q A)) ∧
    (∀ A, bott1Iota q (matSigma q A) = parity (bott1Form q) (bott1Iota q A)) ∧
    (∀ A, bott1Iota q (cliffordAdj q A) = bar (bott1Form q) (bott1Iota q A)) :=
  ⟨bott1Iota_apply q, bott1Iota_tau q, bott1Iota_sigma q, bott1Iota_adj q⟩

end CliffAuto.Clifford
