import CliffAuto.Clifford.Norms

/-!
# `lem:char-poly-vec`: characteristic polynomial of multiplication by a Clifford vector

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L1646-1666.
Main declaration: `CliffAuto.Clifford.char_poly_vec`.

The proof differs from the manuscript's (generic example and irreducibility). It uses the
`ℤ/2`-grading of `Clf(W,q)`. A basis of `W` indexed by a linear order gives a basis of
`Clf(W,q)` indexed by finite subsets `s` (transported from the exterior algebra along
`CliffordAlgebra.changeFormEquiv`), whose element `s` has parity `#s`. Multiplication by an
imaginary vector `w` swaps parity and squares to `-q(w)`, so its matrix has off-diagonal block
form `[[0, B], [C, 0]]` with `BC = -q(w)`. Both blocks have size `2^(n-1)`, and a
block-determinant identity gives the result over any commutative ring.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra Polynomial Module

/-! ### Parity is preserved by `contractLeft` (shifted) and by `changeForm` -/

section Parity

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {Q Q' : QuadraticForm R M}

private theorem zmod2_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p; decide

private theorem zmod2_add_one_add_one (p : ZMod 2) : p + 1 + 1 = p := by
  revert p; decide

theorem ι_mul_mem_evenOdd (m : M) {p : ZMod 2} {y : CliffordAlgebra Q}
    (hy : y ∈ evenOdd Q p) : CliffordAlgebra.ι Q m * y ∈ evenOdd Q (p + 1) := by
  rw [add_comm]; exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m) hy

theorem mul_ι_mem_evenOdd (m : M) {p : ZMod 2} {y : CliffordAlgebra Q}
    (hy : y ∈ evenOdd Q p) : y * CliffordAlgebra.ι Q m ∈ evenOdd Q (p + 1) :=
  SetLike.mul_mem_graded hy (ι_mem_evenOdd_one Q m)

theorem algebraMap_mem_evenOdd_zero (r : R) :
    algebraMap R (CliffordAlgebra Q) r ∈ evenOdd Q 0 :=
  SetLike.algebraMap_mem_graded _ r

/-- Contraction shifts parity by one. -/
theorem contractLeft_mem_evenOdd (d : Module.Dual R M) (p : ZMod 2) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q p) : contractLeft d x ∈ evenOdd Q (p + 1) := by
  have step : ∀ (m₁ m₂ : M) (x : CliffordAlgebra Q), x ∈ evenOdd Q p →
      contractLeft d x ∈ evenOdd Q (p + 1) →
      contractLeft d (CliffordAlgebra.ι Q m₁ * CliffordAlgebra.ι Q m₂ * x) ∈
        evenOdd Q (p + 1) := by
    intro m₁ m₂ x hx ih
    rw [mul_assoc, contractLeft_ι_mul, contractLeft_ι_mul]
    refine sub_mem (Submodule.smul_mem _ _ (ι_mul_mem_evenOdd _ hx)) (ι_mul_mem_evenOdd _ ?_)
    refine sub_mem (Submodule.smul_mem _ _ hx) ?_
    have := ι_mul_mem_evenOdd m₂ ih
    rwa [zmod2_add_one_add_one] at this
  rcases zmod2_cases p with rfl | rfl
  · induction x, hx using even_induction with
    | algebraMap r => rw [contractLeft_algebraMap]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul m₁ m₂ x hx ih => exact step m₁ m₂ x hx ih
  · induction x, hx using odd_induction with
    | ι v => rw [contractLeft_ι]; exact algebraMap_mem_evenOdd_zero _
    | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul m₁ m₂ x hx ih => exact step m₁ m₂ x hx ih

/-- `changeForm` preserves the `ℤ/2`-grading. -/
theorem changeForm_mem_evenOdd {B : LinearMap.BilinForm R M} (h : B.toQuadraticMap = Q' - Q)
    (p : ZMod 2) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q p) :
    changeForm h x ∈ evenOdd Q' p := by
  have step1 : ∀ (m : M) (y : CliffordAlgebra Q) (p : ZMod 2), changeForm h y ∈ evenOdd Q' p →
      changeForm h (CliffordAlgebra.ι Q m * y) ∈ evenOdd Q' (p + 1) := by
    intro m y p hy
    rw [changeForm_ι_mul]
    exact sub_mem (ι_mul_mem_evenOdd _ hy) (contractLeft_mem_evenOdd _ _ hy)
  have step : ∀ (m₁ m₂ : M) (x : CliffordAlgebra Q), changeForm h x ∈ evenOdd Q' p →
      changeForm h (CliffordAlgebra.ι Q m₁ * CliffordAlgebra.ι Q m₂ * x) ∈ evenOdd Q' p := by
    intro m₁ m₂ x ih
    have := step1 m₁ _ _ (step1 m₂ x p ih)
    rwa [zmod2_add_one_add_one, ← mul_assoc] at this
  rcases zmod2_cases p with rfl | rfl
  · induction x, hx using even_induction with
    | algebraMap r => rw [changeForm_algebraMap]; exact algebraMap_mem_evenOdd_zero _
    | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul m₁ m₂ x _ ih => exact step m₁ m₂ x ih
  · induction x, hx using odd_induction with
    | ι v => rw [changeForm_ι]; exact ι_mem_evenOdd_one _ _
    | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul m₁ m₂ x _ ih => exact step m₁ m₂ x ih

end Parity

/-! ### The exterior-algebra basis and parity -/

section ExtBasis

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {I : Type*} [LinearOrder I] (b : Basis I R M)

theorem extBasis_mem (s : Finset I) :
    b.ExteriorAlgebra s ∈ ExteriorAlgebra.exteriorPower R s.card M := by
  rw [ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_range R _ ⟨_, rfl⟩

theorem extBasis_mem_evenOdd (s : Finset I) :
    b.ExteriorAlgebra s ∈ evenOdd (0 : QuadraticForm R M) (s.card : ZMod 2) :=
  Submodule.mem_iSup_of_mem ⟨s.card, rfl⟩ (extBasis_mem b s)

theorem extBasis_repr_of_mem_exteriorPower {k : ℕ} {y : ExteriorAlgebra R M}
    (hy : y ∈ ExteriorAlgebra.exteriorPower R k M) {s : Finset I} (hks : k ≠ s.card) : b.ExteriorAlgebra.repr y s = 0 := by
  rw [Basis.ExteriorAlgebra, Basis.repr_reindex_apply, Set.powersetCard.prodEquiv_symm_apply]
  exact DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ hks hy

theorem extBasis_repr_of_mem_evenOdd {p : ZMod 2} {y : ExteriorAlgebra R M}
    (hy : y ∈ evenOdd (0 : QuadraticForm R M) p) {s : Finset I} (hps : (s.card : ZMod 2) ≠ p) :
    b.ExteriorAlgebra.repr y s = 0 := by
  refine Submodule.iSup_induction _ (motive := fun y => b.ExteriorAlgebra.repr y s = 0) hy
    (fun k y hy => extBasis_repr_of_mem_exteriorPower b hy fun hk => hps (hk ▸ k.2))
    (by simp) (fun y z hy hz => by simp [hy, hz])

end ExtBasis

/-! ### A parity-adapted basis of `Clf(W,q)` -/

section ClfBasis

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {I : Type*} [LinearOrder I] (b : Basis I R W)

theorem toBilin_proof : (q.toBilin b).toQuadraticMap = (0 : QuadraticForm R W) - (-q) := by
  rw [zero_sub, neg_neg, QuadraticMap.toQuadraticMap_toBilin]

/-- The basis of `Clf(W,q)` transported from the standard basis of the exterior algebra along
`CliffordAlgebra.changeFormEquiv`. Its element indexed by `s` has parity `#s`. -/
noncomputable def clfBasis : Basis (Finset I) R (Clf q) :=
  b.ExteriorAlgebra.map (changeFormEquiv (toBilin_proof q b)).symm

theorem clfBasis_mem_evenOdd (s : Finset I) :
    clfBasis q b s ∈ evenOdd (-q) (s.card : ZMod 2) := by
  rw [clfBasis, Basis.map_apply, changeFormEquiv_symm, changeFormEquiv_apply]
  exact changeForm_mem_evenOdd _ _ (extBasis_mem_evenOdd b s)

theorem clfBasis_repr_of_mem_evenOdd {p : ZMod 2} {x : Clf q} (hx : x ∈ evenOdd (-q) p)
    {s : Finset I} (hps : (s.card : ZMod 2) ≠ p) : (clfBasis q b).repr x s = 0 := by
  rw [clfBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    changeFormEquiv_apply]
  exact extBasis_repr_of_mem_evenOdd b (changeForm_mem_evenOdd _ _ hx) hps

include b in
theorem algebraMap_injective_of_basis : Function.Injective (algebraMap R (Clf q)) := by
  intro r s h
  have h' : algebraMap R (ExteriorAlgebra R W) r = algebraMap R (ExteriorAlgebra R W) s := by
    simpa [changeForm_algebraMap] using congrArg (changeForm (toBilin_proof q b)) h
  exact (ExteriorAlgebra.algebraMap_leftInverse W).injective h'

end ClfBasis

section Instances

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

instance instFreeClf [Module.Free R W] : Module.Free R (Clf q) := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R W) := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis (clfBasis q (Module.Free.chooseBasis R W))

instance instFiniteClf [Module.Free R W] [Module.Finite R W] : Module.Finite R (Clf q) := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R W) := linearOrderOfSTO WellOrderingRel
  exact Module.Finite.of_basis (clfBasis q (Module.Free.chooseBasis R W))

end Instances

/-! ### Counting even subsets -/

theorem card_even_finset_eq_card_odd {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) :
    Fintype.card {s : Finset I // (s.card : ZMod 2) = 0} =
      Fintype.card {s : Finset I // ¬(s.card : ZMod 2) = 0} := by
  let f : Finset I → Finset I := fun s => if i₀ ∈ s then s.erase i₀ else insert i₀ s
  have hinv : Function.Involutive f := by
    intro s
    by_cases h : i₀ ∈ s
    · simp [f, h]
    · simp [f, h]
  have hpar : ∀ s : Finset I, (s.card : ZMod 2) = 0 ↔ ¬((f s).card : ZMod 2) = 0 := by
    intro s
    have key : ∀ a b : ZMod 2, a + 1 = b ∨ b + 1 = a → (b = 0 ↔ ¬a = 0) := by decide
    apply key
    by_cases h : i₀ ∈ s
    · left
      have := congrArg (Nat.cast : ℕ → ZMod 2) (Finset.card_erase_add_one h)
      push_cast at this
      simp only [f, h]
      exact this
    · right
      have := congrArg (Nat.cast : ℕ → ZMod 2) (Finset.card_insert_of_notMem h)
      push_cast at this
      simp only [f, h]
      exact this.symm
  exact Fintype.card_congr ((hinv.toPerm f).subtypeEquiv fun s => hpar s)

theorem card_even_finset {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) :
    Fintype.card {s : Finset I // (s.card : ZMod 2) = 0} = 2 ^ (Fintype.card I - 1) := by
  have h1 := card_even_finset_eq_card_odd i₀
  rw [Fintype.card_subtype_compl, Fintype.card_finset] at h1
  have hle := Fintype.card_subtype_le (fun s : Finset I => (s.card : ZMod 2) = 0)
  rw [Fintype.card_finset] at hle
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card I = N + 1 :=
    ⟨Fintype.card I - 1, by have := Fintype.card_pos_iff.mpr ⟨i₀⟩; omega⟩
  rw [hN, pow_succ] at h1 hle
  rw [hN, Nat.add_sub_cancel]
  omega

/-! ### Characteristic polynomial of a parity-swapping matrix -/

theorem charpoly_offdiag {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P]
    (hcard : Fintype.card {i // P i} = Fintype.card {i // ¬P i})
    (N : Matrix ι ι R) (hN : ∀ i j, (P i ↔ P j) → N i j = 0) (c r : R)
    (hNN : N * N = c • (1 : Matrix ι ι R)) :
    (r • (1 : Matrix ι ι R) + N).charpoly = ((X - C r) ^ 2 - C c) ^ Fintype.card {i // P i} := by
  set Y : R[X] := X - C r with hY
  let B : Matrix {i // P i} {i // ¬P i} R := Matrix.of fun i j => N i j
  let C' : Matrix {i // ¬P i} {i // P i} R := Matrix.of fun i j => N i j
  have hBC : B * C' = c • 1 := by
    refine Matrix.ext fun i j => ?_
    have h0 : ∑ k : {k // P k}, N i k * N k j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hN i k (iff_of_true i.2 k.2), zero_mul]
    have hsum := Fintype.sum_subtype_add_sum_subtype P (fun k => N i k * N k j)
    rw [h0, zero_add, ← Matrix.mul_apply, hNN] at hsum
    simp only [B, C', Matrix.mul_apply, Matrix.of_apply]
    rw [hsum]
    by_cases h : i = j
    · subst h; simp
    · have : (i : ι) ≠ j := fun h' => h (Subtype.ext h')
      simp [this, h]
  have hBC' : B.map C * C'.map C = C c • (1 : Matrix {i // P i} {i // P i} R[X]) := by
    rw [← Matrix.map_mul, hBC]
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [h]
  rw [Matrix.charpoly, ← Matrix.det_reindex_self (Equiv.sumCompl P).symm]
  have hK : Matrix.reindex (Equiv.sumCompl P).symm (Equiv.sumCompl P).symm
      (Matrix.charmatrix (r • 1 + N)) =
      Matrix.fromBlocks (Y • 1) (-B.map C) (-C'.map C) (Y • 1) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.sumCompl_apply_inl, Matrix.charmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, hN i j (iff_of_true i.2 j.2), add_zero]
      by_cases hij : i = j
      · subst hij; simp [hY]
      · have : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
        simp [this, hij]
    · have : (i : ι) ≠ j := fun h => j.2 (h ▸ i.2)
      simp [this, B]
    · have : (i : ι) ≠ j := fun h => i.2 (h ▸ j.2)
      simp [this, C']
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.sumCompl_apply_inr, Matrix.charmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₂, hN i j (iff_of_false i.2 j.2), add_zero]
      by_cases hij : i = j
      · subst hij; simp [hY]
      · have : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
        simp [this, hij]
  rw [hK]
  have hprod : Matrix.fromBlocks (Y • 1) (-B.map C) (-C'.map C) (Y • 1) *
      Matrix.fromBlocks (Y • (1 : Matrix {i // P i} {i // P i} R[X])) 0 (C'.map C)
        (1 : Matrix {i // ¬P i} {i // ¬P i} R[X]) =
      Matrix.fromBlocks ((Y ^ 2 - C c) • 1) (-B.map C) 0 (Y • 1) := by
    rw [Matrix.fromBlocks_multiply]
    have e1 : Y • (1 : Matrix {i // P i} {i // P i} R[X]) * Y • 1 + -B.map C * C'.map C =
        (Y ^ 2 - C c) • 1 := by
      rw [Matrix.neg_mul, hBC', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        sub_smul, sq, sub_eq_add_neg]
    rw [e1]
    simp
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Matrix.det_one, mul_one, mul_one,
    mul_one, ← hcard] at hdet
  rw [mul_one] at hdet
  have hm : (Y ^ Fintype.card {i // P i}).Monic := (monic_X_sub_C r).pow _
  exact hm.isRegular.right hdet

/-! ### Characteristic polynomial of a parity-swapping endomorphism of `Clf(W,q)` -/

section Main

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

theorem charpoly_smul_add_of_parity {I : Type*} [LinearOrder I] [Fintype I] [Nonempty I]
    [Module.Free R W] [Module.Finite R W] (b : Basis I R W) (f : Clf q →ₗ[R] Clf q)
    (hf : ∀ (p : ZMod 2) (x : Clf q), x ∈ evenOdd (-q) p → f x ∈ evenOdd (-q) (p + 1))
    (c : R) (hff : ∀ x, f (f x) = c • x) (r : R) :
    (r • LinearMap.id + f).charpoly = ((X - C r) ^ 2 - C c) ^ (2 ^ (Fintype.card I - 1)) := by
  classical
  set β := clfBasis q b
  rw [← LinearMap.charpoly_toMatrix _ β, map_add, map_smul, LinearMap.toMatrix_id,
    ← card_even_finset (Classical.arbitrary I)]
  refine charpoly_offdiag (fun s : Finset I => (s.card : ZMod 2) = 0)
    (card_even_finset_eq_card_odd (Classical.arbitrary I)) _ ?_ c r ?_
  · intro s t hst
    rw [LinearMap.toMatrix_apply]
    have key : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a ≠ b + 1 := by decide
    exact clfBasis_repr_of_mem_evenOdd q b (hf _ _ (clfBasis_mem_evenOdd q b t)) (key _ _ hst)
  · have : f * f = c • LinearMap.id := LinearMap.ext hff
    rw [← LinearMap.toMatrix_mul, this, map_smul, LinearMap.toMatrix_id]

/-- Left multiplication by `r + w` (`r ∈ R`, `w ∈ W`) has characteristic polynomial
`(x² - 2r x + (r² + q(w)))^(2^(n-1))` when `W` is free of rank `n ≥ 1`. -/
theorem charpoly_mulLeft_vec_aux [Module.Free R W] [Module.Finite R W] {n : ℕ}
    (b : Basis (Fin n) R W) (hn : 0 < n) (r : R) (w : W) :
    (LinearMap.mulLeft R (algebraMap R (Clf q) r + clfι q w)).charpoly =
      (X ^ 2 - C (2 * r) * X + C (r ^ 2 + q w)) ^ (2 ^ (n - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hL : LinearMap.mulLeft R (algebraMap R (Clf q) r + clfι q w) =
      r • LinearMap.id + LinearMap.mulLeft R (clfι q w) := by
    ext x; simp [add_mul, Algebra.smul_def]
  rw [hL, charpoly_smul_add_of_parity q b (LinearMap.mulLeft R (clfι q w))
    (fun p x hx => ι_mul_mem_evenOdd w hx) (-q w)
    (fun x => by simp [← mul_assoc, Algebra.smul_def]) r, Fintype.card_fin]
  congr 1
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat]
  ring

/-- Right multiplication by `r + w`; same statement as `charpoly_mulLeft_vec_aux`. -/
theorem charpoly_mulRight_vec_aux [Module.Free R W] [Module.Finite R W] {n : ℕ}
    (b : Basis (Fin n) R W) (hn : 0 < n) (r : R) (w : W) :
    (LinearMap.mulRight R (algebraMap R (Clf q) r + clfι q w)).charpoly =
      (X ^ 2 - C (2 * r) * X + C (r ^ 2 + q w)) ^ (2 ^ (n - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hL : LinearMap.mulRight R (algebraMap R (Clf q) r + clfι q w) =
      r • LinearMap.id + LinearMap.mulRight R (clfι q w) := by
    ext x; simp [mul_add, Algebra.smul_def, Algebra.commutes]
  rw [hL, charpoly_smul_add_of_parity q b (LinearMap.mulRight R (clfι q w))
    (fun p x hx => mul_ι_mem_evenOdd w hx) (-q w)
    (fun x => by simp [mul_assoc, Algebra.smul_def, Algebra.commutes]) r,
    Fintype.card_fin]
  congr 1
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat]
  ring

/-- `lem:char-poly-vec` (`cliff-revised-revision-01-auto.tex`, L1646-1651):
let `v` be a Clifford vector with `v ∉ R` (as in `lem:norms-of-vectors`). Then the
characteristic polynomial of the `R`-linear endomorphism of `Clf(W,q)` given by left, and by
right, multiplication by `v` is `(x^2 - (trd v) x + nrd v)^(2^(n-1))`, where `n` is the rank
of `W`.

Conventions and divergences:
* "`W` of rank `n`" is formalized as: `W` is free with a basis indexed by `Fin n`. The
  section's standing assumption (L1224) is only "projective of finite constant rank"; Mathlib's
  `LinearMap.charpoly` is defined only for finite free modules, so this is a special case.
  (`Module.Free`/`Module.Finite` are also assumed as instances; they follow from `b`.)
* `trd v`, `nrd v ∈ Clf(W,q)` are given as images of `t, m ∈ R` (`ht`, `hm`), as in
  `minpoly_of_vec`; such `t, m` exist by `trd_vec`, `nrd_vec`.
* The proof is NOT the paper's (generic example plus irreducibility): it uses the
  `ℤ/2`-grading. Multiplication by an imaginary vector `w` swaps the even and odd parts, each
  free of rank `2^(n-1)`, and squares to `-q(w)`; a block-determinant computation follows.
  It works over every commutative ring, with no hypothesis on `2`.
* The hypothesis `v ∉ R` is only used to get `n ≥ 1`; see `charpoly_mulLeft_vec_aux`
  for the version with `0 < n` and no condition on `v`.
* Paper convention `Clf q = CliffordAlgebra (-q)`. -/
theorem char_poly_vec [Module.Free R W] [Module.Finite R W] {n : ℕ} (b : Basis (Fin n) R W)
    {v : Clf q} (hv : v ∈ Vec q) (hvR : ¬ IsScalar q v) {t m : R}
    (ht : trd q v = algebraMap R (Clf q) t) (hm : nrd q v = algebraMap R (Clf q) m) :
    (LinearMap.mulLeft R v).charpoly = (X ^ 2 - C t * X + C m) ^ (2 ^ (n - 1)) ∧
      (LinearMap.mulRight R v).charpoly = (X ^ 2 - C t * X + C m) ^ (2 ^ (n - 1)) := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).mp hv
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · refine absurd ⟨r, ?_⟩ hvR
      have : w = 0 := b.repr.injective (Subsingleton.elim _ _)
      simp [this]
    · exact h
  have hinj := algebraMap_injective_of_basis q b
  have ht' : t = 2 * r := hinj (ht.symm.trans (trd_vec q r w))
  have hm' : m = r ^ 2 + q w := hinj (hm.symm.trans (nrd_vec q r w))
  subst ht' hm'
  exact ⟨charpoly_mulLeft_vec_aux q b hn r w, charpoly_mulRight_vec_aux q b hn r w⟩

end Main

end CliffAuto.Clifford
