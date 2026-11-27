import Mathlib

/-!
# §15: the automorphisms `μ_χ` of `O(p,q)` (`prop:easy-auts`, `cor:outer-auts`)

Target: `cliff-revised-revision-01-auto.tex`, §15 (`sec:relation-to-known`),
`prop:easy-auts` (line 7297) and `cor:outer-auts` (line 7307).

## Model

* `O(p,q)` is `Orth (Fin p) (Fin q)`: the subgroup of `GL (Fin p ⊕ Fin q) ℝ` of matrices `g`
  with `gᵀ J g = J`, where `J = Jm o n` (as `Matrix.indefiniteDiagonal`) is `diag(1,…,1,-1,…,-1)`
  (`p` ones, `q` minus ones). We work with general finite index types `o, n`.
* A character `O(p,q) → {±1}` is a group homomorphism `Orth o n →* ℤˣ`.
  The scalar `χ(g) ∈ {±1}` acts on `g` through `scal : ℤˣ →* Orth o n`, `u ↦ u • 1`.
* `Out G` is `MulAut G ⧸ (@MulAut.conj G _).range` (inner automorphisms are normal).

## Divergence (definition of `det_p`, `det_q`)

The paper defines `det_p, det_q` as the extension to `O(p,q)` of
`(M_p, M_q) ↦ det M_p, det M_q` on the maximal compact `O(p) × O(q)`, via the component group
(Hochschild). We instead define them concretely:
`detP g = sign (det g₁₁)` and `detQ g = sign (det g₂₂)`, where `g₁₁` (`p × p`) and `g₂₂`
(`q × q`) are the diagonal blocks. We prove these are homomorphisms (`detP`, `detQ` below:
the blocks are invertible and the sign is constant along a path, by the intermediate value
theorem), and that on block-diagonal elements they are `det M_p`, `det M_q`
(`detP_blockDiag`, `detQ_blockDiag`). We do not prove the component-group description.
`detC g = sign (det g)`, which equals `det g` (`detC_coe`).

## Divergence (form of `cor:outer-auts`)

The paper writes `Out(O(p,q)) ⊇ {…}`. We formalize the content of the proof: each listed
class is an element of `Out`, and the listed classes are pairwise distinct (in particular
`≠ 1`). The `CasesLarge` Clifford-algebra model files are not needed and not imported.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) working
for Taylor Dupuy, on 2026-11-10. Every step is checked by the Lean kernel. Mathematical
responsibility stays with the human authors. No human has yet reviewed this formalization.
-/

namespace CliffAuto.Auts

open Matrix Set

noncomputable section

variable {o n : Type*} [Fintype o] [Fintype n] [DecidableEq o] [DecidableEq n]

/-- `J = diag(1_o, -1_n)`, the Gram matrix of the standard form of signature `(p,q)`
(same as Mathlib's `LieAlgebra.Orthogonal.indefiniteDiagonal`). -/
def Jm (o n : Type*) [DecidableEq o] [DecidableEq n] : Matrix (o ⊕ n) (o ⊕ n) ℝ :=
  diagonal (Sum.elim (fun _ => 1) fun _ => -1)

theorem orth_mul {A B : Matrix (o ⊕ n) (o ⊕ n) ℝ} (ha : Aᵀ * Jm o n * A = Jm o n)
    (hb : Bᵀ * Jm o n * B = Jm o n) : (A * B)ᵀ * Jm o n * (A * B) = Jm o n := by
  rw [transpose_mul]
  calc Bᵀ * Aᵀ * Jm o n * (A * B) = Bᵀ * (Aᵀ * Jm o n * A) * B := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

theorem orth_inv {A A' : Matrix (o ⊕ n) (o ⊕ n) ℝ} (ha : Aᵀ * Jm o n * A = Jm o n)
    (h2 : A * A' = 1) : A'ᵀ * Jm o n * A' = Jm o n := by
  conv_lhs => rw [← ha]
  calc A'ᵀ * (Aᵀ * Jm o n * A) * A' = (A * A')ᵀ * Jm o n * (A * A') := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp

/-- The indefinite orthogonal group `O(p,q)` of `J = diag(1_o, -1_n)`, inside `GL`. -/
def Orth (o n : Type*) [Fintype o] [Fintype n] [DecidableEq o] [DecidableEq n] :
    Subgroup (GL (o ⊕ n) ℝ) where
  carrier := {g | (g.val)ᵀ * Jm o n * g.val = Jm o n}
  one_mem' := by simp
  mul_mem' := fun ha hb => orth_mul ha hb
  inv_mem' := fun {a} ha => orth_inv ha (Units.mul_inv a)

/-- The underlying matrix of an element of `O(p,q)`. -/
abbrev mat (g : Orth o n) : Matrix (o ⊕ n) (o ⊕ n) ℝ := ((g : GL (o ⊕ n) ℝ) : Matrix _ _ ℝ)

theorem mat_mul (g h : Orth o n) : mat (g * h) = mat g * mat h := rfl
theorem mat_one : mat (1 : Orth o n) = 1 := rfl
theorem mat_inv_mul (g : Orth o n) : mat g⁻¹ * mat g = 1 := Units.inv_mul (g : GL (o ⊕ n) ℝ)
theorem mat_mul_inv (g : Orth o n) : mat g * mat g⁻¹ = 1 := Units.mul_inv (g : GL (o ⊕ n) ℝ)
theorem mat_mem (g : Orth o n) : (mat g)ᵀ * Jm o n * mat g =
    Jm o n := g.2

theorem ext_mat {g h : Orth o n} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- The scalars `±I`, as a homomorphism `ℤˣ →* O(p,q)`. -/
def scal : ℤˣ →* Orth o n where
  toFun u := ⟨⟨((u : ℤ) : ℝ) • 1, ((u : ℤ) : ℝ) • 1,
    by rw [smul_mul_smul_comm, unit_sq]; simp, by rw [smul_mul_smul_comm, unit_sq]; simp⟩, by
      show (((u : ℤ) : ℝ) • (1 : Matrix (o ⊕ n) (o ⊕ n) ℝ))ᵀ * _ * (((u : ℤ) : ℝ) • 1) = _
      rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, unit_sq, one_smul]⟩
  map_one' := ext_mat (by show (((1 : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (o ⊕ n) (o ⊕ n) ℝ) = 1; simp)
  map_mul' u v := ext_mat (by
    show (((u * v : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (o ⊕ n) (o ⊕ n) ℝ) =
      (((u : ℤ) : ℝ) • 1) * (((v : ℤ) : ℝ) • 1)
    rw [smul_mul_smul_comm, Units.val_mul, Int.cast_mul, Matrix.one_mul])

theorem mat_scal (u : ℤˣ) : mat (scal u : Orth o n) = ((u : ℤ) : ℝ) • 1 := rfl

theorem scal_comm (u : ℤˣ) (g : Orth o n) : scal u * g = g * scal u :=
  ext_mat (by rw [mat_mul, mat_mul, mat_scal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one])

/-- The element `-I_{p+q}`. -/
abbrev negOne : Orth o n := scal (-1)

theorem mat_negOne : mat (negOne : Orth o n) = -1 := by
  rw [mat_scal]; simp

theorem char_scal (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1) (u : ℤˣ) : χ (scal u) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · exact hχ

/-- `μ_χ(g) = χ(g) g`, packaged as an automorphism (it is an involution). -/
def mu (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1) : MulAut (Orth o n) where
  toFun g := scal (χ g) * g
  invFun g := scal (χ g) * g
  left_inv g := by
    show scal (χ (scal (χ g) * g)) * (scal (χ g) * g) = g
    rw [map_mul, char_scal χ hχ, one_mul, ← mul_assoc, ← map_mul, Int.units_mul_self,
      map_one, one_mul]
  right_inv g := by
    show scal (χ (scal (χ g) * g)) * (scal (χ g) * g) = g
    rw [map_mul, char_scal χ hχ, one_mul, ← mul_assoc, ← map_mul, Int.units_mul_self,
      map_one, one_mul]
  map_mul' g h := by
    show scal (χ (g * h)) * (g * h) = scal (χ g) * g * (scal (χ h) * h)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (scal (χ h)) g h, scal_comm (χ h) g]
    simp only [mul_assoc]

theorem mu_apply (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1) (g : Orth o n) :
    mu χ hχ g = scal (χ g) * g := rfl

/-- **`prop:easy-auts`** (auto tex, line 7297).

"Let `χ: O(p,q) → {±1}` be a character and define `μ_χ: O(p,q) → O(p,q)` by
`μ_χ(g) = χ(g) g`. If `χ(-I_{p+q}) = 1`, then `μ_χ` is an automorphism of `O(p,q)`."

Here `O(p,q) = Orth (Fin p) (Fin q)`; the statement is proved for arbitrary finite index
types `o, n`. A character is any group homomorphism to `ℤˣ = {±1}`. The automorphism is
`mu χ hχ`; its underlying matrix is `χ(g) • g`. No divergence beyond the model. -/
theorem easy_auts (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1) :
    ∃ φ : MulAut (Orth o n), ∀ g, mat (φ g) = ((χ g : ℤ) : ℝ) • mat g :=
  ⟨mu χ hχ, fun g => by
    rw [mu_apply, mat_mul, mat_scal, Matrix.smul_mul, Matrix.one_mul]⟩

theorem mu_mul (χ χ' : Orth o n →* ℤˣ) (hχ : χ negOne = 1) (hχ' : χ' negOne = 1) :
    mu χ hχ * mu χ' hχ' = mu (χ * χ') (by simp [hχ, hχ']) := by
  ext1 g
  rw [MulAut.mul_apply, mu_apply, mu_apply, mu_apply, map_mul, char_scal χ hχ, one_mul,
    MonoidHom.mul_apply, map_mul, mul_assoc]

theorem mu_inv (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1) : (mu χ hχ)⁻¹ = mu χ hχ := by
  ext1 g; rfl

/-! ### The characters -/

/-- The sign of a real number, in `ℤˣ` (`sgnU 0 = -1`, never used at `0`). -/
def sgnU (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

theorem sgnU_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgnU (x * y) = sgnU x * sgnU y := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · simp [sgnU, mul_pos_of_neg_of_neg hx hy, hx.not_gt, hy.not_gt]
  · simp [sgnU, (mul_neg_of_neg_of_pos hx hy).not_gt, hx.not_gt, hy]
  · simp [sgnU, (mul_neg_of_pos_of_neg hx hy).not_gt, hx, hy.not_gt]
  · simp [sgnU, mul_pos hx hy, hx, hy]

theorem sgnU_one : sgnU 1 = 1 := by simp [sgnU]
theorem sgnU_neg_one : sgnU (-1) = -1 := by simp [sgnU]

/-- The four blocks of `g`. -/
abbrev b11 (g : Orth o n) : Matrix o o ℝ := (mat g).submatrix Sum.inl Sum.inl
abbrev b12 (g : Orth o n) : Matrix o n ℝ := (mat g).submatrix Sum.inl Sum.inr
abbrev b21 (g : Orth o n) : Matrix n o ℝ := (mat g).submatrix Sum.inr Sum.inl
abbrev b22 (g : Orth o n) : Matrix n n ℝ := (mat g).submatrix Sum.inr Sum.inr

theorem b11_mul (g h : Orth o n) : b11 (g * h) = b11 g * b11 h + b12 g * b21 h := by
  ext i j; simp [mat_mul, Matrix.mul_apply, Fintype.sum_sum_type]

theorem b22_mul (g h : Orth o n) : b22 (g * h) = b22 g * b22 h + b21 g * b12 h := by
  ext i j; simp [mat_mul, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]

/-- The quadratic form `Q(v) = vᵀ J v`. -/
def Q (v : o ⊕ n → ℝ) : ℝ := v ⬝ᵥ (Jm o n *ᵥ v)

theorem Q_elim (a : o → ℝ) (b : n → ℝ) : Q (Sum.elim a b) = a ⬝ᵥ a - b ⬝ᵥ b := by
  simp [Q, Jm, dotProduct, Fintype.sum_sum_type, mulVec_diagonal,
    sub_eq_add_neg]

theorem Q_pres (g : Orth o n) (v : o ⊕ n → ℝ) : Q (mat g *ᵥ v) = Q v := by
  have key : ∀ (A : Matrix (o ⊕ n) (o ⊕ n) ℝ) (v w : o ⊕ n → ℝ),
      (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := fun A v w => by
    rw [dotProduct_mulVec, vecMul_transpose]
  unfold Q
  rw [key, mulVec_mulVec, mulVec_mulVec, mat_mem]

theorem mulVec_elim (g : Orth o n) (a : o → ℝ) (b : n → ℝ) :
    mat g *ᵥ Sum.elim a b =
      Sum.elim (b11 g *ᵥ a + b12 g *ᵥ b) (b21 g *ᵥ a + b22 g *ᵥ b) := by
  funext k
  cases k <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Block form of `Q(g v) = Q(v)`. -/
theorem iso (g : Orth o n) (a : o → ℝ) (b : n → ℝ) :
    (b11 g *ᵥ a + b12 g *ᵥ b) ⬝ᵥ (b11 g *ᵥ a + b12 g *ᵥ b) -
      (b21 g *ᵥ a + b22 g *ᵥ b) ⬝ᵥ (b21 g *ᵥ a + b22 g *ᵥ b) = a ⬝ᵥ a - b ⬝ᵥ b := by
  rw [← Q_elim, ← Q_elim, ← mulVec_elim, Q_pres]

theorem dsq_nonneg {m : Type*} [Fintype m] (v : m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dsq_pos {m : Type*} [Fintype m] {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dsq_nonneg v) (fun h => hv (dotProduct_self_eq_zero.mp h.symm))

theorem dsq_smul {m : Type*} [Fintype m] (t : ℝ) (v : m → ℝ) :
    (t • v) ⬝ᵥ (t • v) = t * t * (v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The sign of a determinant is constant along `A + t B`, `t ∈ [0,1]`, if it never vanishes. -/
theorem sgn_path {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (A + t • B).det ≠ 0) : sgnU (A + B).det = sgnU A.det := by
  set f : ℝ → ℝ := fun t => (A + t • B).det with hf
  have hc : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h0 : f 0 ≠ 0 := h 0 (by simp)
  have h1 : f 1 ≠ 0 := h 1 (by simp)
  have e0 : f 0 = A.det := by simp [hf]
  have e1 : f 1 = (A + B).det := by simp [hf]
  rw [← e0, ← e1]
  have ivt := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
  have ivt' := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
  rcases h0.lt_or_gt with a0 | a0 <;> rcases h1.lt_or_gt with a1 | a1
  · simp [sgnU, a0.not_gt, a1.not_gt]
  · obtain ⟨t, ht, hft⟩ := ivt ⟨a0.le, a1.le⟩
    exact absurd hft (h t ht)
  · obtain ⟨t, ht, hft⟩ := ivt' ⟨a1.le, a0.le⟩
    exact absurd hft (h t ht)
  · simp [sgnU, a0, a1]

theorem path11_ne (g h : Orth o n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (b11 g * b11 h + t • (b12 g * b21 h)).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hab : b11 g *ᵥ (b11 h *ᵥ w) + b12 g *ᵥ (t • (b21 h *ᵥ w)) = 0 := by
    rw [← hw, add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
  have h1 := iso g (b11 h *ᵥ w) (t • (b21 h *ᵥ w))
  rw [hab, dsq_smul] at h1
  have h2 := iso h w 0
  simp only [mulVec_zero, add_zero, dotProduct_zero, sub_zero] at h1 h2
  have hw' := dsq_pos hw0
  have hd := dsq_nonneg (b21 g *ᵥ (b11 h *ᵥ w) + b22 g *ᵥ (t • (b21 h *ᵥ w)))
  have hx := dsq_nonneg (b21 h *ᵥ w)
  have ht2 : t * t ≤ 1 := by nlinarith [ht.1, ht.2]
  simp only [zero_sub] at h1
  nlinarith

theorem path22_ne (g h : Orth o n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (b22 g * b22 h + t • (b21 g * b12 h)).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hab : b21 g *ᵥ (t • (b12 h *ᵥ w)) + b22 g *ᵥ (b22 h *ᵥ w) = 0 := by
    rw [← hw, add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec, add_comm]
  have h1 := iso g (t • (b12 h *ᵥ w)) (b22 h *ᵥ w)
  rw [hab, dsq_smul] at h1
  have h2 := iso h 0 w
  simp only [mulVec_zero, zero_add, dotProduct_zero, zero_sub] at h1 h2
  have hw' := dsq_pos hw0
  have hc := dsq_nonneg (b11 g *ᵥ (t • (b12 h *ᵥ w)) + b12 g *ᵥ (b22 h *ᵥ w))
  have hx := dsq_nonneg (b12 h *ᵥ w)
  have ht2 : t * t ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith

/-- `det_p(g) = sign det g₁₁` (see the divergence note in the module docstring). -/
def detP : Orth o n →* ℤˣ where
  toFun g := sgnU (b11 g).det
  map_one' := by
    show sgnU ((1 : Matrix (o ⊕ n) (o ⊕ n) ℝ).submatrix Sum.inl Sum.inl).det = 1
    rw [submatrix_one _ Sum.inl_injective, det_one, sgnU_one]
  map_mul' g h := by
    show sgnU (b11 (g * h)).det = sgnU (b11 g).det * sgnU (b11 h).det
    have h0 := path11_ne g h 0 (by simp)
    rw [zero_smul, add_zero, det_mul] at h0
    have := sgn_path (fun t ht => path11_ne g h t ht)
    rw [b11_mul, this, det_mul]
    exact sgnU_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)

/-- `det_q(g) = sign det g₂₂` (see the divergence note in the module docstring). -/
def detQ : Orth o n →* ℤˣ where
  toFun g := sgnU (b22 g).det
  map_one' := by
    show sgnU ((1 : Matrix (o ⊕ n) (o ⊕ n) ℝ).submatrix Sum.inr Sum.inr).det = 1
    rw [submatrix_one _ Sum.inr_injective, det_one, sgnU_one]
  map_mul' g h := by
    show sgnU (b22 (g * h)).det = sgnU (b22 g).det * sgnU (b22 h).det
    have h0 := path22_ne g h 0 (by simp)
    rw [zero_smul, add_zero, det_mul] at h0
    have := sgn_path (fun t ht => path22_ne g h t ht)
    rw [b22_mul, this, det_mul]
    exact sgnU_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)

theorem det_ne_zero (g : Orth o n) : (mat g).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (mat_mul_inv g)
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

/-- `det(g)`, as a character (it equals `det g`, see `detC_coe`). -/
def detC : Orth o n →* ℤˣ where
  toFun g := sgnU (mat g).det
  map_one' := by
    show sgnU (1 : Matrix (o ⊕ n) (o ⊕ n) ℝ).det = 1
    rw [det_one, sgnU_one]
  map_mul' g h := by
    show sgnU (mat (g * h)).det = sgnU (mat g).det * sgnU (mat h).det
    rw [mat_mul, det_mul]
    exact sgnU_mul (det_ne_zero g) (det_ne_zero h)

theorem det_J_ne : (Jm o n).det ≠ 0 := by
  simp [Jm, det_diagonal]

theorem detC_coe (g : Orth o n) : (((detC g : ℤˣ) : ℤ) : ℝ) = (mat g).det := by
  have h := congrArg Matrix.det (mat_mem g)
  rw [det_mul, det_mul, det_transpose] at h
  have hsq : (mat g).det * (mat g).det = 1 := by
    have h' : ((mat g).det * (mat g).det - 1) * (Jm o n).det = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h' | h'
    · linarith
    · exact absurd h' det_J_ne
  have : (mat g).det = 1 ∨ (mat g).det = -1 := by
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]
  show (((sgnU (mat g).det : ℤˣ) : ℤ) : ℝ) = _
  rcases this with h | h
  · rw [h, sgnU_one]; simp
  · rw [h, sgnU_neg_one]; simp

/-- On a block-diagonal element `(M_p, M_q)`, `det_p` is `det M_p`. -/
theorem detP_blockDiag (g : Orth o n) (_h12 : b12 g = 0) (h21 : b21 g = 0) :
    (((detP g : ℤˣ) : ℤ) : ℝ) = (b11 g).det := by
  have hb : (b11 g)ᵀ * b11 g = 1 := by
    have := congrArg (fun M => M.submatrix Sum.inl Sum.inl) (mat_mem g)
    have e21 : ∀ i j, mat g (Sum.inr i) (Sum.inl j) = 0 := fun i j => by
      simpa using congrFun (congrFun h21 i) j
    ext i j
    have := congrFun (congrFun this i) j
    simpa [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_mul, Fintype.sum_sum_type, Jm,
      e21, Matrix.one_apply, Matrix.diagonal_apply] using this
  have hsq : (b11 g).det * (b11 g).det = 1 := by
    have := congrArg Matrix.det hb
    rwa [det_mul, det_transpose, det_one] at this
  show (((sgnU (b11 g).det : ℤˣ) : ℤ) : ℝ) = _
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · rw [h, sgnU_one]; simp
  · rw [h, sgnU_neg_one]; simp

/-- On a block-diagonal element `(M_p, M_q)`, `det_q` is `det M_q`. -/
theorem detQ_blockDiag (g : Orth o n) (h12 : b12 g = 0) (_h21 : b21 g = 0) :
    (((detQ g : ℤˣ) : ℤ) : ℝ) = (b22 g).det := by
  have hb : (b22 g)ᵀ * b22 g = 1 := by
    have := congrArg (fun M => M.submatrix Sum.inr Sum.inr) (mat_mem g)
    have e12 : ∀ i j, mat g (Sum.inl i) (Sum.inr j) = 0 := fun i j => by
      simpa using congrFun (congrFun h12 i) j
    ext i j
    have := congrFun (congrFun this i) j
    simp [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type, Jm,
      e12, Matrix.diagonal_apply] at this
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.one_apply]
    split_ifs at this ⊢ <;> linarith
  have hsq : (b22 g).det * (b22 g).det = 1 := by
    have := congrArg Matrix.det hb
    rwa [det_mul, det_transpose, det_one] at this
  show (((sgnU (b22 g).det : ℤˣ) : ℤ) : ℝ) = _
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · rw [h, sgnU_one]; simp
  · rw [h, sgnU_neg_one]; simp

/-! ### Values on `-I` -/

theorem sgnU_neg_one_pow (k : ℕ) (hk : Even k) : sgnU ((-1) ^ k) = 1 := by
  rw [hk.neg_one_pow, sgnU_one]

theorem detP_negOne (hp : Even (Fintype.card o)) : detP (negOne : Orth o n) = 1 := by
  show sgnU ((mat negOne).submatrix Sum.inl Sum.inl).det = 1
  rw [mat_negOne, show (-(1 : Matrix (o ⊕ n) (o ⊕ n) ℝ)).submatrix Sum.inl Sum.inl = -1 by
    ext i j; simp [Matrix.one_apply], det_neg, det_one, mul_one,
    sgnU_neg_one_pow _ hp]

theorem detQ_negOne (hq : Even (Fintype.card n)) : detQ (negOne : Orth o n) = 1 := by
  show sgnU ((mat negOne).submatrix Sum.inr Sum.inr).det = 1
  rw [mat_negOne, show (-(1 : Matrix (o ⊕ n) (o ⊕ n) ℝ)).submatrix Sum.inr Sum.inr = -1 by
    ext i j; simp [Matrix.one_apply], det_neg, det_one, mul_one,
    sgnU_neg_one_pow _ hq]

theorem detC_negOne (h : Even (Fintype.card o + Fintype.card n)) :
    detC (negOne : Orth o n) = 1 := by
  show sgnU (mat negOne).det = 1
  rw [mat_negOne, det_neg, det_one, mul_one, Fintype.card_sum, sgnU_neg_one_pow _ h]

/-! ### Reflections in basis vectors -/

/-- The signs of the reflection in the `i`-th basis vector. -/
def rd (i : o ⊕ n) : o ⊕ n → ℝ := fun k => if k = i then -1 else 1

omit [Fintype o] [Fintype n] in
theorem rd_sq (i k : o ⊕ n) : rd i k * rd i k = 1 := by
  unfold rd; split_ifs <;> norm_num

/-- The reflection in the `i`-th basis vector `e_i` (`Q(e_i) = ±1`). -/
def refl (i : o ⊕ n) : Orth o n :=
  ⟨⟨diagonal (rd i), diagonal (rd i), by rw [diagonal_mul_diagonal]; simp [rd_sq],
    by rw [diagonal_mul_diagonal]; simp [rd_sq]⟩, by
      show (diagonal (rd i))ᵀ * Jm o n * diagonal (rd i) = _
      rw [diagonal_transpose, Jm, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext k
      calc rd i k * _ * rd i k = (rd i k * rd i k) * Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) k :=
            by ring
        _ = _ := by rw [rd_sq, one_mul]⟩

theorem mat_refl (i : o ⊕ n) : mat (refl i) = diagonal (rd i) := rfl

theorem sgnU_prod_rd (i : o ⊕ n) : sgnU (∏ k, rd i k) = -1 := by
  have : ∏ k, rd i k = -1 := by simp [rd, Finset.prod_ite_eq']
  rw [this, sgnU_neg_one]

theorem detC_refl (i : o ⊕ n) : detC (refl i) = -1 := by
  show sgnU (mat (refl i)).det = -1
  rw [mat_refl, det_diagonal, sgnU_prod_rd]

theorem detP_refl_inl (a : o) : detP (refl (Sum.inl a) : Orth o n) = -1 := by
  show sgnU ((mat (refl (Sum.inl a))).submatrix Sum.inl Sum.inl).det = -1
  rw [mat_refl, submatrix_diagonal _ _ Sum.inl_injective, det_diagonal]
  have : ∏ x, (rd (Sum.inl a : o ⊕ n) ∘ Sum.inl) x = -1 := by
    simp [rd, Finset.prod_ite_eq']
  rw [this, sgnU_neg_one]

theorem detP_refl_inr (b : n) : detP (refl (Sum.inr b) : Orth o n) = 1 := by
  show sgnU ((mat (refl (Sum.inr b))).submatrix Sum.inl Sum.inl).det = 1
  rw [mat_refl, submatrix_diagonal _ _ Sum.inl_injective, det_diagonal]
  have : ∏ x, (rd (Sum.inr b : o ⊕ n) ∘ Sum.inl) x = 1 := by simp [rd]
  rw [this, sgnU_one]

theorem detQ_refl_inr (b : n) : detQ (refl (Sum.inr b) : Orth o n) = -1 := by
  show sgnU ((mat (refl (Sum.inr b))).submatrix Sum.inr Sum.inr).det = -1
  rw [mat_refl, submatrix_diagonal _ _ Sum.inr_injective, det_diagonal]
  have : ∏ x, (rd (Sum.inr b : o ⊕ n) ∘ Sum.inr) x = -1 := by
    simp [rd, Finset.prod_ite_eq']
  rw [this, sgnU_neg_one]

theorem detQ_refl_inl (a : o) : detQ (refl (Sum.inl a) : Orth o n) = 1 := by
  show sgnU ((mat (refl (Sum.inl a))).submatrix Sum.inr Sum.inr).det = 1
  rw [mat_refl, submatrix_diagonal _ _ Sum.inr_injective, det_diagonal]
  have : ∏ x, (rd (Sum.inl a : o ⊕ n) ∘ Sum.inr) x = 1 := by simp [rd]
  rw [this, sgnU_one]

/-! ### Outer automorphisms -/

instance innerNormal (G : Type*) [Group G] : (@MulAut.conj G _).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ φ
    refine ⟨φ g, ?_⟩
    ext x
    simp [MulAut.conj_apply, MulAut.mul_apply]

/-- The outer automorphism group `Out G = Aut G / Inn G`. -/
abbrev Out (G : Type*) [Group G] := MulAut G ⧸ (@MulAut.conj G _).range

theorem Q_single_inl (a : o) : Q (Pi.single (Sum.inl a) 1 : o ⊕ n → ℝ) = 1 := by
  have : (Pi.single (Sum.inl a) 1 : o ⊕ n → ℝ) = Sum.elim (Pi.single a 1) (0 : n → ℝ) := by
    funext k; cases k <;> simp [Pi.single_apply]
  rw [this, Q_elim]; simp

theorem Q_single_inr (b : n) : Q (Pi.single (Sum.inr b) 1 : o ⊕ n → ℝ) = -1 := by
  have : (Pi.single (Sum.inr b) 1 : o ⊕ n → ℝ) = Sum.elim (0 : o → ℝ) (Pi.single b 1) := by
    funext k; cases k <;> simp [Pi.single_apply]
  rw [this, Q_elim]; simp

theorem Q_split (v : o ⊕ n → ℝ) :
    Q v = (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) - (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
  rw [← Q_elim]; congr 1; funext k; cases k <;> rfl

/-- The key step of `cor:outer-auts`: if `χ(-I) = 1` and `χ(r) = -1` for the reflection `r`
in a basis vector, then `μ_χ` is not inner (`p, q ≥ 1`). -/
theorem mu_not_inner [Nonempty o] [Nonempty n] (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1)
    (i : o ⊕ n) (hr : χ (refl i) = -1) : mu χ hχ ∉ (@MulAut.conj (Orth o n) _).range := by
  rintro ⟨h, hh⟩
  have key : mat h * mat (refl i) * mat h⁻¹ = -mat (refl i) := by
    have := congrArg mat (DFunLike.congr_fun hh (refl i))
    rw [MulAut.conj_apply, mu_apply, hr, mat_mul, mat_mul, mat_mul, mat_scal] at this
    rw [this]; simp
  -- trace argument: `card (o ⊕ n) = 2`
  have htr : (mat (refl i)).trace = 0 := by
    have := congrArg Matrix.trace key
    rw [trace_mul_comm, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul, trace_neg] at this
    linarith
  have hcard : (Fintype.card o : ℝ) + Fintype.card n = 2 := by
    rw [mat_refl, trace_diagonal] at htr
    have : ∑ k, rd i k = ∑ k : o ⊕ n, (1 : ℝ) - ∑ k : o ⊕ n, (if k = i then (2 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext k; unfold rd; split_ifs <;> norm_num
    rw [this] at htr
    simp [Fintype.card_sum] at htr
    linarith
  have ho1 : Fintype.card o = 1 := by
    have := Fintype.card_pos (α := o); have := Fintype.card_pos (α := n)
    have : Fintype.card o + Fintype.card n = 2 := by exact_mod_cast hcard
    omega
  have hn1 : Fintype.card n = 1 := by
    have := Fintype.card_pos (α := n)
    have : Fintype.card o + Fintype.card n = 2 := by exact_mod_cast hcard
    omega
  -- `h e_i` is fixed by `r`, so its `i`-th coordinate vanishes
  have hcomm : mat h * mat (refl i) = -(mat (refl i) * mat h) := by
    have := congrArg (· * mat h) key
    simp only [Matrix.mul_assoc, mat_inv_mul, Matrix.mul_one] at this
    rw [this, Matrix.neg_mul]
  set e : o ⊕ n → ℝ := Pi.single i 1
  set v := mat h *ᵥ e
  have hre : mat (refl i) *ᵥ e = -e := by
    funext k; rw [mat_refl, mulVec_diagonal]
    by_cases hk : k = i
    · subst hk; simp [e, rd]
    · simp [e, rd, hk]
  have hv : mat (refl i) *ᵥ v = v := by
    have := congrArg (· *ᵥ e) hcomm
    simp only [← mulVec_mulVec, hre, mulVec_neg, neg_mulVec] at this
    exact (neg_inj.mp this).symm
  have hvi : v i = 0 := by
    have := congrFun hv i
    rw [mat_refl, mulVec_diagonal] at this
    simp [rd] at this
    linarith
  have hQ : Q v = Q e := Q_pres h e
  rw [Q_split v] at hQ
  cases i with
  | inl a =>
    have : (v ∘ Sum.inl) = 0 := by
      funext x
      have : x = a := (Fintype.card_le_one_iff.mp ho1.le) x a
      subst this; simpa using hvi
    rw [Q_single_inl, this] at hQ
    have := dsq_nonneg (v ∘ Sum.inr)
    simp at hQ; linarith
  | inr b =>
    have : (v ∘ Sum.inr) = 0 := by
      funext y
      have : y = b := (Fintype.card_le_one_iff.mp hn1.le) y b
      subst this; simpa using hvi
    rw [Q_single_inr, this] at hQ
    have := dsq_nonneg (v ∘ Sum.inl)
    simp at hQ; linarith

theorem class_ne [Nonempty o] [Nonempty n] (χ χ' : Orth o n →* ℤˣ) (hχ : χ negOne = 1)
    (hχ' : χ' negOne = 1) (i : o ⊕ n) (hr : χ (refl i) * χ' (refl i) = -1) :
    (QuotientGroup.mk (mu χ hχ) : Out (Orth o n)) ≠ QuotientGroup.mk (mu χ' hχ') := by
  rw [Ne, QuotientGroup.eq, mu_inv, mu_mul]
  exact mu_not_inner _ _ i hr

theorem class_ne_one [Nonempty o] [Nonempty n] (χ : Orth o n →* ℤˣ) (hχ : χ negOne = 1)
    (i : o ⊕ n) (hr : χ (refl i) = -1) :
    (QuotientGroup.mk (mu χ hχ) : Out (Orth o n)) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  exact mu_not_inner χ hχ i hr

/-- `μ_det`, for `p + q` even. -/
abbrev muDet (h : Even (Fintype.card o + Fintype.card n)) : MulAut (Orth o n) :=
  mu detC (detC_negOne h)
/-- `μ_{det_p}`, for `p` even. -/
abbrev muDetP (h : Even (Fintype.card o)) : MulAut (Orth o n) := mu detP (detP_negOne h)
/-- `μ_{det_q}`, for `q` even. -/
abbrev muDetQ (h : Even (Fintype.card n)) : MulAut (Orth o n) := mu detQ (detQ_negOne h)

/-- **`cor:outer-auts`** (auto tex, line 7307).

"Let `p,q ≥ 1`. We have `Out(O(p,q)) ⊇` `{1, [μ_det]}` (`p,q` odd), `{1, [μ_{det_p}]}`
(`p` even, `q` odd), `{1, [μ_{det_q}]}` (`p` odd, `q` even),
`{1, [μ_{det_p}], [μ_{det_q}], [μ_det]}` (`p,q` even)."

Formalized as: in each case the listed classes are elements of `Out(O(p,q))`
(the automorphisms exist by `prop:easy-auts`, which needs exactly the stated parity) and
they are pairwise distinct. Divergences: `det_p, det_q` are defined concretely as signs of
block determinants (module docstring); the containment `⊇` is expressed as distinctness of
the listed classes. -/
theorem outer_auts (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∀ (_ : Odd p) (_ : Odd q) (h : Even (Fintype.card (Fin p) + Fintype.card (Fin q))),
        (QuotientGroup.mk (muDet h) : Out (Orth (Fin p) (Fin q))) ≠ 1) ∧
    (∀ (hp' : Even (Fintype.card (Fin p))) (_ : Odd q),
        (QuotientGroup.mk (muDetP hp') : Out (Orth (Fin p) (Fin q))) ≠ 1) ∧
    (∀ (_ : Odd p) (hq' : Even (Fintype.card (Fin q))),
        (QuotientGroup.mk (muDetQ hq') : Out (Orth (Fin p) (Fin q))) ≠ 1) ∧
    (∀ (hp' : Even (Fintype.card (Fin p))) (hq' : Even (Fintype.card (Fin q)))
        (h : Even (Fintype.card (Fin p) + Fintype.card (Fin q))),
        let a : Out (Orth (Fin p) (Fin q)) := QuotientGroup.mk (muDetP hp')
        let b : Out (Orth (Fin p) (Fin q)) := QuotientGroup.mk (muDetQ hq')
        let c : Out (Orth (Fin p) (Fin q)) := QuotientGroup.mk (muDet h)
        a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let a0 : Fin p := ⟨0, hp⟩
  let b0 : Fin q := ⟨0, hq⟩
  refine ⟨fun _ _ h => class_ne_one _ _ (Sum.inl a0) (detC_refl _),
    fun hp' _ => class_ne_one _ _ (Sum.inl a0) (detP_refl_inl a0),
    fun _ hq' => class_ne_one _ _ (Sum.inr b0) (detQ_refl_inr b0),
    fun hp' hq' h => ⟨class_ne_one _ _ (Sum.inl a0) (detP_refl_inl a0),
      class_ne_one _ _ (Sum.inr b0) (detQ_refl_inr b0),
      class_ne_one _ _ (Sum.inl a0) (detC_refl _),
      class_ne _ _ _ _ (Sum.inl a0) (by rw [detP_refl_inl, detQ_refl_inl]; rfl),
      class_ne _ _ _ _ (Sum.inr b0) (by rw [detP_refl_inr, detC_refl]; rfl),
      class_ne _ _ _ _ (Sum.inl a0) (by rw [detQ_refl_inl, detC_refl]; rfl)⟩⟩


end

end CliffAuto.Auts
