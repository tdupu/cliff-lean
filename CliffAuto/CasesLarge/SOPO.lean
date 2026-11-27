import Mathlib

/-!
# `prop:so-po-same-n-odd` and `prop:so-po-different-n-even`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, labels
`prop:so-po-same-n-odd` (line 7324) and `prop:so-po-different-n-even` (line 7335), with
`def:so-po-pso` (line 3839).

Model. `O(1,n+1)` is the subgroup of `GL_{n+2}(ℝ)` preserving the form
`J = diag(1,-1,…,-1)`, i.e. `x₀² - x₁² - ⋯ - x_{n+1}²` (signature `(1,n+1)`; index `0` is the
time-like coordinate). Following `def:so-po-pso`:
* `SO(1,n+1)` is the subgroup of `O(1,n+1)` where the determinant is positive;
* `PO(1,n+1)` is the subgroup acting trivially on the set of components of the hyperboloid
  `x₀² - x₁² - ⋯ = 1`, formalized as: `g` maps the sheet `{x₀ > 0}` into itself (it then maps
  the other sheet `{x₀ < 0}` into itself as well, by linearity).

Main declarations (both PROVED):
* `so_po_same_n_odd` — `prop:so-po-same-n-odd`;
* `so_po_different_n_even` — `prop:so-po-different-n-even` (via `center_PO_trivial`).

No Clifford-algebra helper is needed: both statements are about real matrix groups. The
Clifford files and `CliffAuto/Mobius/Isometries.lean` do not define `SO(1,m)` or `PO(1,m)`, so
this file is self-contained over Mathlib.
-/

namespace CliffAuto.SOPO

open Matrix

variable {n : ℕ}

/-- The signs `(1, -1, …, -1)` of the form of signature `(1, n+1)`. -/
def sgn (n : ℕ) : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 else -1

/-- The Gram matrix `diag(1, -1, …, -1)`. -/
def J (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := diagonal (sgn n)

/-- The quadratic form `x₀² - x₁² - ⋯ - x_{n+1}²`. -/
def quad (x : Fin (n + 2) → ℝ) : ℝ := x ⬝ᵥ (J n *ᵥ x)

lemma sgn_sq (i : Fin (n + 2)) : sgn n i * sgn n i = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma J_mul_J : J n * J n = 1 := by
  rw [J, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact sgn_sq i

lemma J_transpose : (J n)ᵀ = J n := by simp [J]

lemma quad_eq (x : Fin (n + 2) → ℝ) :
    quad x = x 0 ^ 2 - ∑ i : Fin (n + 1), x i.succ ^ 2 := by
  simp only [quad, J, mulVec_diagonal, dotProduct]
  rw [Fin.sum_univ_succ]
  simp [sgn, Fin.succ_ne_zero, sq, Finset.sum_neg_distrib]; ring

/-- `g` preserves the form: `gᵀ J g = J`. -/
def IsO (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) : Prop := gᵀ * J n * g = J n

lemma IsO.mul {g h : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hg : IsO g) (hh : IsO h) :
    IsO (g * h) := by
  unfold IsO at *
  rw [transpose_mul, show hᵀ * gᵀ * J n * (g * h) = hᵀ * (gᵀ * J n * g) * h by
    simp only [Matrix.mul_assoc], hg, hh]

lemma IsO.neg {g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hg : IsO g) : IsO (-g) := by
  unfold IsO at *; simpa [transpose_neg] using hg

lemma IsO.quad_mulVec {g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hg : IsO g)
    (x : Fin (n + 2) → ℝ) : quad (g *ᵥ x) = quad x := by
  unfold CliffAuto.SOPO.quad
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    ← dotProduct_mulVec, ← Matrix.mul_assoc, hg]

/-- The rows also satisfy the form: `g J gᵀ = J`. -/
lemma IsO.mul_transpose {g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hg : IsO g) :
    g * J n * gᵀ = J n := by
  have h1 : (J n * gᵀ * J n) * g = 1 := by
    rw [show J n * gᵀ * J n * g = J n * (gᵀ * J n * g) by simp only [Matrix.mul_assoc], hg,
      J_mul_J]
  have h2 : g * (J n * gᵀ * J n) = 1 := mul_eq_one_comm.mp h1
  calc g * J n * gᵀ = g * (J n * gᵀ * J n) * J n := by
        simp only [Matrix.mul_assoc, J_mul_J, Matrix.mul_one]
    _ = J n := by rw [h2, Matrix.one_mul]

lemma IsO.quad_row {g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hg : IsO g) (i : Fin (n + 2)) :
    quad (g i) = sgn n i := by
  have := congrFun (congrFun hg.mul_transpose i) i
  rw [J, Matrix.mul_apply] at this
  simp only [mul_diagonal, transpose_apply] at this
  simp only [CliffAuto.SOPO.quad, J, mulVec_diagonal, dotProduct]
  rw [diagonal_apply_eq] at this
  rw [← this]; exact Finset.sum_congr rfl fun j _ => by ring

/-- `O(1,n+1)` as a subgroup of `GL_{n+2}(ℝ)`. -/
def O1 (n : ℕ) : Subgroup (GL (Fin (n + 2)) ℝ) where
  carrier := {g | IsO (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)}
  one_mem' := by simp [IsO]
  mul_mem' := fun ha hb => by simpa using IsO.mul ha hb
  inv_mem' := by
    intro g hg
    change IsO _ at hg ⊢
    unfold IsO at *
    have hgi : g.val * (g⁻¹ : GL (Fin (n + 2)) ℝ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (g⁻¹ : GL (Fin (n + 2)) ℝ).valᵀ * J n * (g⁻¹ : GL (Fin (n + 2)) ℝ).val
        = (g⁻¹ : GL (Fin (n + 2)) ℝ).valᵀ * (g.valᵀ * J n * g.val) * (g⁻¹ : GL (Fin (n + 2)) ℝ).val := by
          rw [hg]
      _ = (g.val * (g⁻¹ : GL (Fin (n + 2)) ℝ).val)ᵀ * J n * (g.val * (g⁻¹ : GL (Fin (n + 2)) ℝ).val) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = J n := by rw [hgi]; simp

/-- Reverse Cauchy–Schwarz: two future/past vectors of the unit hyperboloid have
time-coordinate signs that multiply. -/
lemma key {r x : Fin (n + 2) → ℝ} (hr : quad r = 1) (hx : quad x = 1) :
    0 < r ⬝ᵥ x ↔ (0 < r 0 ↔ 0 < x 0) := by
  rw [quad_eq] at hr hx
  have hdot : r ⬝ᵥ x = r 0 * x 0 + ∑ i : Fin (n + 1), r i.succ * x i.succ := by
    simp [dotProduct, Fin.sum_univ_succ]
  set A := ∑ i : Fin (n + 1), r i.succ * x i.succ
  set a := ∑ i : Fin (n + 1), r i.succ ^ 2
  set b := ∑ i : Fin (n + 1), x i.succ ^ 2
  have hA : A ^ 2 ≤ a * b := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlt : A ^ 2 < (r 0 * x 0) ^ 2 := by nlinarith
  have habs : |A| < |r 0 * x 0| := sq_lt_sq.mp hlt
  have hr0 : r 0 ≠ 0 := by rintro h; rw [h] at hr; nlinarith
  have hx0 : x 0 ≠ 0 := by rintro h; rw [h] at hx; nlinarith
  rw [hdot]
  have hA1 := neg_abs_le A
  have hA2 := le_abs_self A
  rcases hr0.lt_or_gt with h1 | h1 <;> rcases hx0.lt_or_gt with h2 | h2
  · rw [abs_of_pos (mul_pos_of_neg_of_neg h1 h2)] at habs
    constructor <;> intro <;> [exact ⟨fun h => absurd h (by linarith), fun h => absurd h
      (by linarith)⟩; nlinarith]
  · rw [abs_of_neg (mul_neg_of_neg_of_pos h1 h2)] at habs
    constructor
    · intro; nlinarith
    · intro h; exact absurd (h.mpr h2) (by linarith)
  · rw [abs_of_neg (mul_neg_of_pos_of_neg h1 h2)] at habs
    constructor
    · intro; nlinarith
    · intro h; exact absurd (h.mp h1) (by linarith)
  · rw [abs_of_pos (mul_pos h1 h2)] at habs
    constructor
    · intro; exact ⟨fun _ => h2, fun _ => h1⟩
    · intro; nlinarith

/-- The upper sheet `{x : x₀² - x₁² - ⋯ = 1, x₀ > 0}` of the hyperboloid. -/
def sheetPlus (n : ℕ) : Set (Fin (n + 2) → ℝ) := {x | quad x = 1 ∧ 0 < x 0}

lemma quad_neg (x : Fin (n + 2) → ℝ) : quad (-x) = quad x := by
  simp [CliffAuto.SOPO.quad, mulVec_neg]

lemma x0_ne_zero {x : Fin (n + 2) → ℝ} (hx : quad x = 1) : x 0 ≠ 0 := by
  rw [quad_eq] at hx
  have : 0 ≤ ∑ i : Fin (n + 1), x i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rintro h; rw [h] at hx; nlinarith

/-- `PO(1,n+1)`: elements of `O(1,n+1)` mapping the upper sheet into itself
(`def:so-po-pso`: "acting trivially on the set of components"). -/
def PO (n : ℕ) : Subgroup (GL (Fin (n + 2)) ℝ) where
  carrier := {g | g ∈ O1 n ∧ ∀ x ∈ sheetPlus n, g.val *ᵥ x ∈ sheetPlus n}
  one_mem' := ⟨(O1 n).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(O1 n).mul_mem ha hb, fun x hx => ?_⟩
    rw [Units.val_mul, ← mulVec_mulVec]; exact ha' _ (hb' _ hx)
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    have hgi := (O1 n).inv_mem hg
    refine ⟨hgi, fun x hx => ?_⟩
    set y := (g⁻¹ : GL (Fin (n + 2)) ℝ).val *ᵥ x
    have hy : quad y = 1 := by rw [IsO.quad_mulVec hgi]; exact hx.1
    refine ⟨hy, ?_⟩
    rcases (x0_ne_zero hy).lt_or_gt with h | h
    · exfalso
      have hgy : g.val *ᵥ y = x := by
        simp only [y, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mulVec]
      have := hg' (-y) ⟨by rw [quad_neg]; exact hy, by simpa using h⟩
      rw [mulVec_neg, hgy] at this
      have := this.2; have := hx.2; simp at *; linarith
    · exact h

/-- `SO(1,n+1)`: elements of `O(1,n+1)` of positive determinant. -/
def SO (n : ℕ) : Subgroup (GL (Fin (n + 2)) ℝ) where
  carrier := {g | g ∈ O1 n ∧ 0 < g.val.det}
  one_mem' := ⟨(O1 n).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(O1 n).mul_mem ha hb, by rw [Units.val_mul, det_mul]; exact mul_pos ha' hb'⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(O1 n).inv_mem hg, ?_⟩
    have h1 : (g⁻¹ : GL (Fin (n + 2)) ℝ).val.det * g.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    by_contra h; nlinarith [not_lt.mp h]

lemma e0_quad : quad (Pi.single (0 : Fin (n + 2)) (1 : ℝ)) = 1 := by
  rw [quad_eq]; simp [Fin.succ_ne_zero]

lemma mulVec_e0 (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    g *ᵥ Pi.single 0 1 = fun i => g i 0 := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply]

/-- For `g ∈ O(1,n+1)`, `g ∈ PO(1,n+1) ↔ g₀₀ > 0`. -/
lemma mem_PO_iff {g : GL (Fin (n + 2)) ℝ} (hg : g ∈ O1 n) :
    g ∈ PO n ↔ 0 < g.val 0 0 := by
  constructor
  · rintro ⟨_, h⟩
    have := (h _ ⟨e0_quad, by simp⟩).2
    rwa [mulVec_e0] at this
  · intro h
    refine ⟨hg, fun x hx => ⟨by rw [IsO.quad_mulVec hg]; exact hx.1, ?_⟩⟩
    have hk := key (r := g.val 0) (x := x) (by rw [IsO.quad_row hg]; simp [sgn]) hx.1
    exact hk.mpr ⟨fun _ => hx.2, fun _ => h⟩

/-- The time-orientation character is multiplicative on `O(1,n+1)`. -/
lemma mul00_pos_iff {g h : GL (Fin (n + 2)) ℝ} (hg : g ∈ O1 n) (hh : h ∈ O1 n) :
    0 < (g * h : GL (Fin (n + 2)) ℝ).val 0 0 ↔
      (0 < g.val 0 0 ↔ 0 < h.val 0 0) := by
  have hx : quad (h.val *ᵥ Pi.single 0 1) = 1 := by
    rw [IsO.quad_mulVec hh]; exact e0_quad
  have hk := key (r := g.val 0) (by rw [IsO.quad_row hg]; simp [sgn]) hx
  rw [mulVec_e0] at hk
  have : (g * h : GL (Fin (n + 2)) ℝ).val 0 0 =
      g.val 0 ⬝ᵥ fun i => h.val i 0 := by
    simp [mul_apply, dotProduct]
  rw [this]; exact hk

lemma neg_mem_O1 {g : GL (Fin (n + 2)) ℝ} (hg : g ∈ O1 n) : -g ∈ O1 n := by
  change IsO _; rw [Units.val_neg]; exact IsO.neg hg

lemma det_neg_odd (hn : Odd n) (g : GL (Fin (n + 2)) ℝ) :
    (-g : GL (Fin (n + 2)) ℝ).val.det = -g.val.det := by
  rw [Units.val_neg, det_neg, Fintype.card_fin, Odd.neg_one_pow (by
    obtain ⟨k, hk⟩ := hn; exact ⟨k + 1, by omega⟩)]; ring

/-- Flip by the time-orientation: `g ↦ g` if `g₀₀ > 0`, else `-g`. On `SO(1,n+1)` this is the
paper's `μ_{det_{n+1}}` (for `g ∈ SO`, `det_{n+1} g = det_1 g = sign g₀₀`). -/
noncomputable def tw (g : GL (Fin (n + 2)) ℝ) : GL (Fin (n + 2)) ℝ :=
  if 0 < g.val 0 0 then g else -g

lemma tw_mem_PO {g : GL (Fin (n + 2)) ℝ} (hg : g ∈ O1 n) : tw g ∈ PO n := by
  unfold tw; split_ifs with h
  · exact (mem_PO_iff hg).mpr h
  · refine (mem_PO_iff (neg_mem_O1 hg)).mpr ?_
    rw [Units.val_neg, neg_apply]
    have hq := IsO.quad_mulVec (n := n) hg (Pi.single 0 1)
    rw [mulVec_e0, e0_quad] at hq
    rcases (x0_ne_zero hq).lt_or_gt with h' | h'
    · simpa using h'
    · exact absurd h' (by simpa using h)

lemma tw_mul {g h : GL (Fin (n + 2)) ℝ} (hg : g ∈ O1 n) (hh : h ∈ O1 n) :
    tw (g * h) = tw g * tw h := by
  have hm := mul00_pos_iff hg hh
  unfold tw
  by_cases h1 : 0 < g.val 0 0 <;> by_cases h2 : 0 < h.val 0 0 <;>
    simp [h1, h2] at hm <;> simp [h1, h2, hm]

/-- The diagonal matrix `diag(-1,-1,1,…,1)`; it lies in `SO(1,n+1)` but not in `PO(1,n+1)`. -/
noncomputable def dSigned (n : ℕ) (s : Fin (n + 2) → ℝ) (hs : ∀ i, s i * s i = 1) :
    GL (Fin (n + 2)) ℝ :=
  have h : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hs i
  ⟨diagonal s, diagonal s, h, h⟩

lemma dSigned_mem_O1 (s : Fin (n + 2) → ℝ) (hs : ∀ i, s i * s i = 1) :
    dSigned n s hs ∈ O1 n := by
  change (diagonal s)ᵀ * J n * diagonal s = J n
  rw [diagonal_transpose, J, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; rw [mul_comm (s i), mul_assoc, hs, mul_one]

/-- `SO(1,n+1) ≠ PO(1,n+1)`, witnessed by `diag(-1,-1,1,…,1)`. -/
lemma exists_SO_not_PO : ∃ d ∈ SO n, d ∉ PO n := by
  let s : Fin (n + 2) → ℝ := fun i => if i = 0 ∨ i = 1 then -1 else 1
  have hs : ∀ i, s i * s i = 1 := fun i => by simp only [s]; split_ifs <;> norm_num
  have hO := dSigned_mem_O1 s hs
  refine ⟨dSigned n s hs, ⟨hO, ?_⟩, fun h => ?_⟩
  · change 0 < (diagonal s).det
    rw [det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have : ∏ i : Fin n, s i.succ.succ = 1 := Finset.prod_eq_one fun i _ => by
      simp only [s]; refine ite_eq_right ?_; rintro (h | h)
      · exact Fin.succ_ne_zero _ h
      · exact Fin.succ_ne_zero _ (Fin.succ_injective _ (by simpa using h))
    rw [this]; simp [s]
  · have := (mem_PO_iff hO).mp h
    change 0 < diagonal s 0 0 at this
    simp [s] at this; linarith

/-- The homomorphism `SO(1,n+1) → PO(1,n+1)`, `g ↦ sign(g₀₀) g`. -/
noncomputable def twHom (n : ℕ) : SO n →* PO n where
  toFun g := ⟨tw g.1, tw_mem_PO g.2.1⟩
  map_one' := by ext1; simp [tw]
  map_mul' a b := by ext1; exact tw_mul a.2.1 b.2.1

/-- **`prop:so-po-same-n-odd`** (tex line 7324).

> For `n` odd, the groups `SO(1,n+1)` and `PO(1,n+1)` are isomorphic but not conjugate as
> subgroups of `O(1,n+1)`.

Formalized as: an isomorphism of groups `SO(1,n+1) ≃* PO(1,n+1)` exists, and there is no
`g ∈ O(1,n+1)` with `g · SO(1,n+1) · g⁻¹ = PO(1,n+1)`.

Conventions/divergences: none in the statement. The groups are concrete subgroups of
`GL_{n+2}(ℝ)` for the form `diag(1,-1,…,-1)`; `PO` is "maps the upper sheet of
`x₀² - Σ xᵢ² = 1` into itself" (`def:so-po-pso`). The isomorphism is `g ↦ sign(g₀₀) g`, which
on `SO(1,n+1)` is the paper's `μ_{det_{n+1}}`. -/
theorem so_po_same_n_odd (hn : Odd n) :
    Nonempty (SO n ≃* PO n) ∧
      ¬ ∃ g ∈ O1 n, (SO n).map (MulAut.conj g).toMonoidHom = PO n := by
  constructor
  · refine ⟨MulEquiv.ofBijective (twHom n) ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [twHom, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.mk.injEq] at hab
      ext1
      unfold tw at hab
      have hda := ha.2; have hdb := hb.2
      split_ifs at hab with h1 h2 h2
      · exact hab
      · exfalso; have := congrArg (fun x : GL (Fin (n + 2)) ℝ => x.val.det) hab
        simp only [det_neg_odd hn] at this; linarith
      · exfalso; have := congrArg (fun x : GL (Fin (n + 2)) ℝ => x.val.det) hab
        simp only [det_neg_odd hn] at this; linarith
      · exact neg_injective hab
    · rintro ⟨p, hp⟩
      have hpO := hp.1
      have hp00 := (mem_PO_iff hpO).mp hp
      by_cases hd : 0 < p.val.det
      · exact ⟨⟨p, hpO, hd⟩, by ext1; simp [twHom, tw, hp00]⟩
      · have hd0 : p.val.det ≠ 0 := p.isUnit.map Matrix.detMonoidHom |>.ne_zero
        have hneg : 0 < (-p : GL (Fin (n + 2)) ℝ).val.det := by
          rw [det_neg_odd hn]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hd) hd0)
        refine ⟨⟨-p, neg_mem_O1 hpO, hneg⟩, ?_⟩
        ext1; simp [twHom, tw, Units.val_neg, hp00.le]
  · rintro ⟨g, hg, hmap⟩
    obtain ⟨d, hdSO, hdPO⟩ := exists_SO_not_PO (n := n)
    apply hdPO
    rw [← hmap]
    refine ⟨g⁻¹ * d * g, ⟨(O1 n).mul_mem ((O1 n).mul_mem ((O1 n).inv_mem hg) hdSO.1) hg, ?_⟩,
      by simp [MulAut.conj_apply, mul_assoc]⟩
    have h1 : (g⁻¹ : GL (Fin (n + 2)) ℝ).val.det * g.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    simp only [Units.val_mul, det_mul]
    have := hdSO.2
    nlinarith

/-! ### The even case -/

lemma neg_one_mem_SO (hn : Even n) : (-1 : GL (Fin (n + 2)) ℝ) ∈ SO n := by
  refine ⟨neg_mem_O1 (O1 n).one_mem, ?_⟩
  rw [Units.val_neg, Units.val_one, det_neg, det_one, Fintype.card_fin,
    Even.neg_one_pow (by obtain ⟨k, hk⟩ := hn; exact ⟨k + 1, by omega⟩)]
  norm_num

/-- The signs of the coordinate flip `x_k ↦ -x_k`. -/
def flipS (k : Fin (n + 2)) : Fin (n + 2) → ℝ := fun l => if l = k then -1 else 1

lemma flipS_sq (k : Fin (n + 2)) (i : Fin (n + 2)) : flipS k i * flipS k i = 1 := by
  unfold flipS; split_ifs <;> norm_num

noncomputable def flipGL (k : Fin (n + 2)) : GL (Fin (n + 2)) ℝ := dSigned n (flipS k) (flipS_sq k)

lemma flipGL_val (k : Fin (n + 2)) : (flipGL k).val = diagonal (flipS k) := rfl

/-- The coordinate flip `x_k ↦ -x_k` for `k ≠ 0` lies in `PO(1,n+1)`. -/
lemma flip_mem_PO {k : Fin (n + 2)} (hk : k ≠ 0) : flipGL k ∈ PO n := by
  have hO := dSigned_mem_O1 (n := n) (flipS k) (flipS_sq k)
  refine (mem_PO_iff hO).mpr ?_
  change 0 < diagonal _ 0 0
  simp [flipS, Ne.symm hk]

/-- The vector `e₀ + 2 e_k` and the matrix `vecMulVec v (J v)`. -/
def rv (j : Fin (n + 1)) : Fin (n + 2) → ℝ := Pi.single 0 1 + Pi.single j.succ 2

def rw' (j : Fin (n + 1)) : Fin (n + 2) → ℝ := J n *ᵥ rv j

lemma rw'_apply (j : Fin (n + 1)) (i : Fin (n + 2)) : rw' j i = sgn n i * rv j i := by
  simp [rw', J, mulVec_diagonal]

lemma rw'_dot (j : Fin (n + 1)) : rw' j ⬝ᵥ rv j = -3 := by
  have h1 : rw' j 0 = 1 := by
    rw [rw'_apply]; simp [rv, sgn, (Fin.succ_ne_zero j).symm]
  have h2 : rw' j j.succ = -2 := by
    rw [rw'_apply]; simp [rv, sgn, Fin.succ_ne_zero j]
  simp only [rv, dotProduct_add, dotProduct_single, h1, h2]; norm_num

/-- The reflection `R = 1 + (2/3) v (Jv)ᵀ` in `v = e₀ + 2e_k` (with `⟨v,v⟩ = -3`). -/
noncomputable def rmat (j : Fin (n + 1)) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  1 + (2 / 3 : ℝ) • vecMulVec (rv j) (rw' j)

lemma vMM (j : Fin (n + 1)) :
    vecMulVec (rv j) (rw' j) * vecMulVec (rv j) (rw' j) = (-3 : ℝ) • vecMulVec (rv j) (rw' j) := by
  rw [vecMulVec_mul_vecMulVec, rw'_dot]
  ext a b; simp [vecMulVec_apply]; ring

lemma rmat_sq (j : Fin (n + 1)) : rmat j * rmat j = 1 := by
  unfold rmat
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, vMM, smul_smul]
  module

lemma rmat_isO (j : Fin (n + 1)) : IsO (rmat j) := by
  have hvJ : rv j ᵥ* J n = rw' j := by
    funext i; simp [rw', J, mulVec_diagonal, vecMul_diagonal, mul_comm]
  have hTJ : (rmat j)ᵀ * J n = J n * rmat j := by
    simp only [rmat, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec,
      add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, vecMulVec_mul, hvJ,
      mul_vecMulVec]
    rfl
  unfold IsO; rw [hTJ, Matrix.mul_assoc, rmat_sq, Matrix.mul_one]

noncomputable def rGL (j : Fin (n + 1)) : GL (Fin (n + 2)) ℝ :=
  ⟨rmat j, rmat j, rmat_sq j, rmat_sq j⟩

lemma rmat_00 (j : Fin (n + 1)) : rmat j 0 0 = 5 / 3 := by
  have h1 : rw' j 0 = 1 := by
    rw [rw'_apply]; simp [rv, sgn, (Fin.succ_ne_zero j).symm]
  simp [rmat, vecMulVec_apply, h1, rv, (Fin.succ_ne_zero j).symm]; norm_num

lemma rmat_k0 (j : Fin (n + 1)) : rmat j j.succ 0 = 4 / 3 := by
  have h1 : rw' j 0 = 1 := by
    rw [rw'_apply]; simp [rv, sgn, (Fin.succ_ne_zero j).symm]
  simp [rmat, vecMulVec_apply, h1, rv, Fin.succ_ne_zero j]; norm_num

lemma rGL_mem_PO (j : Fin (n + 1)) : rGL j ∈ PO n :=
  (mem_PO_iff (n := n) (g := rGL j) (rmat_isO j)).mpr (by
    change 0 < rmat j 0 0; rw [rmat_00]; norm_num)

/-- The center of `PO(1,n+1)` is trivial (`prop:so-po-different-n-even`, proof). -/
lemma center_PO_trivial {z : GL (Fin (n + 2)) ℝ} (hz : z ∈ PO n)
    (hc : ∀ p ∈ PO n, z * p = p * z) : z = 1 := by
  have hmat : ∀ p ∈ PO n, z.val * p.val = p.val * z.val := fun p hp => by
    rw [← Units.val_mul, ← Units.val_mul, hc p hp]
  -- off-diagonal entries vanish
  have hoff : ∀ i j, i ≠ j → z.val i j = 0 := by
    intro i j hij
    have key2 : ∀ k : Fin (n + 2), k ≠ 0 → (i = k ∨ j = k) → z.val i j = 0 := by
      intro k hk hik
      have := congrFun (congrFun (hmat _ (flip_mem_PO hk)) i) j
      rw [flipGL_val, mul_diagonal, diagonal_mul] at this
      simp only [flipS] at this
      rcases hik with rfl | rfl
      · simp at this; have := this (Ne.symm hij); linarith
      · simp at this; have := this hij; linarith
    by_cases hi : i = 0
    · exact key2 j (hi ▸ Ne.symm hij) (Or.inr rfl)
    · exact key2 i hi (Or.inl rfl)
  have hdiag : z.val = diagonal fun i => z.val i i := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · rw [hoff i j h, diagonal_apply_ne _ h]
  -- all diagonal entries equal `z₀₀`
  have heq : ∀ i, z.val i i = z.val 0 0 := by
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    have := congrFun (congrFun (hmat _ (rGL_mem_PO j)) j.succ) 0
    change (z.val * rmat j) j.succ 0 = (rmat j * z.val) j.succ 0 at this
    rw [hdiag, diagonal_mul, mul_diagonal, rmat_k0] at this
    have h43 : (4 / 3 : ℝ) ≠ 0 := by norm_num
    exact mul_right_cancel₀ h43 (by rw [this, mul_comm])
  have hz1 : z.val = 1 := by
    have hzO : IsO z.val := hz.1
    have h00 := congrFun (congrFun hzO 0) 0
    rw [hdiag, diagonal_transpose, J, diagonal_mul_diagonal, diagonal_mul_diagonal] at h00
    simp [sgn] at h00
    have hpos := (mem_PO_iff hz.1).mp hz
    have h1 : z.val 0 0 = 1 := by nlinarith
    rw [hdiag, ← diagonal_one]; congr 1; funext i; rw [heq, h1]
  exact Units.ext hz1

/-- **`prop:so-po-different-n-even`** (tex line 7335).

> For `n` even and positive, the groups `SO(1,n+1)` and `PO(1,n+1)` are not isomorphic.

Formalized as: there is no group isomorphism `SO(1,n+1) ≃* PO(1,n+1)`.

Proof as in the paper: `-1` is a nontrivial central element of `SO(1,n+1)`, while the centre
of `PO(1,n+1)` is trivial. Divergence (proof only): to see that `D = diag(1,-1,…,-1)` is not
central we use the reflection in `e₀ + 2e_k` (entries `5/3, 4/3`) instead of the paper's
integral `4 × 4` matrix. The hypothesis `0 < n` is kept as printed but is not used: the
argument also works for `n = 0`. -/
theorem so_po_different_n_even (hn : Even n) (_hpos : 0 < n) :
    IsEmpty (SO n ≃* PO n) := by
  refine ⟨fun e => ?_⟩
  let m : SO n := ⟨-1, neg_one_mem_SO hn⟩
  have hmc : ∀ q : SO n, m * q = q * m := fun q => by
    ext1; simp [m]
  have hcent : ∀ p ∈ PO n, (e m).val * p = p * (e m).val := by
    intro p hp
    have := congrArg (fun x : PO n => x.val) (show e m * ⟨p, hp⟩ = ⟨p, hp⟩ * e m by
      rw [← e.apply_symm_apply ⟨p, hp⟩, ← map_mul, ← map_mul, hmc])
    simpa using this
  have h1 : e m = 1 := Subtype.ext (center_PO_trivial (e m).2 hcent)
  have hm1 : m = 1 := e.injective (by rw [h1, map_one])
  have := congrArg (fun x : SO n => x.val.val 0 0) hm1
  simp [m] at this
  norm_num at this

end CliffAuto.SOPO
