import CliffAuto.CasesSmall.Quat13
import CliffAuto.Orders.CliffordConjugacy

/-!
# The unlabelled example at L570–575: two Clifford conjugate orders in `(-1,-3/ℚ)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L570–575
(STATUS row `L570-example`):

> Let `ℍ = (-1,-1/ℝ)`, and let the imaginary units be `i, j`. In the quaternion algebra
> `(-1,-3/ℚ) = ℚ[i, √3 j] ⊂ ℍ = ℝ[i, j]` there are two Clifford conjugate orders, `𝒪(-1,-3)₁`
> and `𝒪(-1,-3)₂`, where one contains the 6th root of unity `(1+√3 j)/2` while the other
> contains `(1+√3 ij)/2`. Note that `(1+√3 j)/2` is a Clifford vector while `(1+√3 ij)/2` is not.

The orders are those of `§S:quat13` (L6449–6461): `𝒪(-1,-3)₁ ∋ (1+√3 j)/2`,
`𝒪(-1,-3)₂ ∋ (1+√3 k)/2`, "conjugate to each other by `1+i`"; `𝒪(-1,-3)₂` is the `ℤ`-span of
`1, i, J = (i+√3 j)/2, ζ = (1+√3 k)/2` (L6462–6464, `CasesSmall.Quat13.InO2`).

## Model

`K = Clf(ℚ², x² + 3y²)` (`q13 = CliffordAlgebraQuaternion.Q 1 3`; Mathlib's `CliffordAlgebra (-q13)`
in the repo convention `Clf q = CliffordAlgebra (-q)`), with `i₁ = e0 = ι(1,0)` (`i₁² = -1`) and
`i₂ = e1 = ι(0,1)` (`i₂² = -3`). The paper's `i` is `i₁`, its `√3 j` is `i₂`, and its `√3 ij`
is `i₁ i₂`. Computations go through the algebra isomorphism `Φ : K ≃ₐ[ℚ] ℍ[ℚ,-1,0,-3]`
(`Φ i₁ = ⟨0,1,0,0⟩`, `Φ i₂ = ⟨0,0,1,0⟩`), the model of `CasesSmall.Quat13`.

## Main declarations

* (1) `O1 O2 : Subring K`; `isOrder_O2`, `isOrder_O1 : IsOrder _`; `O1_ne_O2`.
  `O2` is `{y | InO2 (Φ y)}` (Quat13's `ℤ + ℤi + ℤJ + ℤζ`); `O1` is
  `{y | InO1 (Φ y)}`, `InO1 = ℤ + ℤi + ℤ(i+√3k)/2 + ℤ(1+√3j)/2`.
* (2) `ζv = (1 + i₂)/2 ∈ O1` (`ζv_mem_O1`), `ζb = (1 + i₁i₂)/2 ∈ O2` (`ζb_mem_O2`),
  `orderOf_ζv`, `orderOf_ζb : orderOf _ = 6` (so `ζ⁶ = 1`, `ζ² ≠ 1`, `ζ³ ≠ 1`).
* (3) `conj_O1_O2 : CliffordConjugate q13 O1 O2` by `x = 1 + i₁` (a Clifford vector, hence in
  `Clf^mon`): `x⁻¹ O1 x = O2`; also `conj_O2_O1` by `x⁻¹ = (1 - i₁)/2`.
* (4) `ζv_mem_Vec : ζv ∈ Vec q13`, `ζb_not_mem_Vec : ζb ∉ Vec q13` (`Vec = span{1, i₁, i₂}`,
  the paravector convention of `CliffAuto.Clifford.Basic`).
* `ex_570`: everything together.

## Divergences

* The real embedding `ℚ[i, √3 j] ⊂ ℍ = ℝ[i, j]` is replaced by the abstract rational Clifford
  algebra `Clf(ℚ², x²+3y²)`; `√3 j` is the generator `i₂` with `i₂² = -3`, and `√3 ij = i₁ i₂`.
* The paper does not list a basis of `𝒪(-1,-3)₁`; it is defined here by an explicit lattice
  (`InO1`), which is the image `x 𝒪₂ x⁻¹` of `𝒪(-1,-3)₂` under the conjugation by `x = 1+i`
  named in `§S:quat13` (L6454) — the order of `§S:quat13` containing `(1+√3 j)/2`.
  We do not prove maximality (the example does not assert it; `§S:quat13` does).
* "6th root of unity" is read as "element of multiplicative order exactly 6" (both `ζv` and `ζb`;
  note `§S:quat13`, L6453, calls them third roots of unity, which is inaccurate: `ζ³ = -1`).
* "One contains `(1+√3 j)/2` while the other contains `(1+√3 ij)/2`" is formalized as
  `ζv ∈ O1`, `ζb ∈ O2`, and additionally `ζb ∉ O1` (whence `O1 ≠ O2`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. The proofs are
AI-generated and checked by the Lean kernel; the fidelity of the statements to the manuscript has
NOT been reviewed by a human. Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.CasesSmall.Ex570

open scoped Quaternion
open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps CliffAuto.Orders
open CliffAuto.Orders.CliffordConjugacy
open _root_.CasesSmall.Quat13 (H qi J ζ InO2 InO2.mul InO2.one InO2.add InO2.neg inO2_qi
  inO2_ζ inO2_J)

/-- The quadratic form `x² + 3y²` on `ℚ²`; the paper's `(-1,-3/ℚ)` is `Clf q13`. -/
abbrev q13 : QuadraticForm ℚ (ℚ × ℚ) := CliffordAlgebraQuaternion.Q 1 3

/-- `K = Clf(ℚ², x²+3y²) = (-1,-3/ℚ)`. -/
abbrev K := Clf q13

/-- `-q13 = Q (-1) (-3)`, as an isometry. -/
def isom : (-q13).IsometryEquiv (CliffordAlgebraQuaternion.Q (-1 : ℚ) (-3)) :=
  { LinearEquiv.refl ℚ (ℚ × ℚ) with
    map_app' := fun v => by
      simp [CliffordAlgebraQuaternion.Q_apply]; ring }

/-- The algebra isomorphism `K ≃ ℍ[ℚ,-1,0,-3]`. -/
noncomputable def Φ : K ≃ₐ[ℚ] H :=
  (CliffordAlgebra.equivOfIsometry isom).trans CliffordAlgebraQuaternion.equiv

theorem Φ_ι (v : ℚ × ℚ) : Φ (clfι q13 v) = ⟨0, v.1, v.2, 0⟩ := by
  simp only [Φ, AlgEquiv.trans_apply, clfι, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι, CliffordAlgebraQuaternion.equiv_apply]
  exact CliffordAlgebraQuaternion.toQuaternion_ι v

theorem Φ_algebraMap (r : ℚ) : Φ (algebraMap ℚ K r) = ⟨r, 0, 0, 0⟩ := by
  rw [AlgEquiv.commutes]; ext <;> simp

/-- `i₁ = i`. -/
noncomputable def e0 : K := clfι q13 (1, 0)
/-- `i₂ = √3 j`. -/
noncomputable def e1 : K := clfι q13 (0, 1)

theorem Φ_e0 : Φ e0 = ⟨0, 1, 0, 0⟩ := Φ_ι _
theorem Φ_e1 : Φ e1 = ⟨0, 0, 1, 0⟩ := Φ_ι _

/-! ### The orders -/

/-- Membership in `𝒪(-1,-3)₁ = ℤ + ℤ i + ℤ (i+√3k)/2 + ℤ (1+√3j)/2` (model coordinates). -/
def InO1 (x : H) : Prop :=
  ∃ a b c d : ℤ, x = ⟨a + d/2, b + c/2, d/2, c/2⟩

/-- `1 + i` and `(1 - i)/2` in the model. -/
def g : H := ⟨1, 1, 0, 0⟩
def g' : H := ⟨1/2, -1/2, 0, 0⟩

theorem g_mul_g' : g * g' = 1 := by
  simp only [g, g', QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num
theorem g'_mul_g : g' * g = 1 := by
  simp only [g, g', QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num

/-- `𝒪₁ = x 𝒪₂ x⁻¹` for `x = 1 + i`, coordinatewise: `w ∈ 𝒪₁ ↔ x⁻¹ w x ∈ 𝒪₂`. -/
theorem inO1_iff (w : H) : InO1 w ↔ InO2 (g' * w * g) := by
  obtain ⟨r, s, t, v⟩ := w
  have e : g' * (⟨r, s, t, v⟩ : H) * g = ⟨r, s, v, -t⟩ := by
    simp only [g, g', QuaternionAlgebra.mk_mul_mk]; ext <;> ring
  rw [e]
  constructor
  · rintro ⟨a, b, c, d, h⟩
    simp only [QuaternionAlgebra.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨a + d, b, c, -d, by ext <;> simp <;> ring⟩
  · rintro ⟨a, b, c, d, h⟩
    simp only [QuaternionAlgebra.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, h4⟩ := h
    exact ⟨a + d, b, c, -d, by ext <;> simp <;> linarith⟩

theorem InO2.zero : InO2 0 := ⟨0, 0, 0, 0, by ext <;> simp⟩

/-- `𝒪(-1,-3)₂` in the model. -/
def O2H : Subring H where
  carrier := {x | InO2 x}
  mul_mem' := InO2.mul
  one_mem' := InO2.one
  add_mem' := InO2.add
  zero_mem' := InO2.zero
  neg_mem' := InO2.neg

theorem g'_conj_mul (x y : H) : g' * (x * y) * g = (g' * x * g) * (g' * y * g) := by
  have : g' * x * g * (g' * y * g) = g' * x * (g * g') * y * g := by simp only [mul_assoc]
  rw [this, g_mul_g', mul_one, mul_assoc g' x y]

/-- `𝒪(-1,-3)₁` in the model. -/
def O1H : Subring H where
  carrier := {x | InO1 x}
  mul_mem' := by
    intro x y hx hy
    change InO1 _; change InO1 x at hx; change InO1 y at hy
    rw [inO1_iff] at *; rw [g'_conj_mul]; exact hx.mul hy
  one_mem' := by
    change InO1 1; rw [inO1_iff, mul_one, g'_mul_g]; exact InO2.one
  add_mem' := by
    intro x y hx hy
    change InO1 _; change InO1 x at hx; change InO1 y at hy
    rw [inO1_iff] at *; rw [mul_add, add_mul]; exact hx.add hy
  zero_mem' := by
    change InO1 0; rw [inO1_iff, mul_zero, zero_mul]; exact InO2.zero
  neg_mem' := by
    intro x hx
    change InO1 _; change InO1 x at hx
    rw [inO1_iff] at *; rw [mul_neg, neg_mul]; exact hx.neg

/-- **`𝒪(-1,-3)₂ ⊂ K`** (L6452, L6462): `ℤ + ℤ i + ℤ (i+√3j)/2 + ℤ (1+√3k)/2`. -/
noncomputable def O2 : Subring K := O2H.comap (Φ : K →+* H)
/-- **`𝒪(-1,-3)₁ ⊂ K`** (L6452): `ℤ + ℤ i + ℤ (i+√3k)/2 + ℤ (1+√3j)/2`. -/
noncomputable def O1 : Subring K := O1H.comap (Φ : K →+* H)

theorem mem_O2 (y : K) : y ∈ O2 ↔ InO2 (Φ y) := Iff.rfl
theorem mem_O1 (y : K) : y ∈ O1 ↔ InO1 (Φ y) := Iff.rfl

/-! ### Clifford conjugacy by `1 + i` -/

theorem Φ_x : Φ (1 + e0) = g := by
  rw [map_add, map_one, Φ_e0]; ext <;> simp [g]
theorem Φ_x' : Φ ((1/2 : ℚ) • (1 - e0)) = g' := by
  rw [map_smul, map_sub, map_one, Φ_e0]; ext <;> norm_num [g']

/-- `x = 1 + i₁` as a unit of `K`, with inverse `(1 - i₁)/2`. -/
noncomputable def xu : Kˣ where
  val := 1 + e0
  inv := (1/2 : ℚ) • (1 - e0)
  val_inv := Φ.injective (by rw [map_mul, Φ_x, Φ_x', map_one, g_mul_g'])
  inv_val := Φ.injective (by rw [map_mul, Φ_x, Φ_x', map_one, g'_mul_g])

theorem e0_mem_Vec : e0 ∈ Vec q13 := clfι_mem_Vec _ _
theorem e1_mem_Vec : e1 ∈ Vec q13 := clfι_mem_Vec _ _

theorem xu_mem : ((xu : Kˣ) : K) ∈ cliffordMonoid q13 :=
  vec_mem_monoid _ (add_mem (one_mem_Vec _) e0_mem_Vec)

theorem xu_inv_mem : ((xu⁻¹ : Kˣ) : K) ∈ cliffordMonoid q13 :=
  vec_mem_monoid _ (Submodule.smul_mem _ _ (sub_mem (one_mem_Vec _) e0_mem_Vec))

/-- **`𝒪(-1,-3)₁` and `𝒪(-1,-3)₂` are Clifford conjugate** (L571, L6454):
`x⁻¹ 𝒪₁ x = 𝒪₂` for the Clifford vector `x = 1 + i ∈ Clf^mon`. -/
theorem conj_O1_O2 : CliffordConjugate q13 O1 O2 := by
  refine ⟨xu, xu_mem, ?_⟩
  ext y
  rw [mem_map_conjBy_iff, conjBy_apply, inv_inv, mem_O1, mem_O2, inO1_iff, map_mul, map_mul]
  change InO2 (g' * (Φ (1 + e0) * Φ y * Φ ((1/2 : ℚ) • (1 - e0))) * g) ↔ _
  rw [Φ_x, Φ_x']
  have : g' * (g * Φ y * g') * g = (g' * g) * Φ y * (g' * g) := by simp only [mul_assoc]
  rw [this, g'_mul_g, one_mul, mul_one]

/-- The converse conjugation `x 𝒪₂ x⁻¹ = 𝒪₁`, by `x⁻¹ = (1 - i)/2 ∈ Clf^mon`. -/
theorem conj_O2_O1 : CliffordConjugate q13 O2 O1 := by
  refine ⟨xu⁻¹, xu_inv_mem, ?_⟩
  ext y
  rw [mem_map_conjBy_iff, conjBy_apply, inv_inv, mem_O1, mem_O2, inO1_iff, map_mul, map_mul]
  change InO2 (Φ ((1/2 : ℚ) • (1 - e0)) * Φ y * Φ (1 + e0)) ↔ _
  rw [Φ_x, Φ_x']

/-! ### `𝒪₂` (hence `𝒪₁`) is an order -/

/-- The `ℤ`-basis `1, i, J, ζ` of `𝒪₂`. -/
noncomputable def basisO2 : Fin 4 → K := ![1, Φ.symm qi, Φ.symm J, Φ.symm ζ]

theorem O2_eq_span : (Submodule.span ℤ (Set.range basisO2)).toAddSubgroup = O2.toAddSubgroup := by
  ext y
  change y ∈ Submodule.span ℤ (Set.range basisO2) ↔ InO2 (Φ y)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    simp only [Fin.sum_univ_four, map_add, map_zsmul, basisO2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, map_one,
      AlgEquiv.apply_symm_apply]
    ext <;> simp [qi, J, ζ] <;> ring
  · rintro ⟨a, b, c, d, h⟩
    refine ⟨![a, b, c, d], Φ.injective ?_⟩
    simp only [Fin.sum_univ_four, map_add, map_zsmul, basisO2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, map_one,
      AlgEquiv.apply_symm_apply, h]
    ext <;> simp [qi, J, ζ] <;> ring

theorem e0_mem_O2 : e0 ∈ O2 := by
  rw [mem_O2, Φ_e0]; exact inO2_qi
theorem e1_mem_O2 : e1 ∈ O2 := by
  rw [mem_O2, Φ_e1]; exact ⟨0, -1, 2, 0, by ext <;> norm_num⟩

/-- **`𝒪(-1,-3)₂` is an order** of `K`. -/
theorem isOrder_O2 : IsOrder O2 := by
  refine ⟨?_, ?_⟩
  · rw [← O2_eq_span, ← Submodule.fg_iff_addSubgroup_fg]
    exact Submodule.fg_span (Set.finite_range _)
  · rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨v, rfl⟩
    have hv : ι (-q13) v = v.1 • e0 + v.2 • e1 := by
      rw [e0, e1, clfι, ← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    rw [hv]
    exact add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin e0_mem_O2) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin e1_mem_O2) _)

/-- **`𝒪(-1,-3)₁` is an order** of `K` (the Clifford conjugate of an order). -/
theorem isOrder_O1 : IsOrder O1 := conj_O2_O1.isOrder isOrder_O2

/-! ### The two sixth roots of unity -/

/-- `ζv = (1 + √3 j)/2 = (1 + i₂)/2`. -/
noncomputable def ζv : K := (1/2 : ℚ) • (1 + e1)
/-- `ζb = (1 + √3 ij)/2 = (1 + i₁ i₂)/2`. -/
noncomputable def ζb : K := (1/2 : ℚ) • (1 + e0 * e1)

theorem Φ_ζv : Φ ζv = ⟨1/2, 0, 1/2, 0⟩ := by
  rw [ζv, map_smul, map_add, map_one, Φ_e1]; ext <;> simp
theorem Φ_ζb : Φ ζb = ζ := by
  rw [ζb, map_smul, map_add, map_one, map_mul, Φ_e0, Φ_e1, QuaternionAlgebra.mk_mul_mk]
  ext <;> simp [ζ]

/-- `(1 + √3 j)/2 ∈ 𝒪(-1,-3)₁`. -/
theorem ζv_mem_O1 : ζv ∈ O1 := by
  rw [mem_O1, Φ_ζv]; exact ⟨0, 0, 0, 1, by ext <;> norm_num⟩

/-- `(1 + √3 ij)/2 ∈ 𝒪(-1,-3)₂`. -/
theorem ζb_mem_O2 : ζb ∈ O2 := by
  rw [mem_O2, Φ_ζb]; exact inO2_ζ

/-- `(1 + √3 ij)/2 ∉ 𝒪(-1,-3)₁`. -/
theorem ζb_not_mem_O1 : ζb ∉ O1 := by
  rw [mem_O1, Φ_ζb]
  rintro ⟨a, b, c, d, h⟩
  simp only [ζ, QuaternionAlgebra.mk.injEq] at h
  obtain ⟨-, h2, h3, h4⟩ := h
  have : ((2 * b + c : ℤ) : ℚ) = 0 := by push_cast; linarith
  have hc : ((c : ℤ) : ℚ) = 1 := by linarith
  have : 2 * b + c = 0 := by exact_mod_cast this
  have : c = 1 := by exact_mod_cast hc
  omega

theorem O1_ne_O2 : O1 ≠ O2 := fun h => ζb_not_mem_O1 (h ▸ ζb_mem_O2)

theorem orderOf_model (x : H) (h3 : x ^ 3 = -1) (h1 : x.re = 1/2) (h2 : (x ^ 2).re = -1/2) :
    orderOf x = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by rw [show 6 = 3 * 2 from rfl, pow_mul, h3]; norm_num, fun m hm hm0 => ?_⟩
  intro h
  have hr := congrArg QuaternionAlgebra.re h
  interval_cases m
  · rw [pow_one, h1] at hr; norm_num at hr
  · rw [h2] at hr; norm_num at hr
  · rw [h3] at hr; norm_num at hr
  · rw [pow_succ, h3, neg_one_mul, QuaternionAlgebra.re_neg, h1] at hr; norm_num at hr
  · rw [show 5 = 3 + 2 from rfl, pow_add, h3, neg_one_mul, QuaternionAlgebra.re_neg, h2] at hr
    norm_num at hr

theorem orderOf_ζv : orderOf ζv = 6 := by
  rw [← orderOf_injective Φ.toMonoidHom Φ.injective ζv]
  change orderOf (Φ ζv) = 6
  rw [Φ_ζv]
  have h2 : (⟨1/2, 0, 1/2, 0⟩ : H) ^ 2 = ⟨-1/2, 0, 1/2, 0⟩ := by
    rw [pow_two, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num
  refine orderOf_model _ ?_ rfl (by rw [h2])
  rw [pow_succ, h2, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num

theorem orderOf_ζb : orderOf ζb = 6 := by
  rw [← orderOf_injective Φ.toMonoidHom Φ.injective ζb]
  change orderOf (Φ ζb) = 6
  rw [Φ_ζb, ζ]
  have h2 : (⟨1/2, 0, 0, 1/2⟩ : H) ^ 2 = ⟨-1/2, 0, 0, 1/2⟩ := by
    rw [pow_two, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num
  refine orderOf_model _ ?_ rfl (by rw [h2])
  rw [pow_succ, h2, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num

/-! ### Clifford vectors -/

/-- **`(1 + √3 j)/2` is a Clifford vector** (L573). -/
theorem ζv_mem_Vec : ζv ∈ Vec q13 :=
  Submodule.smul_mem _ _ (add_mem (one_mem_Vec _) e1_mem_Vec)

/-- **`(1 + √3 ij)/2` is not a Clifford vector** (L573). -/
theorem ζb_not_mem_Vec : ζb ∉ Vec q13 := by
  rw [mem_Vec_iff]
  rintro ⟨r, w, h⟩
  have := congrArg (fun z => (Φ z).imK) h
  simp only [Φ_ζb, map_add, Φ_algebraMap, Φ_ι, QuaternionAlgebra.mk_add_mk, ζ] at this
  norm_num at this

/-- **The example at L570–575.** In `(-1,-3/ℚ) = Clf(ℚ², x²+3y²)` the orders `𝒪(-1,-3)₁` and
`𝒪(-1,-3)₂` are distinct and Clifford conjugate (by the Clifford vector `1 + i`);
`ζv = (1+√3 j)/2 ∈ 𝒪₁` and `ζb = (1+√3 ij)/2 ∈ 𝒪₂` (and `ζb ∉ 𝒪₁`) are elements of order `6`;
`ζv` is a Clifford vector and `ζb` is not. See the module docstring for the divergences
(abstract Clifford algebra instead of `ℚ[i,√3j] ⊂ ℍ`; explicit lattice for `𝒪₁`). -/
theorem ex_570 :
    IsOrder O1 ∧ IsOrder O2 ∧ O1 ≠ O2 ∧ CliffordConjugate q13 O1 O2 ∧
    ζv ∈ O1 ∧ ζb ∈ O2 ∧ ζb ∉ O1 ∧ orderOf ζv = 6 ∧ orderOf ζb = 6 ∧
    ζv ∈ Vec q13 ∧ ζb ∉ Vec q13 :=
  ⟨isOrder_O1, isOrder_O2, O1_ne_O2, conj_O1_O2, ζv_mem_O1, ζb_mem_O2, ζb_not_mem_O1,
    orderOf_ζv, orderOf_ζb, ζv_mem_Vec, ζb_not_mem_Vec⟩

end CliffAuto.CasesSmall.Ex570
