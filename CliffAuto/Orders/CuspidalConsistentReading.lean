import CliffAuto.Orders.CuspidalIndefiniteOrder

/-!
# `cor:Euclidean-implies-unimodular` in the consistent `defn:CliffordGroup` reading

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`cor:Euclidean-implies-unimodular` (L3135-3137): "If `R` is a right Clifford-Euclidean order then
it is right cuspidally principal." Definition `def:cpir` (L3125-3130): `R` is right cuspidally
principal if every `v ∈ Vec(K)` is `c⁻¹ d` for some `(a b; c d) ∈ SL_2(R)`. Proof: L3141-3152.
`def:clifford-euclidean` (L2947-2960) with `R^mon` the `defn:CliffordGroup` monoid (L2944).
NIGHT-QUEUE item 40, following item 36 (`Orders/CuspidalIndefiniteOrder.lean`).

## The reading

Item 36 showed the corollary fails for `stdO = ℤ⟨e₁, e₂⟩ ⊆ Clf(ℚ², x² - y²)` when the Euclidean
property uses the `defn:CliffordGroup` monoid but `SL_2` uses `C^× ∪ {0}`. Here both use the
`defn:CliffordGroup` monoid, as L2944 says: `SL_2(stdO)` is `IsSL2OMon stdO`
(`eqn:clifford-algebraic` ∩ `M_2(stdO)`, entries in `cliffordMonoid`, which in this algebra is
all of `Clf qf`).

## Results

* (a) `sl2MonStdO`, `isSL2OMon_stdO_group`: **`IsSL2OMon stdO` is a group.** In `Clf qf` the
  Clifford vectors are exactly the `*`-fixed elements (`mem_Vec_iff_transpose`), so the
  conditions read `g Ω g^* = Ω` with `Ω = (0 1; -1 0)` and `g^*` the `*`-transpose. Products
  are handled by the free-ring identities `row_vec`, `prod_det`; the inverse is the Clifford
  adjugate `(d^*, -b^*; -c^*, a^*)` (`mul_cliffordAdj`; `cliffordAdj_mul` by Dedekind
  finiteness of the finite-dimensional algebra `M_2(Clf qf)`). Zero-divisor entries do not
  break closure (also checked numerically on random samples before the proof).
* (b) `not_principal_v₁`: **the rational isotropic cusp `v₁ = (1 + e₂)/2` is not `c⁻¹ d` for
  any `g ∈ IsSL2OMon stdO`.** Norm argument: `c (v₁ a^* - b^*) = 1` with both reduced norms
  integers, while `c v₁ ∈ stdO` forces `nrd(c)` even. Equivalently the right ideal
  `2 stdO + (1 + e₂) stdO` is not principal (all its elements have reduced norm in `4ℤ`, its
  index is `4`).
* Headline `euclidean_not_cuspidallyPrincipalMon_stdO`: `stdO` is a `*`-stable order, right
  Clifford-Euclidean in the L2944 reading (`covering_stdO`), and not right cuspidally
  principal in the same reading. **The corollary is false for `stdO` in the fully consistent
  L2944 reading.** Integral cusps are principal (`cusp_mon_of_mem`); the failure needs a
  denominator.

## Where the printed proof breaks

Write `v₁ = x⁻¹ y` with `x = 2`, `y = 1 + e₂` (`x y^* ∈ Vec`). The Euclidean algorithm (L3143-3146)
stops at once at the remainder `r₀ = 1 + e₂` (`q₀ = 0`, `N(r₀) = 0 < 4`), a nonzero
zero-divisor, so no further division is possible and "until `r_i = 0` is reached" (L3146) never
happens. The step "Because `v` has nonzero norm it is not a zero-divisor" (L3152) is exactly
what fails: `2R + (1+e₂)R` is not of the form `vR`. `not_principal_v₁` shows no other route
completes a matrix either.

## Divergences

* `def:cpir`'s `Vec(K)` is `Vec qf` (the `ℚ`-span of `1, e₁, e₂`); `c⁻¹` is `Ring.inverse c`
  with `c` a unit, as in `WeakEuclidean.IsRightCuspidallyPrincipal`.
* `SL_2(R)` is `IsSL2OMon` (introduced in item 36), not the manuscript's
  `def:clifford-bianchi-groups` (L462-464, positive definite only): this is the reading the task
  asks for, with the `defn:CliffordGroup` monoid of L2944 used for `SL_2` too.
* The Euclidean property is `CoveringRadius.IsRightCliffordEuclideanWith` (`covering_stdO`).
* Only the right version (first sentence) of the corollary is treated.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.CuspidalConsistentReading
open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder
open CliffAuto.Orders.CuspidalIndefiniteOrder

local notation "T" => transpose qf

instance : Module.Finite ℚ (Clf qf) := Module.Finite.equiv eE.symm.toLinearEquiv
instance : IsArtinianRing (Matrix (Fin 2) (Fin 2) (Clf qf)) := IsArtinianRing.of_finite ℚ _

theorem mem_Vec_iff_transpose (x : Clf qf) : x ∈ Vec qf ↔ T x = x := by
  rw [mem_Vec_iff_imK]
  constructor
  · intro h
    apply eE.injective
    rw [eE_transpose]
    ext <;> simp [CasesSmall.rev, h]
  · intro h
    have h1 := congrArg (fun z => (eE z).imK) h
    simp only [eE_transpose, CasesSmall.rev] at h1
    linarith

theorem mul_T_mem_Vec_iff (x y : Clf qf) : x * T y ∈ Vec qf ↔ x * T y = y * T x := by
  rw [mem_Vec_iff_transpose, transpose_mul, transpose_transpose, eq_comm]

theorem T_one : T (1 : Clf qf) = 1 := transpose_one' qf

theorem det_rev {a b c d : Clf qf} (h : a * T d - b * T c = 1) : d * T a - c * T b = 1 := by
  have := congrArg T h
  rwa [map_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    T_one] at this

theorem row_vec {x y a' b' c' d' : Clf qf} (hxy : x * T y = y * T x)
    (h1 : a' * T b' = b' * T a') (h2 : c' * T d' = d' * T c')
    (h3 : a' * T d' - b' * T c' = 1) (h4 : d' * T a' - c' * T b' = 1) :
    (x * a' + y * c') * T (x * b' + y * d') = (x * b' + y * d') * T (x * a' + y * c') := by
  simp only [map_add, transpose_mul]
  rw [← sub_eq_zero]
  have key : (x * a' + y * c') * (T b' * T x + T d' * T y) -
      (x * b' + y * d') * (T a' * T x + T c' * T y) =
      x * (a' * T b' - b' * T a') * T x + x * (a' * T d' - b' * T c' - 1) * T y -
        y * (d' * T a' - c' * T b' - 1) * T x + y * (c' * T d' - d' * T c') * T y +
        (x * T y - y * T x) := by noncomm_ring
  rw [key, sub_eq_zero.2 h1, sub_eq_zero.2 h2, sub_eq_zero.2 h3, sub_eq_zero.2 h4,
    sub_eq_zero.2 hxy]
  simp

theorem prod_det {a b c d a' b' c' d' : Clf qf}
    (h0 : a * T d - b * T c = 1)
    (h1 : a' * T b' = b' * T a') (h2 : c' * T d' = d' * T c')
    (h3 : a' * T d' - b' * T c' = 1) (h4 : d' * T a' - c' * T b' = 1) :
    (a * a' + b * c') * T (c * b' + d * d') - (a * b' + b * d') * T (c * a' + d * c') = 1 := by
  simp only [map_add, transpose_mul]
  rw [← sub_eq_zero]
  have key : (a * a' + b * c') * (T b' * T c + T d' * T d) -
      (a * b' + b * d') * (T a' * T c + T c' * T d) - 1 =
      a * (a' * T b' - b' * T a') * T c + a * (a' * T d' - b' * T c' - 1) * T d -
        b * (d' * T a' - c' * T b' - 1) * T c + b * (c' * T d' - d' * T c') * T d +
        (a * T d - b * T c - 1) := by noncomm_ring
  rw [key, sub_eq_zero.2 h1, sub_eq_zero.2 h2, sub_eq_zero.2 h3, sub_eq_zero.2 h4,
    sub_eq_zero.2 h0]
  simp

/-! ### (a) `IsSL2OMon 𝒪` is a group -/

theorem isSL2OMon_iff (O : Subring (Clf qf)) (g : Matrix (Fin 2) (Fin 2) (Clf qf)) :
    IsSL2OMon O g ↔ g 0 0 * T (g 1 1) - g 0 1 * T (g 1 0) = 1 ∧
      g 0 0 * T (g 0 1) = g 0 1 * T (g 0 0) ∧ g 1 0 * T (g 1 1) = g 1 1 * T (g 1 0) ∧
      ∀ i j, g i j ∈ O := by
  unfold IsSL2OMon
  rw [mul_T_mem_Vec_iff, mul_T_mem_Vec_iff]
  simp only [pseudodet, mem_cliffordMonoid, implies_true, true_and]

theorem isSL2OMon_one (O : Subring (Clf qf)) : IsSL2OMon O 1 := by
  rw [isSL2OMon_iff]
  refine ⟨by simp, by simp, by simp, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]

theorem isSL2OMon_mul {O : Subring (Clf qf)} {g h : Matrix (Fin 2) (Fin 2) (Clf qf)}
    (hg : IsSL2OMon O g) (hh : IsSL2OMon O h) : IsSL2OMon O (g * h) := by
  rw [isSL2OMon_iff] at hg hh ⊢
  obtain ⟨g0, g1, g2, gO⟩ := hg
  obtain ⟨h0, h1, h2, hO⟩ := hh
  have h4 := det_rev h0
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨prod_det g0 h1 h2 h0 h4, row_vec g1 h1 h2 h0 h4, row_vec g2 h1 h2 h0 h4,
    fun i j => add_mem (mul_mem (gO _ _) (hO _ _)) (mul_mem (gO _ _) (hO _ _))⟩

theorem mul_cliffordAdj {O : Subring (Clf qf)} {g : Matrix (Fin 2) (Fin 2) (Clf qf)}
    (hg : IsSL2OMon O g) : g * cliffordAdj qf g = 1 := by
  rw [isSL2OMon_iff] at hg
  obtain ⟨g0, g1, g2, -⟩ := hg
  have g4 := det_rev g0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cliffordAdj, ← sub_eq_add_neg]
  · exact g0
  · rw [g1]; abel
  · rw [g2]; abel
  · rw [neg_add_eq_sub]; exact g4

theorem cliffordAdj_mul {O : Subring (Clf qf)} {g : Matrix (Fin 2) (Fin 2) (Clf qf)}
    (hg : IsSL2OMon O g) : cliffordAdj qf g * g = 1 :=
  mul_eq_one_comm.1 (mul_cliffordAdj hg)

theorem isSL2OMon_cliffordAdj {O : Subring (Clf qf)} (hO : ∀ x ∈ O, T x ∈ O)
    {g : Matrix (Fin 2) (Fin 2) (Clf qf)} (hg : IsSL2OMon O g) :
    IsSL2OMon O (cliffordAdj qf g) := by
  have e := cliffordAdj_mul hg
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, cliffordAdj, ← sub_eq_add_neg] at e00 e01 e10
  rw [isSL2OMon_iff] at hg ⊢
  obtain ⟨-, -, -, gO⟩ := hg
  simp only [cliffordAdj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    map_neg, transpose_transpose, mul_neg, neg_mul, neg_neg]
  refine ⟨?_, ?_, ?_, fun i j => ?_⟩
  · exact e00
  · rw [neg_inj]; exact sub_eq_zero.1 e01
  · rw [neg_inj]
    rw [neg_add_eq_sub] at e10
    exact (sub_eq_zero.1 e10).symm
  · fin_cases i <;> fin_cases j <;> simp [hO _ (gO _ _)]

/-- **(a) `IsSL2OMon stdO` is a group.** The matrices `g ∈ M_2(stdO)` with entries in the
`defn:CliffordGroup` monoid, `Δ(g) = 1` and `a b^*, c d^* ∈ Vec` form a subgroup of the unit
group of `M_2(Clf qf)`; the inverse is the Clifford adjugate `(d^*, -b^*; -c^*, a^*)`. -/
noncomputable def sl2MonStdO : Subgroup (Matrix (Fin 2) (Fin 2) (Clf qf))ˣ where
  carrier := {u | IsSL2OMon stdO (u : Matrix (Fin 2) (Fin 2) (Clf qf))}
  one_mem' := isSL2OMon_one stdO
  mul_mem' := fun ha hb => isSL2OMon_mul ha hb
  inv_mem' := by
    intro u hu
    change IsSL2OMon stdO ((u⁻¹ : (Matrix (Fin 2) (Fin 2) (Clf qf))ˣ) : Matrix _ _ _)
    rw [Units.inv_eq_of_mul_eq_one_right (mul_cliffordAdj hu)]
    exact isSL2OMon_cliffordAdj (fun _ hx => transpose_mem hx) hu

/-- Every `g ∈ IsSL2OMon stdO` is invertible in `M_2(Clf qf)`, with inverse in
`IsSL2OMon stdO`, and products stay in `IsSL2OMon stdO`. -/
theorem isSL2OMon_stdO_group :
    IsSL2OMon stdO 1 ∧
    (∀ g h, IsSL2OMon stdO g → IsSL2OMon stdO h → IsSL2OMon stdO (g * h)) ∧
    (∀ g, IsSL2OMon stdO g → ∃ h, IsSL2OMon stdO h ∧ g * h = 1 ∧ h * g = 1) :=
  ⟨isSL2OMon_one stdO, fun _ _ => isSL2OMon_mul, fun _ hg =>
    ⟨_, isSL2OMon_cliffordAdj (fun _ hx => transpose_mem hx) hg, mul_cliffordAdj hg,
      cliffordAdj_mul hg⟩⟩

/-! ### (b) The rational isotropic cusp `(1 + e₂)/2` is not principal -/

theorem mk_sub_mk (a b c d a' b' c' d' : ℚ) :
    (⟨a, b, c, d⟩ : H) - ⟨a', b', c', d'⟩ = ⟨a - a', b - b', c - c', d - d'⟩ := by
  ext <;> simp

/-- The rational isotropic cusp `v₁ = (1 + e₂)/2`. -/
noncomputable def v₁ : Clf qf := eE.symm ⟨1 / 2, 0, 1 / 2, 0⟩

theorem v₁_mem_Vec : v₁ ∈ Vec qf := by
  rw [v₁, mem_Vec_iff_imK, eE.apply_symm_apply]

/-- **`v₁ = (1 + e₂)/2` is not `c⁻¹ d` for any `(a b; c d) ∈ IsSL2OMon stdO`.**
From `Δ(g) = 1` and its transpose, `c (v₁ a^* - b^*) = 1`, so
`nrd(c) · nrd(v₁ a^* - b^*) = 1`. Both factors are integers: `nrd(c) ∈ ℤ` as `c ∈ stdO`, and
`nrd(v₁ α - β) = (α₀ + α₂)(β₂ - β₀) - (α₁ - α₃)(β₁ + β₃) + nrd(β)` for `α, β ∈ stdO`. But
`d = c v₁ ∈ stdO` forces `c₀ + c₂, c₁ + c₃ ∈ 2ℤ`, hence `nrd(c) = c₀² + c₁² - c₂² - c₃²` is
even: a contradiction. (Equivalently: the right ideal `2 stdO + (1 + e₂) stdO` would be
principal, generated by `2 c⁻¹`.) -/
theorem not_principal_v₁ :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (Clf qf),
      IsSL2OMon stdO g ∧ IsUnit (g 1 0) ∧ Ring.inverse (g 1 0) * g 1 1 = v₁ := by
  rintro ⟨g, hg, hc, hcd⟩
  have hd : g 1 1 = g 1 0 * v₁ := by
    rw [← hcd, ← mul_assoc, Ring.mul_inverse_cancel _ hc, one_mul]
  rw [isSL2OMon_iff] at hg
  obtain ⟨g0, -, -, gO⟩ := hg
  have g4 := det_rev g0
  rw [hd, mul_assoc, ← mul_sub] at g4
  have hn := congrArg (fun z => nq (eE z)) g4
  simp only [map_mul, map_sub, map_one, nq_mul] at hn
  obtain ⟨p, q, r, s, hcq⟩ := gO 1 0
  obtain ⟨a0, a1, a2, a3, ha⟩ := transpose_mem (gO 0 0)
  obtain ⟨b0, b1, b2, b3, hb⟩ := transpose_mem (gO 0 1)
  obtain ⟨m0, m1, m2, m3, hdq⟩ := gO 1 1
  have hv : eE v₁ = ⟨1 / 2, 0, 1 / 2, 0⟩ := eE.apply_symm_apply _
  rw [hd, map_mul, hcq, hv, mk_mul_mk] at hdq
  have e0 := congrArg QuaternionAlgebra.re hdq
  have e1 := congrArg QuaternionAlgebra.imI hdq
  simp only at e0 e1
  have h0 : p + r = 2 * m0 := by
    have : (p : ℚ) + r = 2 * m0 := by linarith
    exact_mod_cast this
  have h1 : q + s = 2 * m1 := by
    have : (q : ℚ) + s = 2 * m1 := by linarith
    exact_mod_cast this
  rw [hcq, hv, ha, hb, mk_mul_mk] at hn
  have hn1 : nq 1 = 1 := by simp [nq]
  rw [hn1] at hn
  have hn' : ((p * p + q * q - r * r - s * s : ℤ) : ℚ) *
      (((a0 + a2) * (b2 - b0) - (a1 - a3) * (b1 + b3) +
        (b0 * b0 + b1 * b1 - b2 * b2 - b3 * b3) : ℤ) : ℚ) = 1 := by
    rw [← hn]
    rw [mk_sub_mk]
    simp only [nq]
    push_cast
    ring
  have hz : (p * p + q * q - r * r - s * s) *
      ((a0 + a2) * (b2 - b0) - (a1 - a3) * (b1 + b3) +
        (b0 * b0 + b1 * b1 - b2 * b2 - b3 * b3)) = 1 := by
    exact_mod_cast hn'
  have hev : p * p + q * q - r * r - s * s = 2 * (m0 * (p - r) + m1 * (q - s)) := by
    linear_combination (p - r) * h0 + (q - s) * h1
  rw [hev, mul_assoc] at hz
  omega

/-- `def:cpir` (L3125-3130) in the consistent `defn:CliffordGroup` reading: every `v ∈ Vec(K)`
is `c⁻¹ d` for some `(a b; c d) ∈ IsSL2OMon 𝒪` with `c` a unit. -/
def IsRightCuspidallyPrincipalMon (O : Subring (Clf qf)) : Prop :=
  ∀ v ∈ Vec qf, ∃ g : Matrix (Fin 2) (Fin 2) (Clf qf),
    IsSL2OMon O g ∧ IsUnit (g 1 0) ∧ Ring.inverse (g 1 0) * g 1 1 = v

theorem not_cuspidallyPrincipalMon_stdO : ¬ IsRightCuspidallyPrincipalMon stdO :=
  fun h => not_principal_v₁ (h v₁ v₁_mem_Vec)

/-- **Headline: `cor:Euclidean-implies-unimodular` (L3135-3137) is false for `stdO` in the
consistent L2944 reading.** For `q = x² - y²` on `ℚ²`, `stdO = ℤ⟨e₁, e₂⟩` is a `*`-stable order,
right Clifford-Euclidean for `N = |nrd|` with `R^mon = 𝒪 ∩` the `defn:CliffordGroup` monoid
(`def:clifford-euclidean`, L2947-2960, as L2944 says), and with `SL_2(stdO)` read with the same
monoid (`IsSL2OMon`, a group by `isSL2OMon_stdO_group`) it is **not** right cuspidally principal
(`def:cpir`): the rational cusp `(1 + e₂)/2` is not `c⁻¹ d`. -/
theorem euclidean_not_cuspidallyPrincipalMon_stdO :
    qf.Nondegenerate ∧ IsOrder stdO ∧ IsStarStable qf stdO ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf stdO N ∧
      ¬ IsRightCuspidallyPrincipalMon stdO :=
  ⟨qH_nondegenerate two_ne_zero (by norm_num) (by norm_num), isOrder_stdO, stdO_starStable,
    covering_stdO, not_cuspidallyPrincipalMon_stdO⟩


end CliffAuto.Orders.CuspidalConsistentReading
