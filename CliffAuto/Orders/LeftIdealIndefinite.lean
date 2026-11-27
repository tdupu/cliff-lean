import CliffAuto.Orders.GcdAlgorithm
import CliffAuto.Orders.CuspidalMaximalOrder

/-!
# Left ideals of `stdO`: the intro claim L848-849 and the left sentence of `cor:Euclidean-implies-unimodular`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`. NIGHT-QUEUE item 45,
following items 37 (`Orders/QuasiEuclidean.lean`), 40 (`Orders/CuspidalConsistentReading.lean`),
42 (`Orders/GcdAlgorithm.lean`) and 44 (`Orders/CuspidalMaximalOrder.lean`).

* Intro, L848-849 (`sec:algorithms-intro`): "This, for example, tells us that for a
  Clifford-Euclidean order every left ideal `𝒪α+𝒪β` with `α,β∈𝒪^mon` and `α^*β∈Vec(K)` is
  principal (and similarly for right ideals)".
* `cor:Euclidean-implies-unimodular` (L3135-3137): "If `R` is a right Clifford-Euclidean order
  then it is right cuspidally principal. A similar statement holds for left Clifford-Euclidean
  orders." `def:cpir` (L3125-3130) defines only the right notion (`c⁻¹d = v`).
* L2991-2996: "if `𝒪` is right Clifford-Euclidean then `𝒪^*` is left Clifford-Euclidean. Since
  Definition `def:clifford-euclidean` requires `𝒪^*=𝒪`, a right Clifford-Euclidean order is also
  left Clifford-Euclidean, for the norm `x↦N(x^*)`, so we simply call it Clifford-Euclidean."
  So "Clifford-Euclidean" at L849 means right Clifford-Euclidean (`def:clifford-euclidean`,
  L2947-2960), which by L2996 is also left Clifford-Euclidean.
* `R^mon` is the `defn:CliffordGroup` monoid (L2944), as in items 37, 40, 44.

## Setting

`qf = x² - y²` on `ℚ²`, `Clf qf ≅ (-1, 1 / ℚ) ≅ M₂(ℚ)`, `stdO = ℤ⟨e₁, e₂⟩` (non-maximal,
`*`-stable order), `Λ ≅ M₂(ℤ)` the maximal order of item 44 (`stdO < Λ`). In this algebra every
element lies in `cliffordMonoid`. `α = aEx = 1 + e₂` (a nonzero zero-divisor, `N(α) = 0`),
`β = bEx = 2`, from item 37. Left ideals are GcdAlgorithm's `leftSpan O α β = 𝒪α + 𝒪β` and
`leftPrincipal O g = 𝒪g`; right ideals are `WeakEuclidean.rightSpan`.

## Results

* `IsLeftCliffordEuclideanWith` (new definition): `def:clifford-euclidean` with the left division
  `y = c x + r` and vector condition `x^* y ∈ Vec(𝒪)` (the `*`-image of the right one).
  `left_of_right`: **L2996 holds** for `CoveringRadius.IsRightCliffordEuclideanWith`, norm
  `x ↦ N(x^*)`, provided `*` preserves `R^mon` (`hT`; automatic here). `leftEuclidean_stdO`.
* (1) `cliffordEuclidean_stdO_ideal_not_principal`: **L849 is false for `stdO` in the L2944
  reading, on both sides.** `stdO` is right (`covering_stdO`) and left (`leftEuclidean_stdO`)
  Clifford-Euclidean, `α, β ∈ 𝒪^mon`, `α^*β ∈ Vec(K)` (and `αβ^* ∈ Vec(K)`), yet
  `𝒪α + 𝒪β ≠ 𝒪g` and `α𝒪 + β𝒪 ≠ g𝒪` for every `g ∈ Clf qf` (`not_leftPrincipal`,
  `not_rightPrincipal`). Core `no_left_gcd`: every element of `𝒪(1 + e₂) + 2𝒪` has reduced norm
  in `4ℤ`, so `2 = v g` forces `nrd(v) = ±1`, and then `nrd(v)(1 + e₂) = 2 u v̄` has even real
  part. The right case follows by applying `*` (`α^* = α`, `β^* = β`). This settles item 37's
  right ideal as a principality statement and confirms the guess in MANUSCRIPT-ADJUSTMENTS 16a.
* (2) `leftEuclidean_not_leftCuspidallyPrincipalMon_stdO`: **the left sentence of the
  corollary (L3136) fails for `stdO`** in the consistent L2944 reading (`SL_2 = IsSL2OMon`). The
  cusp `v₁ = (1 + e₂)/2 = v₁^*` is not `a c⁻¹ = g(∞)` for any `g ∈ IsSL2OMon stdO`
  (`not_leftPrincipal_v₁`: `(v₁ d - b) c^* = 1` with `nrd(c)` even). The conjunction also
  records item 40's failure of the right sentence.
* (3) `maximal_Λ_left_contrast`: for the maximal order `Λ`, everything holds on these examples:
  `Λ` is right and left Clifford-Euclidean, `Λ(1 + e₂) + Λ2 = Λ2` (`leftSpan_Λ`, since
  `1 + e₂ = v₁ · 2` with `v₁ ∈ Λ`), `(1 + e₂)Λ + 2Λ = 2Λ` (`rightSpan_Λ`), and `Λ` is right
  (item 44) and left (`leftPrincipal_Λ`, by the Clifford adjugate) cuspidally principal.

## Divergences

* Left Clifford-Euclidean and left cuspidal principality are not defined in the tex.
  `IsLeftCliffordEuclideanWith` follows L2991-2995 (left division `y = qx + r`, approximating
  `yx⁻¹`); its vector condition `x^*y ∈ Vec(𝒪)` is the `*`-image of condition 2.
  `IsLeftCuspidallyPrincipalMon` asks `v = a c⁻¹ = g(∞)` (first column), the `*`-image of
  `def:cpir`'s `c⁻¹d`. Its `SL_2` is item 36's `IsSL2OMon` (the L2944 monoid), as in items 40, 44.
* "Principal" is `𝒪α + 𝒪β = 𝒪g` as sets, with `g` arbitrary in `Clf qf` (necessarily `g ∈ 𝒪`).
* "`α^*β ∈ Vec(K)`" is `transpose α * β ∈ Vec qf`.
* `left_of_right` needs `hT` (`*` preserves `R^mon`), as GcdAlgorithm's `gcd_correct_CM`;
  "order" is not used there (any `*`-stable subring).
* For `Λ` only the specific ideals and cusps are treated, not the left-principal-ideal property
  of all of `M₂(ℤ)`; the cusp statement covers all `v ∈ Vec(K)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.LeftIdealIndefinite

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder
open CliffAuto.Orders.GcdAlgorithm (leftSpan leftPrincipal)

/-! ### Left Clifford-Euclidean (L2991-2996) -/

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable (q : QuadraticForm ℚ W)

/-- The left Clifford-Euclidean property (L2991-2996): `def:clifford-euclidean` with the left
division `y = c x + r` (approximating `y x⁻¹`), whose vector condition is the `*`-image
`x^* y ∈ Vec(R)` of the right condition `x y^* ∈ Vec(R)`. `R^mon = 𝒪 ∩ cliffordMonoid` (L2944). -/
def IsLeftCliffordEuclideanWith (O : Subring (Clf q)) (N : Clf q → ℕ) : Prop :=
  CoveringRadius.StarStable q O ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → (N x = 0 ↔ CoveringRadius.IsZeroDivisorIn q O x)) ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → ∀ y ∈ O, y ∈ cliffordMonoid q → 0 < N x →
      transpose q x * y ∈ (O : Set (Clf q)) ∩ Vec q →
      ∃ c ∈ (O : Set (Clf q)) ∩ Vec q, ∃ r ∈ O, r ∈ cliffordMonoid q ∧
        y = c * x + r ∧ N r < N x)

variable {q}

omit [FiniteDimensional ℚ W] in
theorem zd_transpose_iff {O : Subring (Clf q)} (hS : CoveringRadius.StarStable q O) {x : Clf q} :
    CoveringRadius.IsZeroDivisorIn q O (transpose q x) ↔ CoveringRadius.IsZeroDivisorIn q O x := by
  have one : ∀ z : Clf q, CoveringRadius.IsZeroDivisorIn q O z →
      CoveringRadius.IsZeroDivisorIn q O (transpose q z) := by
    rintro z ⟨y, hy, hy0, h | h⟩
    · refine ⟨transpose q y, hS _ hy, fun h0 => hy0 ?_, Or.inr ?_⟩
      · simpa [transpose_transpose] using congrArg (transpose q) h0
      · rw [← transpose_mul, h, map_zero]
    · refine ⟨transpose q y, hS _ hy, fun h0 => hy0 ?_, Or.inl ?_⟩
      · simpa [transpose_transpose] using congrArg (transpose q) h0
      · rw [← transpose_mul, h, map_zero]
  exact ⟨fun h => by simpa [transpose_transpose] using one _ h, one x⟩

omit [FiniteDimensional ℚ W] in
/-- **L2996: a right Clifford-Euclidean order is left Clifford-Euclidean for the norm
`x ↦ N(x^*)`**, provided `*` preserves `R^mon` (`hT`; automatic in `Clf(x² - y²)`, where every
element lies in `cliffordMonoid`). -/
theorem left_of_right {O : Subring (Clf q)} {N : Clf q → ℕ}
    (hT : ∀ x ∈ O, x ∈ cliffordMonoid q → transpose q x ∈ cliffordMonoid q)
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O N) :
    IsLeftCliffordEuclideanWith q O (fun x => N (transpose q x)) := by
  obtain ⟨hS, hZ, hD⟩ := hE
  refine ⟨hS, fun x hx hm => ?_, ?_⟩
  · rw [hZ _ (hS _ hx) (hT _ hx hm), zd_transpose_iff hS]
  rintro x hx hxm y hy hym hN ⟨hO, hV⟩
  have hV' : transpose q x * transpose q (transpose q y) ∈ (O : Set (Clf q)) ∩ Vec q := by
    rw [transpose_transpose]; exact ⟨hO, hV⟩
  obtain ⟨c, ⟨hcO, hcV⟩, r, hrO, hrm, hyr, hlt⟩ :=
    hD _ (hS _ hx) (hT _ hx hxm) _ (hS _ hy) (hT _ hy hym) hN hV'
  refine ⟨c, ⟨hcO, hcV⟩, transpose q r, hS _ hrO, hT _ hrO hrm, ?_, ?_⟩
  · have := congrArg (transpose q) hyr
    rwa [transpose_transpose, map_add, transpose_mul, transpose_transpose,
      transpose_eq_self_of_mem_Vec q hcV] at this
  · simpa [transpose_transpose] using hlt

end Generic

/-! ### `stdO` -/

section StdO

open CliffAuto.Orders.QuasiEuclidean (aEx bEx aEx_mem bEx_mem aEx_ne_zero central)

local notation "T" => transpose qf

/-- `stdO` is left Clifford-Euclidean for `x ↦ N(x^*)` (L2996, via `left_of_right`). -/
theorem leftEuclidean_stdO : IsLeftCliffordEuclideanWith qf stdO (fun x => N (T x)) :=
  left_of_right (fun _ _ _ => mem_cliffordMonoid _) covering_stdO

theorem T_aEx : T aEx = aEx := by
  apply eE.injective; rw [eE_transpose, QuasiEuclidean.aEx, eE.apply_symm_apply]
  ext <;> simp [CasesSmall.rev]

theorem T_bEx : T bEx = bEx := by
  apply eE.injective; rw [eE_transpose, QuasiEuclidean.bEx, eE.apply_symm_apply]
  ext <;> simp [CasesSmall.rev]

theorem T_aEx_mul_bEx_mem_Vec : T aEx * bEx ∈ Vec qf := by
  rw [T_aEx, mem_Vec_iff_imK, map_mul, QuasiEuclidean.aEx, QuasiEuclidean.bEx,
    eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk]
  simp

theorem aEx_mul_T_bEx_mem_Vec : aEx * T bEx ∈ Vec qf := by
  rw [T_bEx, mem_Vec_iff_imK, map_mul, QuasiEuclidean.aEx, QuasiEuclidean.bEx,
    eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk]
  simp

/-- **Core: no left gcd of `(1 + e₂, 2)` in `stdO`.** There is no `g = x a + y b` with
`a = u g`, `b = v g`, `x, y, u, v ∈ stdO` (`a = 1 + e₂`, `b = 2`). Proof: the reduced norm of
`x (1 + e₂) + 2 y` is divisible by `4`, so `2 = v g` forces `nrd(v) = ±1`; then
`nrd(v) (1 + e₂) = u g nrd(v) = 2 u v̄`, whose real part is even, a contradiction. -/
theorem no_left_gcd :
    ¬ ∃ g : Clf qf, ∃ x ∈ stdO, ∃ y ∈ stdO, g = x * aEx + y * bEx ∧
      (∃ u ∈ stdO, aEx = u * g) ∧ (∃ v ∈ stdO, bEx = v * g) := by
  rintro ⟨g, x, hx, y, hy, hgxy, ⟨u, hu, hau⟩, ⟨v, hv, hbv⟩⟩
  obtain ⟨x0, x1, x2, x3, hX⟩ := hx
  obtain ⟨y0, y1, y2, y3, hY⟩ := hy
  obtain ⟨u0, u1, u2, u3, hU⟩ := hu
  obtain ⟨v0, v1, v2, v3, hV⟩ := hv
  have hG : eE g = ⟨((x0 + x2 + 2 * y0 : ℤ) : ℚ), ((x1 + x3 + 2 * y1 : ℤ) : ℚ),
      ((x0 + x2 + 2 * y2 : ℤ) : ℚ), ((x1 + x3 + 2 * y3 : ℤ) : ℚ)⟩ := by
    rw [hgxy, map_add, map_mul, map_mul, QuasiEuclidean.aEx, QuasiEuclidean.bEx,
      eE.apply_symm_apply, eE.apply_symm_apply, hX, hY, mk_mul_mk, mk_mul_mk]
    ext <;> simp <;> ring
  set M : ℤ := (x0 + x2) * (y0 - y2) + (y0 * y0 - y2 * y2) + (x1 + x3) * (y1 - y3) +
    (y1 * y1 - y3 * y3) with hM
  have hnqG : nq (eE g) = ((4 * M : ℤ) : ℚ) := by
    rw [hG, hM]; simp only [nq]; push_cast; ring
  have h1 : eE v * eE g = ⟨2, 0, 0, 0⟩ := by
    rw [← map_mul, ← hbv, QuasiEuclidean.bEx, eE.apply_symm_apply]
  have h2 : eE u * eE g = ⟨1, 0, 1, 0⟩ := by
    rw [← map_mul, ← hau, QuasiEuclidean.aEx, eE.apply_symm_apply]
  have h4 : ((4 : ℤ) : ℚ) = ((nqZ v0 v1 v2 v3 * (4 * M) : ℤ) : ℚ) := by
    have := congrArg nq h1
    rw [nq_mul, hnqG, hV, nq_int] at this
    push_cast at this ⊢
    rw [this]; simp [nq]; norm_num
  have h4' : (4 : ℤ) = nqZ v0 v1 v2 v3 * (4 * M) := by exact_mod_cast h4
  have hMn : nqZ v0 v1 v2 v3 * M = 1 := by linarith
  have hn := Int.eq_one_or_neg_one_of_mul_eq_one hMn
  have key : (⟨1, 0, 1, 0⟩ : H) * ⟨nq (eE v), 0, 0, 0⟩ =
      eE u * cj (eE v) * (⟨2, 0, 0, 0⟩ : H) :=
    calc (⟨1, 0, 1, 0⟩ : H) * ⟨nq (eE v), 0, 0, 0⟩
        = eE u * eE g * ⟨nq (eE v), 0, 0, 0⟩ := by rw [h2]
      _ = eE u * (⟨nq (eE v), 0, 0, 0⟩ * eE g) := by rw [mul_assoc, central]
      _ = eE u * (cj (eE v) * eE v * eE g) := by rw [cj_mul_self]
      _ = eE u * cj (eE v) * (eE v * eE g) := by simp only [mul_assoc]
      _ = eE u * cj (eE v) * (⟨2, 0, 0, 0⟩ : H) := by rw [h1]
  have hre := congrArg QuaternionAlgebra.re key
  rw [hV, hU, nq_int] at hre
  simp only [cj, mk_mul_mk] at hre
  have hZ : (nqZ v0 v1 v2 v3 : ℤ) = 2 * (u0 * v0 + u1 * v1 - u2 * v2 - u3 * v3) := by
    have : ((nqZ v0 v1 v2 v3 : ℤ) : ℚ) =
        ((2 * (u0 * v0 + u1 * v1 - u2 * v2 - u3 * v3) : ℤ) : ℚ) := by
      push_cast; linear_combination hre
    exact_mod_cast this
  generalize u0 * v0 + u1 * v1 - u2 * v2 - u3 * v3 = k at hZ
  rcases hn with hn | hn <;> omega

/-- **The left ideal `stdO (1 + e₂) + stdO 2` is not principal**, with a generator `g` allowed
anywhere in `Clf qf`. -/
theorem not_leftPrincipal :
    ¬ ∃ g : Clf qf, leftSpan stdO aEx bEx = leftPrincipal stdO g := by
  rintro ⟨g, hEq⟩
  have hg : g ∈ leftSpan stdO aEx bEx := by
    rw [hEq]; exact ⟨1, one_mem _, (one_mul g).symm⟩
  have ha : aEx ∈ leftPrincipal stdO g := by
    rw [← hEq]; exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  have hb : bEx ∈ leftPrincipal stdO g := by
    rw [← hEq]; exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  obtain ⟨x, hx, y, hy, hgxy⟩ := hg
  exact no_left_gcd ⟨g, x, hx, y, hy, hgxy, ha, hb⟩

/-- **The right ideal `(1 + e₂) stdO + 2 stdO` is not principal** (L849 "and similarly for right
ideals"), by applying `*` to `no_left_gcd`. -/
theorem not_rightPrincipal :
    ¬ ∃ g : Clf qf, WeakEuclidean.rightSpan stdO aEx bEx = {z | ∃ u ∈ stdO, z = g * u} := by
  rintro ⟨g, hEq⟩
  have hg : g ∈ WeakEuclidean.rightSpan stdO aEx bEx := by
    rw [hEq]; exact ⟨1, one_mem _, (mul_one g).symm⟩
  have ha : aEx ∈ {z | ∃ u ∈ stdO, z = g * u} := by
    rw [← hEq]; exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  have hb : bEx ∈ {z | ∃ u ∈ stdO, z = g * u} := by
    rw [← hEq]; exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  obtain ⟨x, hx, y, hy, hgxy⟩ := hg
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, hv, hbv⟩ := hb
  refine no_left_gcd ⟨T g, T x, transpose_mem hx, T y, transpose_mem hy, ?_,
    ⟨T u, transpose_mem hu, ?_⟩, ⟨T v, transpose_mem hv, ?_⟩⟩
  · rw [hgxy, map_add, transpose_mul, transpose_mul, T_aEx, T_bEx]
  · rw [← transpose_mul, ← hau, T_aEx]
  · rw [← transpose_mul, ← hbv, T_bEx]

/-- **Headline (1): the intro claim L848-849 fails for `stdO`.** `stdO ⊂ Clf(ℚ², x² - y²)` is a
`*`-stable order, right Clifford-Euclidean (`covering_stdO`) and left Clifford-Euclidean
(`leftEuclidean_stdO`, norm `x ↦ N(x^*)`) in the L2944 reading, `α = 1 + e₂` and `β = 2` lie in
`𝒪^mon = 𝒪 ∩ cliffordMonoid` with `α^* β ∈ Vec(K)` (and `α β^* ∈ Vec(K)`), yet neither the left
ideal `𝒪α + 𝒪β` nor the right ideal `α𝒪 + β𝒪` is principal. -/
theorem cliffordEuclidean_stdO_ideal_not_principal :
    IsOrder stdO ∧ IsStarStable qf stdO ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf stdO N ∧
      IsLeftCliffordEuclideanWith qf stdO (fun x => N (T x)) ∧
      aEx ∈ stdO ∧ aEx ∈ cliffordMonoid qf ∧ bEx ∈ stdO ∧ bEx ∈ cliffordMonoid qf ∧
      T aEx * bEx ∈ Vec qf ∧ aEx * T bEx ∈ Vec qf ∧
      (¬ ∃ g : Clf qf, leftSpan stdO aEx bEx = leftPrincipal stdO g) ∧
      (¬ ∃ g : Clf qf, WeakEuclidean.rightSpan stdO aEx bEx = {z | ∃ u ∈ stdO, z = g * u}) :=
  ⟨isOrder_stdO, stdO_starStable, covering_stdO, leftEuclidean_stdO, aEx_mem,
    mem_cliffordMonoid _, bEx_mem, mem_cliffordMonoid _, T_aEx_mul_bEx_mem_Vec,
    aEx_mul_T_bEx_mem_Vec, not_leftPrincipal, not_rightPrincipal⟩

end StdO

/-! ### (2) The left cusp version of `cor:Euclidean-implies-unimodular` -/

section Cusp

open CliffAuto.Orders.CuspidalIndefiniteOrder CliffAuto.Orders.CuspidalConsistentReading

local notation "T" => transpose qf

/-- Left cuspidal principality (the left reading of `def:cpir`, not printed in the tex): every
`v ∈ Vec(K)` is `a c⁻¹ = g(∞)` for some `g = (a b; c d) ∈ SL_2(𝒪)` (`IsSL2OMon`, the L2944
monoid) with `c` a unit. This is the `*`-image of `def:cpir`'s `c⁻¹ d`, read on the first column. -/
def IsLeftCuspidallyPrincipalMon (O : Subring (Clf qf)) : Prop :=
  ∀ v ∈ Vec qf, ∃ g : Matrix (Fin 2) (Fin 2) (Clf qf),
    IsSL2OMon O g ∧ IsUnit (g 1 0) ∧ g 0 0 * Ring.inverse (g 1 0) = v

/-- **`v₁ = (1 + e₂)/2` (`= v₁^*`) is not `a c⁻¹` for any `(a b; c d) ∈ IsSL2OMon stdO`.**
With `a = v₁ c` and `c d^* = d c^*`, `Δ(g) = 1` reads `(v₁ d - b) c^* = 1`; both reduced norms
are integers, and `a = v₁ c ∈ stdO` forces `c₀ + c₂, c₁ - c₃ ∈ 2ℤ`, so `nrd(c^*) = nrd(c)` is
even. -/
theorem not_leftPrincipal_v₁ :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (Clf qf),
      IsSL2OMon stdO g ∧ IsUnit (g 1 0) ∧ g 0 0 * Ring.inverse (g 1 0) = v₁ := by
  rintro ⟨g, hg, hc, hac⟩
  have ha : g 0 0 = v₁ * g 1 0 := by
    rw [← hac, mul_assoc, Ring.inverse_mul_cancel _ hc, mul_one]
  rw [isSL2OMon_iff] at hg
  obtain ⟨g0, -, g2, gO⟩ := hg
  have g4 : (v₁ * g 1 1 - g 0 1) * T (g 1 0) = 1 := by
    rw [sub_mul, mul_assoc, ← g2, ← mul_assoc, ← ha]; exact g0
  have hn := congrArg (fun z => nq (eE z)) g4
  simp only [map_mul, map_sub, map_one, nq_mul, eE_transpose] at hn
  obtain ⟨p, q, r, s, hcq⟩ := gO 1 0
  obtain ⟨d0, d1, d2, d3, hd⟩ := gO 1 1
  obtain ⟨b0, b1, b2, b3, hb⟩ := gO 0 1
  obtain ⟨m0, m1, m2, m3, haq⟩ := gO 0 0
  have hv : eE v₁ = ⟨1 / 2, 0, 1 / 2, 0⟩ := eE.apply_symm_apply _
  rw [ha, map_mul, hcq, hv, mk_mul_mk] at haq
  have e0 := congrArg QuaternionAlgebra.re haq
  have e1 := congrArg QuaternionAlgebra.imI haq
  simp only at e0 e1
  have h0 : p + r = 2 * m0 := by
    have : (p : ℚ) + r = 2 * m0 := by linarith
    exact_mod_cast this
  have h1 : q - s = 2 * m1 := by
    have : (q : ℚ) - s = 2 * m1 := by linarith
    exact_mod_cast this
  rw [hcq, hv, hd, hb, mk_mul_mk] at hn
  have hn1 : nq 1 = 1 := by simp [nq]
  rw [hn1] at hn
  have hn' : ((((d0 + d2) * (b2 - b0) - (d1 - d3) * (b1 + b3) +
      (b0 * b0 + b1 * b1 - b2 * b2 - b3 * b3)) : ℤ) : ℚ) *
      ((p * p + q * q - r * r - s * s : ℤ) : ℚ) = 1 := by
    rw [← hn, mk_sub_mk]
    simp only [CasesSmall.rev_mk, nq]
    push_cast
    ring
  have hz : ((d0 + d2) * (b2 - b0) - (d1 - d3) * (b1 + b3) +
      (b0 * b0 + b1 * b1 - b2 * b2 - b3 * b3)) * (p * p + q * q - r * r - s * s) = 1 := by
    exact_mod_cast hn'
  have hev : p * p + q * q - r * r - s * s = 2 * (m0 * (p - r) + m1 * (q + s)) := by
    linear_combination (p - r) * h0 + (q + s) * h1
  rw [hev, mul_left_comm] at hz
  generalize ((d0 + d2) * (b2 - b0) - (d1 - d3) * (b1 + b3) +
      (b0 * b0 + b1 * b1 - b2 * b2 - b3 * b3)) * (m0 * (p - r) + m1 * (q + s)) = t at hz
  omega

theorem not_leftCuspidallyPrincipalMon_stdO : ¬ IsLeftCuspidallyPrincipalMon stdO :=
  fun h => not_leftPrincipal_v₁ (h v₁ v₁_mem_Vec)

/-- **Headline (2): the left sentence of `cor:Euclidean-implies-unimodular` (L3136) fails for
`stdO`** in the consistent L2944 reading: `stdO` is left Clifford-Euclidean (`x ↦ N(x^*)`) and
not left cuspidally principal (`v₁ = v₁^*` is not `g(∞)`). The right sentence fails too
(item 40, `CuspidalConsistentReading.not_cuspidallyPrincipalMon_stdO`). -/
theorem leftEuclidean_not_leftCuspidallyPrincipalMon_stdO :
    IsLeftCliffordEuclideanWith qf stdO (fun x => N (T x)) ∧
      ¬ IsLeftCuspidallyPrincipalMon stdO ∧ ¬ IsRightCuspidallyPrincipalMon stdO :=
  ⟨leftEuclidean_stdO, not_leftCuspidallyPrincipalMon_stdO, not_cuspidallyPrincipalMon_stdO⟩

end Cusp

/-! ### (3) Contrast: the maximal order `Λ ≅ M₂(ℤ)` (item 44) -/

section Lambda

open CliffAuto.Orders.CuspidalIndefiniteOrder CliffAuto.Orders.CuspidalConsistentReading
open CliffAuto.Orders.CuspidalMaximalOrder
open CliffAuto.Orders.QuasiEuclidean (aEx bEx)

local notation "T" => transpose qf

theorem aEx_eq : aEx = v₁ * bEx := by
  apply eE.injective
  rw [map_mul, QuasiEuclidean.aEx, QuasiEuclidean.bEx, v₁, eE.apply_symm_apply,
    eE.apply_symm_apply, eE.apply_symm_apply, mk_mul_mk]
  ext <;> norm_num

theorem bEx_comm (z : Clf qf) : z * bEx = bEx * z := by
  apply eE.injective
  rw [map_mul, map_mul, QuasiEuclidean.bEx, eE.apply_symm_apply, QuasiEuclidean.central]

/-- **For `Λ` the same left ideal is principal: `Λ (1 + e₂) + Λ 2 = Λ 2`** (`1 + e₂ = v₁ · 2`
with `v₁ ∈ Λ`). -/
theorem leftSpan_Λ : leftSpan Λ aEx bEx = leftPrincipal Λ bEx := by
  ext z
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨s * v₁ + t, add_mem (mul_mem hs v₁_mem_Λ) ht, by rw [aEx_eq, add_mul, mul_assoc]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨0, zero_mem _, u, hu, by simp⟩

/-- **For `Λ` the right ideal is principal too: `(1 + e₂) Λ + 2 Λ = 2 Λ`.** -/
theorem rightSpan_Λ :
    WeakEuclidean.rightSpan Λ aEx bEx = {z | ∃ u ∈ Λ, z = bEx * u} := by
  ext z
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨v₁ * s + t, add_mem (mul_mem v₁_mem_Λ hs) ht, ?_⟩
    rw [aEx_eq, mul_add, ← mul_assoc, bEx_comm v₁]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨0, zero_mem _, u, hu, by simp⟩

/-- **`Λ` is left cuspidally principal** (consistent L2944 reading), from item 44's
`principal_Λ` by inverting: if `c⁻¹ d = -v` then the Clifford adjugate
`(d^*, -b^*; -c^*, a^*) ∈ IsSL2OMon Λ` has `d^* (-c^*)⁻¹ = -(c⁻¹ d)^* = v`. -/
theorem leftPrincipal_Λ : IsLeftCuspidallyPrincipalMon Λ := by
  intro v hv
  obtain ⟨g, hg, hc, hcd⟩ := principal_Λ (-v) (neg_mem hv)
  obtain ⟨cu, hcu⟩ := hc
  have hl : Ring.inverse (g 1 0) * g 1 0 = 1 := by rw [← hcu]; simp
  have hr : g 1 0 * Ring.inverse (g 1 0) = 1 := by rw [← hcu]; simp
  let U : (Clf qf)ˣ :=
    { val := -T (g 1 0), inv := -T (Ring.inverse (g 1 0)),
      val_inv := by rw [neg_mul_neg, ← transpose_mul, hl, T_one]
      inv_val := by rw [neg_mul_neg, ← transpose_mul, hr, T_one] }
  refine ⟨cliffordAdj qf g, isSL2OMon_cliffordAdj (fun _ hx => T_mem_Λ hx) hg, ?_, ?_⟩
  · exact ⟨U, rfl⟩
  · have h10 : cliffordAdj qf g 1 0 = (U : Clf qf) := rfl
    have h00 : cliffordAdj qf g 0 0 = T (g 1 1) := rfl
    rw [h10, Ring.inverse_unit, h00]
    show T (g 1 1) * -T (Ring.inverse (g 1 0)) = v
    rw [mul_neg, ← transpose_mul, hcd, map_neg, neg_neg, (mem_Vec_iff_transpose v).1 hv]

/-- **Headline (3): for the maximal order `Λ ≅ M₂(ℤ)` both readings of the claims hold on these
examples**: `Λ` is right and left Clifford-Euclidean, `Λ(1 + e₂) + Λ 2` and `(1 + e₂)Λ + 2Λ`
are principal, and `Λ` is right and left cuspidally principal. -/
theorem maximal_Λ_left_contrast :
    IsMaximalOrder Λ ∧ CoveringRadius.IsRightCliffordEuclideanWith qf Λ N ∧
      IsLeftCliffordEuclideanWith qf Λ (fun x => N (T x)) ∧
      leftSpan Λ aEx bEx = leftPrincipal Λ bEx ∧
      WeakEuclidean.rightSpan Λ aEx bEx = {z | ∃ u ∈ Λ, z = bEx * u} ∧
      IsRightCuspidallyPrincipalMon Λ ∧ IsLeftCuspidallyPrincipalMon Λ :=
  ⟨isMaximalOrder_Λ, covering_Λ, left_of_right (fun _ _ _ => mem_cliffordMonoid _) covering_Λ,
    leftSpan_Λ, rightSpan_Λ, principal_Λ, leftPrincipal_Λ⟩

end Lambda

end CliffAuto.Orders.LeftIdealIndefinite
