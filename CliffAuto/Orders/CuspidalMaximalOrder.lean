import CliffAuto.Orders.CuspidalConsistentReading
import CliffAuto.Orders.EuclideanIndefiniteOrderThree

/-!
# `cor:Euclidean-implies-unimodular` for the maximal order `M₂(ℤ)` of `Clf(x² - y²)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`cor:Euclidean-implies-unimodular` (L3135-3137): "If `R` is a right Clifford-Euclidean order then
it is right cuspidally principal." `def:cpir` (L3125-3130): "`R` is right cuspidally principal
if for all `v ∈ Vec(K)` there exists some `(a b; c d) ∈ SL_2(R)` with `c⁻¹d = v`."
`def:clifford-euclidean` (L2947-2960) with `R^mon` the `defn:CliffordGroup` monoid (L2944).
Maximal order: manuscript L2368 (`IsMaximalOrder`, `Orders/Basic.lean`). NIGHT-QUEUE item 44,
following items 36 (`Orders/CuspidalIndefiniteOrder.lean`) and 40
(`Orders/CuspidalConsistentReading.lean`), which refuted the corollary on the non-maximal order
`stdO = ℤ⟨e₁, e₂⟩`.

## Setting

`qf = x² - y²` on `ℚ²` (`qH (-1) 1`), `Clf qf ≅ (-1, 1 / ℚ)` (`eE`), and
`ψ : (-1, 1 / ℚ) ≅ M₂(ℚ)`, `e₁ = i ↦ (0 -1; 1 0)`, `e₂ = j ↦ (1 0; 0 -1)`,
`e₁e₂ = k ↦ (0 1; 1 0)`, so `a + b e₁ + c e₂ + d e₁e₂ ↦ (a + c, d - b; b + d, a - c)` and
`nrd = det` (`nq_eq_det`). `Φ = ψ ∘ eE`.

## Results

* `Λ = Φ⁻¹(M₂(ℤ))`: `x ∈ Λ` iff `a + c, d - b, b + d, a - c ∈ ℤ` (`mem_Λ_iff`); so
  `Λ = stdO + ℤ (1 + e₂)/2 + ℤ (e₁ + e₁e₂)/2` (the preimages of the matrix units `E₀₀`,
  `E₁₀`), and `stdO < Λ` (`stdO_lt_Λ`; the index is `4`, not formalized).
* `isMaximalOrder_Λ`: **`Λ` is a maximal order** (`IsMaximalOrder`). Proof on the matrix side
  (`isMaximalOrder_intMat`): an order `O ⊇ M₂(ℤ)` contains `E₀ᵢ x Eⱼ₀ + E₁₁ = diag(xᵢⱼ, 1)`
  for each `x ∈ O`; it is integral over `ℤ` (finite generation), so `xᵢⱼ ∈ ℤ`.
* `Λ_starStable`: **`Λ` is `*`-stable.** Under `Φ`, `*` is `M ↦ D Mᵀ D` with
  `D = diag(1, -1)`, which preserves `M₂(ℤ)`.
* `covering_Λ`: **`Λ` is right Clifford-Euclidean** for `N = |nrd|` in the L2944 reading
  (`CoveringRadius` copy): round the three coordinates of `x⁻¹ y ∈ Vec` to integers;
  `|nrd(x⁻¹ y - t)| ≤ 1/2` (`Vec(stdO) ⊆ Vec(Λ)`).
* `principal_Λ`: **every rational cusp is principal for `Λ`** in the consistent L2944 reading
  (`IsRightCuspidallyPrincipalMon Λ`, `SL_2(Λ)` = `IsSL2OMon Λ`, entries in the
  `defn:CliffordGroup` monoid). Proof: the right `M₂(ℤ)`-module `M₂(ℤ) + V M₂(ℤ)` is
  `C⁻¹ M₂(ℤ)` for an integral `C` (`key`: a Hermite basis of the lattice `ℤ² + V ℤ²`, via
  principal ideals of `ℤ`), so `c v ∈ Λ` and `c x + c v y = 1` (`exists_row`); then
  `(a, b) = (y^*, -x^*)` and a correction `(a, b) ↦ (a + t c, b + t d)` with `t ∈ Λ`,
  `t - t^* = a b^* - b a^*`, makes `a b^*` a vector. In particular item 40's witness
  `(1 + e₂)/2` is now integral (`v₁_mem_Λ`) and principal via `(0 -1; 1 v₁)`.
* Mixed reading (`SL_2` entries in `C^× ∪ {0}`, `IsSL2O`): item 36's
  `CuspidalIndefiniteOrder.not_cuspidallyPrincipal` shows that **no** subring of `Clf qf`,
  `Λ` included, is right cuspidally principal; recorded here as `not_cuspidallyPrincipal_Λ`.
* Headline `maximal_euclidean_and_principal_Λ`: `Λ` is a maximal, `*`-stable order containing
  `stdO`, right Clifford-Euclidean (L2944 reading), and right cuspidally principal in the
  consistent L2944 reading. **So for this maximal order the corollary holds in the consistent
  reading** (and fails in the mixed reading, as for every subring).

## What this does and does not show

* It is one example. It shows that item 40's counterexample depends on the non-maximality of
  `stdO`, and that `Λ` satisfies the conclusion. It does not prove the corollary for maximal
  orders in general, and it does not repair the printed proof: the proof (L3141-3152) is not
  used. The conclusion is proved by a lattice argument special to `M₂(ℤ)`. The printed step
  "Because `v` has nonzero norm it is not a zero-divisor" (L3152) is still unjustified when a
  remainder is a nonzero zero-divisor.

## Divergences

* `def:cpir`'s `Vec(K)` is `Vec qf`; `c⁻¹` is `Ring.inverse c` with `c` a unit (as in
  `WeakEuclidean.IsRightCuspidallyPrincipal` and item 40).
* `SL_2(Λ)` is `IsSL2OMon Λ` (item 36's auxiliary reading with the `defn:CliffordGroup`
  monoid of L2944): `def:clifford-bianchi-groups` (L462-464) defines `SL_2(𝒪)` only for
  positive definite forms.
* The Euclidean property is `CoveringRadius.IsRightCliffordEuclideanWith`.
* Only the right version (first sentence) of the corollary is treated.
* The index `[Λ : stdO] = 4` is stated in prose only.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.CuspidalMaximalOrder
open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.SL2QuatBridge CliffAuto.Orders.EuclideanIndefiniteOrder
open CliffAuto.Orders.CuspidalIndefiniteOrder CliffAuto.Orders.CuspidalConsistentReading
open scoped Quaternion

local notation "T" => transpose qf
abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- `(-1, 1 / ℚ) ≅ M₂(ℚ)`: `i ↦ (0 -1; 1 0)`, `j ↦ (1 0; 0 -1)`, `k ↦ (0 1; 1 0)`. -/
noncomputable def ψ : H ≃ₐ[ℚ] M2 where
  toFun z := !![z.re + z.imJ, z.imK - z.imI; z.imI + z.imK, z.re - z.imJ]
  invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 1 0 - M 0 1) / 2, (M 0 0 - M 1 1) / 2,
    (M 0 1 + M 1 0) / 2⟩
  left_inv z := by ext <;> simp <;> ring
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' z w := by
    obtain ⟨a, b, c, d⟩ := z; obtain ⟨a', b', c', d'⟩ := w
    rw [mk_mul_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' z w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]

theorem ψ_apply (z : H) :
    ψ z = !![z.re + z.imJ, z.imK - z.imI; z.imI + z.imK, z.re - z.imJ] := rfl

/-- `Φ : Clf qf ≃ M₂(ℚ)`. -/
noncomputable def Φ : Clf qf ≃ₐ[ℚ] M2 := eE.trans ψ

/-- Integral matrices. -/
def IsIntM (M : M2) : Prop := ∀ i j, ∃ k : ℤ, M i j = k

/-- `M₂(ℤ) ⊆ M₂(ℚ)`. -/
def intMat : Subring M2 where
  carrier := {M | IsIntM M}
  mul_mem' := by
    intro M M' hM hM' i j
    obtain ⟨a, ha⟩ := hM i 0; obtain ⟨b, hb⟩ := hM i 1
    obtain ⟨c, hc⟩ := hM' 0 j; obtain ⟨d, hd⟩ := hM' 1 j
    exact ⟨a * c + b * d, by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]⟩
  one_mem' := by
    intro i j; by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  add_mem' := by
    intro M M' hM hM' i j
    obtain ⟨a, ha⟩ := hM i j; obtain ⟨b, hb⟩ := hM' i j
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := fun i j => ⟨0, by simp⟩
  neg_mem' := by
    intro M hM i j
    obtain ⟨a, ha⟩ := hM i j
    exact ⟨-a, by simp [ha]⟩

theorem mem_intMat {M : M2} : M ∈ intMat ↔ IsIntM M := Iff.rfl


/-- Matrix units. -/
def E (i j : Fin 2) : M2 := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem E_mem (i j : Fin 2) : E i j ∈ intMat := by
  intro a b
  by_cases h : a = i ∧ b = j
  · exact ⟨1, by simp [E, h]⟩
  · exact ⟨0, by simp [E, h]⟩

theorem eq_sum_E (M : M2) :
    M = M 0 0 • E 0 0 + M 0 1 • E 0 1 + M 1 0 • E 1 0 + M 1 1 • E 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E]

/-- `M₂(ℤ)` is an order of `M₂(ℚ)`. -/
theorem isOrder_intMat : IsOrder intMat := by
  refine ⟨?_, ?_⟩
  · have hfg : (Submodule.span ℤ {E 0 0, E 0 1, E 1 0, E 1 1}).FG :=
      Submodule.fg_span (Set.toFinite _)
    have h : (intMat.toAddSubgroup.toIntSubmodule).FG := by
      refine Submodule.FG.of_le hfg (fun M hM => ?_)
      obtain ⟨a, ha⟩ := hM 0 0; obtain ⟨b, hb⟩ := hM 0 1
      obtain ⟨c, hc⟩ := hM 1 0; obtain ⟨d, hd⟩ := hM 1 1
      have e : M = a • E 0 0 + b • E 0 1 + c • E 1 0 + d • E 1 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E, ha, hb, hc, hd]
      rw [e]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact (Submodule.fg_iff_addSubgroup_fg _).1 h
  · refine eq_top_iff.2 fun M _ => ?_
    rw [eq_sum_E M]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (E_mem _ _)) _

/-- A subring as a `ℤ`-subalgebra. -/
def toIntSub (O : Subring M2) : Subalgebra ℤ M2 :=
  { O with algebraMap_mem' := fun r => by simp }

theorem isIntegral_of_mem {O : Subring M2} (hO : O.toAddSubgroup.FG) {x : M2} (hx : x ∈ O) :
    IsIntegral ℤ x := by
  refine IsIntegral.of_mem_of_fg (toIntSub O) ?_ x hx
  exact (Submodule.fg_iff_addSubgroup_fg _).2 hO

theorem int_of_isIntegral {r : ℚ} (h : IsIntegral ℤ r) : ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨k, by rw [← hk]; simp⟩

theorem corner (x : M2) (i j : Fin 2) :
    E 0 i * x * E j 0 + E 1 1 = Matrix.diagonal ![x i j, 1] := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [E, Matrix.mul_apply]

/-- **`M₂(ℤ)` is a maximal order of `M₂(ℚ)`.** An order `O ⊇ M₂(ℤ)` contains
`E₀ᵢ x Eⱼ₀ + E₁₁ = diag(xᵢⱼ, 1)` for `x ∈ O`, which is integral over `ℤ`; so `xᵢⱼ ∈ ℤ`. -/
theorem isMaximalOrder_intMat : IsMaximalOrder intMat := by
  refine ⟨isOrder_intMat, fun O hO hle => le_antisymm (fun x hx i j => ?_) hle⟩
  have hmem : Matrix.diagonal ![x i j, 1] ∈ O := by
    rw [← corner]
    exact add_mem (mul_mem (mul_mem (hle (E_mem _ _)) hx) (hle (E_mem _ _))) (hle (E_mem _ _))
  have h1 := isIntegral_of_mem hO.1 hmem
  have h2 : IsIntegral ℤ (![x i j, 1] : Fin 2 → ℚ) :=
    (isIntegral_algHom_iff (Matrix.diagonalAlgHom ℤ) (fun a b h => Matrix.diagonal_injective h)).1
      h1
  have h3 := h2.map (Pi.evalAlgHom ℤ (fun _ : Fin 2 => ℚ) 0)
  exact int_of_isIntegral (by simpa using h3)


/-! ### The maximal order `Λ = Φ⁻¹(M₂(ℤ))` of `Clf qf` -/

/-- `Λ = Φ⁻¹(M₂(ℤ)) = stdO + ℤ (1 + e₂)/2 + ℤ (e₁ + e₁e₂)/2`. -/
noncomputable def Λ : Subring (Clf qf) := intMat.comap Φ.toRingEquiv.toRingHom

theorem mem_Λ {x : Clf qf} : x ∈ Λ ↔ IsIntM (Φ x) := Iff.rfl

theorem Φ_apply (x : Clf qf) : Φ x = ψ (eE x) := rfl

theorem isIntM_iff (M : M2) : IsIntM M ↔ (∃ k : ℤ, M 0 0 = k) ∧ (∃ k : ℤ, M 0 1 = k) ∧
    (∃ k : ℤ, M 1 0 = k) ∧ (∃ k : ℤ, M 1 1 = k) := by
  constructor
  · intro h; exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨h0, h1, h2, h3⟩ i j
    fin_cases i <;> fin_cases j
    exacts [h0, h1, h2, h3]

theorem mem_Λ_iff {x : Clf qf} : x ∈ Λ ↔
    (∃ k : ℤ, (eE x).re + (eE x).imJ = k) ∧ (∃ k : ℤ, (eE x).imK - (eE x).imI = k) ∧
    (∃ k : ℤ, (eE x).imI + (eE x).imK = k) ∧ (∃ k : ℤ, (eE x).re - (eE x).imJ = k) := by
  rw [mem_Λ, isIntM_iff, Φ_apply, ψ_apply]; simp

theorem isOrder_Λ : IsOrder Λ :=
  EuclideanIndefiniteOrderThree.isOrder_comap Φ isOrder_intMat

/-- **`Λ` is a maximal order** (`IsMaximalOrder`, manuscript L2368). -/
theorem isMaximalOrder_Λ : IsMaximalOrder Λ := by
  refine ⟨isOrder_Λ, fun O hO hle => le_antisymm (fun x hx => ?_) hle⟩
  have hP := EuclideanIndefiniteOrderThree.isOrder_comap Φ.symm hO
  have hle' : intMat ≤ O.comap Φ.symm.toRingEquiv.toRingHom := by
    intro M hM
    change Φ.symm M ∈ O
    exact hle (show IsIntM (Φ (Φ.symm M)) by rwa [Φ.apply_symm_apply])
  have heq := isMaximalOrder_intMat.2 _ hP hle'
  have : Φ x ∈ O.comap Φ.symm.toRingEquiv.toRingHom := by
    change Φ.symm (Φ x) ∈ O; rwa [Φ.symm_apply_apply]
  rw [heq] at this
  exact this

theorem stdO_le_Λ : stdO ≤ Λ := by
  rintro x ⟨a, b, c, d, h⟩
  rw [mem_Λ_iff, h]
  exact ⟨⟨a + c, by simp⟩, ⟨d - b, by simp⟩, ⟨b + d, by simp⟩, ⟨a - c, by simp⟩⟩

theorem T_mem_Λ {x : Clf qf} (hx : x ∈ Λ) : T x ∈ Λ := by
  rw [mem_Λ_iff] at hx ⊢
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ := hx
  rw [eE_transpose]
  refine ⟨⟨p, ?_⟩, ⟨-r, ?_⟩, ⟨-q, ?_⟩, ⟨s, ?_⟩⟩ <;>
    simp only [CasesSmall.rev, Int.cast_neg] <;> linarith

theorem Λ_starStable : IsStarStable qf Λ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact T_mem_Λ hy
  · intro hx; exact ⟨T x, T_mem_Λ hx, transpose_transpose qf x⟩

theorem cj_mem_Λ {x : Clf qf} (hx : x ∈ Λ) : eE.symm (cj (eE x)) ∈ Λ := by
  rw [mem_Λ_iff] at hx ⊢
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ := hx
  rw [eE.apply_symm_apply]
  refine ⟨⟨s, ?_⟩, ⟨-q, ?_⟩, ⟨-r, ?_⟩, ⟨p, ?_⟩⟩ <;>
    simp only [cj, Int.cast_neg] <;> linarith

theorem nq_eq_det (z : H) : nq z = (ψ z).det := by
  rw [ψ_apply, Matrix.det_fin_two_of]; simp only [nq]; ring

theorem nq_int_Λ {x : Clf qf} (hx : x ∈ Λ) : ∃ k : ℤ, nq (eE x) = k := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ := (isIntM_iff _).1 (mem_Λ.1 hx)
  refine ⟨p * s - q * r, ?_⟩
  rw [nq_eq_det, ← Φ_apply, Matrix.det_fin_two, hp, hq, hr, hs]; push_cast; ring

theorem N_eq {x : Clf qf} {k : ℤ} (h : nq (eE x) = k) : N x = k.natAbs := by
  rw [N, h, Rat.num_intCast]

theorem nq_cj (z : H) : nq (cj z) = nq z := by simp [nq, cj]

theorem zd_iff_Λ {x : Clf qf} (hx : x ∈ Λ) :
    CoveringRadius.IsZeroDivisorIn qf Λ x ↔ nq (eE x) = 0 := by
  constructor
  · rintro ⟨y, -, hy0, h⟩
    by_contra hn
    apply hy0
    have : eE y = 0 := by
      rcases h with h | h
      · exact eq_zero_of_mul_left hn (by rw [← map_mul, h, map_zero])
      · exact eq_zero_of_mul_right hn (by rw [← map_mul, h, map_zero])
    rw [← eE.symm_apply_apply y, this, map_zero]
  · intro hn
    by_cases hx0 : x = 0
    · exact ⟨1, one_mem _, one_ne_zero, Or.inl (by rw [hx0, zero_mul])⟩
    refine ⟨eE.symm (cj (eE x)), cj_mem_Λ hx, ?_, Or.inl ?_⟩
    · intro h0
      apply hx0
      have h1 : cj (eE x) = 0 := by rw [← eE.apply_symm_apply (cj (eE x)), h0, map_zero]
      have h2 : eE x = 0 := by
        have := congrArg cj h1
        rw [show cj (cj (eE x)) = eE x by simp [cj]] at this
        rw [this]; ext <;> simp [cj]
      rw [← eE.symm_apply_apply x, h2, map_zero]
    · apply eE.injective
      rw [map_mul, eE.apply_symm_apply, mul_cj_self, hn, map_zero]; rfl

/-! ### `Λ` is right Clifford-Euclidean (L2944 reading) -/

theorem nq_vec_bound {u0 u1 u2 : ℚ} (h0 : |u0| ≤ 1 / 2) (h1 : |u1| ≤ 1 / 2) (h2 : |u2| ≤ 1 / 2) :
    |u0 * u0 + u1 * u1 - u2 * u2| ≤ 1 / 2 := by
  have s0 : u0 * u0 ≤ 1 / 4 := by nlinarith [abs_mul_abs_self u0, abs_nonneg u0]
  have s1 : u1 * u1 ≤ 1 / 4 := by nlinarith [abs_mul_abs_self u1, abs_nonneg u1]
  have s2 : u2 * u2 ≤ 1 / 4 := by nlinarith [abs_mul_abs_self u2, abs_nonneg u2]
  rw [abs_le]; constructor <;> nlinarith [mul_self_nonneg u0, mul_self_nonneg u1,
    mul_self_nonneg u2]

/-- **`Λ` is right Clifford-Euclidean** for `N = |nrd|` in the L2944 reading
(`CoveringRadius` copy): round the coordinates of `x⁻¹ y ∈ Vec` to integers. -/
theorem covering_Λ : CoveringRadius.IsRightCliffordEuclideanWith qf Λ N := by
  refine ⟨fun x hx => T_mem_Λ hx, fun x hx _ => ?_, ?_⟩
  · rw [zd_iff_Λ hx]
    obtain ⟨k, hk⟩ := nq_int_Λ hx
    rw [N_eq hk, hk, Int.natAbs_eq_zero, Int.cast_eq_zero]
  rintro x hx - y hy - hNx ⟨-, hxyV⟩
  obtain ⟨kx, hkx⟩ := nq_int_Λ hx
  have hkx0 : kx ≠ 0 := by
    intro h; rw [N_eq hkx, h] at hNx; simp at hNx
  have hn : nq (eE x) ≠ 0 := by rw [hkx]; exact_mod_cast hkx0
  set X := eE x with hXdef
  set Y := eE y with hYdef
  set n := nq X with hndef
  set W := cj X * Y with hW
  have hWk : W.imK = 0 := by
    have h := (mem_Vec_iff_imK _).1 hxyV
    rw [map_mul, eE_transpose] at h
    rw [← hXdef, ← hYdef] at h
    have : W.imK = -(X * CasesSmall.rev Y).imK := by
      simp [hW, cj, CasesSmall.rev]; ring
    rw [this, h, neg_zero]
  set t0 := round (W.re / n)
  set t1 := round (W.imI / n)
  set t2 := round (W.imJ / n)
  set Tt : Clf qf := eE.symm ⟨t0, t1, t2, 0⟩ with hTt
  have hTO : Tt ∈ Λ := stdO_le_Λ (by simpa using symm_mem_stdO t0 t1 t2 0)
  have hTV : Tt ∈ Vec qf := by rw [mem_Vec_iff_imK, hTt, eE.apply_symm_apply]
  have hrΛ : y - x * Tt ∈ Λ := sub_mem hy (mul_mem hx hTO)
  refine ⟨Tt, ⟨hTO, hTV⟩, y - x * Tt, hrΛ, mem_cliffordMonoid _, (add_sub_cancel _ _).symm, ?_⟩
  obtain ⟨kr, hkr⟩ := nq_int_Λ hrΛ
  rw [N_eq hkr, N_eq hkx]
  -- the norm identity `nrd(y - x t) = nrd(x) · nrd(x⁻¹ y - t)`
  set u0 := W.re / n - t0
  set u1 := W.imI / n - t1
  set u2 := W.imJ / n - t2
  have hR : eE (y - x * Tt) = Y - X * ⟨t0, t1, t2, 0⟩ := by
    rw [map_sub, map_mul, hTt, eE.apply_symm_apply]
  have e1 : cj X * (Y - X * ⟨t0, t1, t2, 0⟩) = ⟨n, 0, 0, 0⟩ * ⟨u0, u1, u2, 0⟩ := by
    rw [mul_sub, ← mul_assoc, cj_mul_self, scal_mul, scal_mul]
    have hW' : W = ⟨W.re, W.imI, W.imJ, W.imK⟩ := rfl
    rw [← hW, hW', hWk]
    ext <;> simp [u0, u1, u2] <;> field_simp <;> (try rw [← hndef]) <;> ring
  have e2 := congrArg nq e1
  rw [nq_mul, nq_mul, nq_cj, ← hR] at e2
  have e3 : nq (eE (y - x * Tt)) = n * (u0 * u0 + u1 * u1 - u2 * u2) := by
    have : nq (⟨n, 0, 0, 0⟩ : H) = n * n := by simp [nq]
    rw [this] at e2
    have hu : nq (⟨u0, u1, u2, 0⟩ : H) = u0 * u0 + u1 * u1 - u2 * u2 := by simp [nq]
    rw [hu] at e2
    have := mul_left_cancel₀ hn (e2.trans (mul_assoc _ _ _))
    exact this
  have hb := nq_vec_bound (abs_sub_round (W.re / n)) (abs_sub_round (W.imI / n))
    (abs_sub_round (W.imJ / n))
  rw [hkr, hkx] at e3
  have hlt : |(kr : ℚ)| < |(kx : ℚ)| := by
    rw [e3, abs_mul]
    have hpos : 0 < |(kx : ℚ)| := abs_pos.2 (by exact_mod_cast hkx0)
    nlinarith
  have hlt' : |kr| < |kx| := by exact_mod_cast hlt
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact hlt'


/-! ### Every rational cusp is principal for `Λ` -/

section Lattice
variable (V : M2)

/-- The lattice `ℤ² + V ℤ² ⊂ ℚ²` spanned by the columns of `1` and `V`. -/
def L : AddSubgroup (ℚ × ℚ) where
  carrier := {w | ∃ u0 u1 z0 z1 : ℤ,
    w = ((u0 : ℚ) + V 0 0 * z0 + V 0 1 * z1, (u1 : ℚ) + V 1 0 * z0 + V 1 1 * z1)}
  add_mem' := by
    rintro _ _ ⟨u0, u1, z0, z1, rfl⟩ ⟨u0', u1', z0', z1', rfl⟩
    exact ⟨u0 + u0', u1 + u1', z0 + z0', z1 + z1', by ext <;> simp <;> ring⟩
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨u0, u1, z0, z1, rfl⟩
    exact ⟨-u0, -u1, -z0, -z1, by ext <;> simp <;> ring⟩

theorem e0_mem : ((1 : ℚ), (0 : ℚ)) ∈ L V := ⟨1, 0, 0, 0, by ext <;> simp⟩
theorem e1_mem : ((0 : ℚ), (1 : ℚ)) ∈ L V := ⟨0, 1, 0, 0, by ext <;> simp⟩

theorem col_mem (j : Fin 2) : (V 0 j, V 1 j) ∈ L V := by
  fin_cases j
  · exact ⟨0, 0, 1, 0, by ext <;> simp⟩
  · exact ⟨0, 0, 0, 1, by ext <;> simp⟩

theorem int_mul_of_den (q : ℚ) (m : ℤ) (hm : (q.den : ℤ) ∣ m) : ∃ k : ℤ, (m : ℚ) * q = k := by
  obtain ⟨l, rfl⟩ := hm
  refine ⟨l * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]; ring

/-- A common denominator for `L V`. -/
theorem exists_denom : ∃ n : ℤ, n ≠ 0 ∧ ∀ w ∈ L V, (∃ k : ℤ, (n : ℚ) * w.1 = k) ∧
    (∃ k : ℤ, (n : ℚ) * w.2 = k) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      n = (V 0 0).den * (V 0 1).den * (V 1 0).den * (V 1 1).den := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (by simp)) (by simp)) (by simp)
  obtain ⟨k00, h00⟩ := int_mul_of_den (V 0 0) n
    ⟨(V 0 1).den * (V 1 0).den * (V 1 1).den, by rw [hn]; ring⟩
  obtain ⟨k01, h01⟩ := int_mul_of_den (V 0 1) n
    ⟨(V 0 0).den * (V 1 0).den * (V 1 1).den, by rw [hn]; ring⟩
  obtain ⟨k10, h10⟩ := int_mul_of_den (V 1 0) n
    ⟨(V 0 0).den * (V 0 1).den * (V 1 1).den, by rw [hn]; ring⟩
  obtain ⟨k11, h11⟩ := int_mul_of_den (V 1 1) n
    ⟨(V 0 0).den * (V 0 1).den * (V 1 0).den, by rw [hn]; ring⟩
  refine ⟨n, hn0, ?_⟩
  rintro _ ⟨u0, u1, z0, z1, rfl⟩
  refine ⟨⟨n * u0 + k00 * z0 + k01 * z1, ?_⟩, ⟨n * u1 + k10 * z0 + k11 * z1, ?_⟩⟩
  · push_cast; linear_combination (z0 : ℚ) * h00 + (z1 : ℚ) * h01
  · push_cast; linear_combination (z0 : ℚ) * h10 + (z1 : ℚ) * h11

/-- First coordinates of `L V`, scaled by `n`. -/
def I1 (n : ℤ) : Ideal ℤ where
  carrier := {k | ∃ w ∈ L V, (n : ℚ) * w.1 = k}
  add_mem' := by
    rintro _ _ ⟨w, hw, h⟩ ⟨w', hw', h'⟩
    exact ⟨w + w', add_mem hw hw', by rw [Prod.fst_add, mul_add, h, h']; push_cast; ring⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, h⟩
    refine ⟨c • w, zsmul_mem hw c, ?_⟩
    rw [Prod.smul_fst, zsmul_eq_mul, smul_eq_mul, Int.cast_mul, ← h]; ring

/-- Second coordinates of `L V ∩ (0 × ℚ)`, scaled by `n`. -/
def I2 (n : ℤ) : Ideal ℤ where
  carrier := {k | ∃ w ∈ L V, w.1 = 0 ∧ (n : ℚ) * w.2 = k}
  add_mem' := by
    rintro _ _ ⟨w, hw, h0, h⟩ ⟨w', hw', h0', h'⟩
    exact ⟨w + w', add_mem hw hw', by rw [Prod.fst_add, h0, h0', add_zero],
      by rw [Prod.snd_add, mul_add, h, h']; push_cast; ring⟩
  zero_mem' := ⟨0, zero_mem _, rfl, by simp⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, h0, h⟩
    refine ⟨c • w, zsmul_mem hw c, by rw [Prod.smul_fst, h0, smul_zero], ?_⟩
    rw [Prod.smul_snd, zsmul_eq_mul, smul_eq_mul, Int.cast_mul, ← h]; ring

/-- **The right module `M₂(ℤ) + V M₂(ℤ)` is principal, generated by `C⁻¹`** (Hermite basis of
the lattice `ℤ² + V ℤ²`): there are integral `C, X, Y` with `C V` integral and
`C X + C V Y = 1`. -/
theorem key : ∃ C X Y : M2, IsIntM C ∧ IsIntM X ∧ IsIntM Y ∧ IsIntM (C * V) ∧
    C * X + C * V * Y = 1 := by
  obtain ⟨n, hn0, hn⟩ := exists_denom V
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  obtain ⟨m1, hm1L, hm1⟩ := Submodule.IsPrincipal.generator_mem (I1 V n)
  obtain ⟨m2, hm2L, hm20, hm2⟩ := Submodule.IsPrincipal.generator_mem (I2 V n)
  have hbasis : ∀ w ∈ L V, ∃ k1 k2 : ℤ, w.1 = k1 * m1.1 ∧ w.2 = k1 * m1.2 + k2 * m2.2 := by
    intro w hw
    obtain ⟨⟨a, ha⟩, -⟩ := hn w hw
    have haI : a ∈ I1 V n := ⟨w, hw, ha⟩
    obtain ⟨k1, hk1⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator (I1 V n)).1 haI
    have h1 : w.1 = k1 * m1.1 := by
      apply mul_left_cancel₀ hnq
      rw [ha, hk1, smul_eq_mul, Int.cast_mul, ← hm1]; ring
    have hw' : w - k1 • m1 ∈ L V := sub_mem hw (zsmul_mem hm1L k1)
    have hw'1 : (w - k1 • m1).1 = 0 := by
      rw [Prod.fst_sub, Prod.smul_fst, zsmul_eq_mul, h1, sub_self]
    obtain ⟨-, ⟨b, hb⟩⟩ := hn _ hw'
    have hbI : b ∈ I2 V n := ⟨_, hw', hw'1, hb⟩
    obtain ⟨k2, hk2⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator (I2 V n)).1 hbI
    have h2 : (w - k1 • m1).2 = k2 * m2.2 := by
      apply mul_left_cancel₀ hnq
      rw [hb, hk2, smul_eq_mul, Int.cast_mul, ← hm2]; ring
    refine ⟨k1, k2, h1, ?_⟩
    rw [Prod.snd_sub, Prod.smul_snd, zsmul_eq_mul] at h2
    linarith
  obtain ⟨k1, k2, e01, e02⟩ := hbasis _ (e0_mem V)
  obtain ⟨l1, l2, e11, e12⟩ := hbasis _ (e1_mem V)
  simp only at e01 e02 e11 e12
  have hα : m1.1 ≠ 0 := by
    intro h; rw [h, mul_zero] at e01; exact one_ne_zero e01
  have hl1 : (l1 : ℚ) = 0 := by
    rcases mul_eq_zero.1 e11.symm with h | h
    · exact h
    · exact absurd h hα
  have hγ : m2.2 ≠ 0 := by
    intro h; rw [hl1, h] at e12; simp at e12
  have hcoord : ∀ w ∈ L V, (∃ k : ℤ, w.1 / m1.1 = k) ∧
      (∃ k : ℤ, -m1.2 / (m1.1 * m2.2) * w.1 + w.2 / m2.2 = k) := by
    intro w hw
    obtain ⟨k1, k2, h1, h2⟩ := hbasis w hw
    refine ⟨⟨k1, by rw [h1]; field_simp⟩, ⟨k2, by rw [h1, h2]; field_simp; ring⟩⟩
  obtain ⟨u0, u1, z0, z1, hm1eq⟩ := hm1L
  obtain ⟨u0', u1', z0', z1', hm2eq⟩ := hm2L
  have a1 := congrArg Prod.fst hm1eq
  have a2 := congrArg Prod.snd hm1eq
  have b1 := congrArg Prod.fst hm2eq
  have b2 := congrArg Prod.snd hm2eq
  simp only at a1 a2 b1 b2
  refine ⟨!![1 / m1.1, 0; -m1.2 / (m1.1 * m2.2), 1 / m2.2], !![(u0 : ℚ), u0'; u1, u1'],
    !![(z0 : ℚ), z0'; z1, z1'], ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcoord _ (e0_mem V)
    obtain ⟨-, ⟨d, hd⟩⟩ := hcoord _ (e1_mem V)
    simp only at ha hb hd
    rw [isIntM_iff]
    refine ⟨⟨a, by simpa using ha⟩, ⟨0, by simp⟩, ⟨b, by simpa using hb⟩, ⟨d, by simpa using hd⟩⟩
  · rw [isIntM_iff]; exact ⟨⟨u0, by simp⟩, ⟨u0', by simp⟩, ⟨u1, by simp⟩, ⟨u1', by simp⟩⟩
  · rw [isIntM_iff]; exact ⟨⟨z0, by simp⟩, ⟨z0', by simp⟩, ⟨z1, by simp⟩, ⟨z1', by simp⟩⟩
  · intro i j
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcoord _ (col_mem V j)
    simp only at ha hb
    fin_cases i
    · refine ⟨a, ?_⟩
      rw [← ha]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · refine ⟨b, ?_⟩
      rw [← hb]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · rw [Matrix.mul_assoc, ← Matrix.mul_add]
    have hm : !![(u0 : ℚ), u0'; u1, u1'] + V * !![(z0 : ℚ), z0'; z1, z1'] =
        !![m1.1, 0; m1.2, m2.2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    rw [hm]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

end Lattice

/-- Transfer of `key` to `Clf qf`: for every `v` there are `c, x, y ∈ Λ` with `c v ∈ Λ` and
`c x + c v y = 1`. -/
theorem exists_row (v : Clf qf) : ∃ c x y : Clf qf, c ∈ Λ ∧ x ∈ Λ ∧ y ∈ Λ ∧ c * v ∈ Λ ∧
    c * x + c * v * y = 1 := by
  obtain ⟨C, X, Y, hC, hX, hY, hCV, he⟩ := key (Φ v)
  refine ⟨Φ.symm C, Φ.symm X, Φ.symm Y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_Λ, Φ.apply_symm_apply]; exact hC
  · rw [mem_Λ, Φ.apply_symm_apply]; exact hX
  · rw [mem_Λ, Φ.apply_symm_apply]; exact hY
  · rw [mem_Λ, map_mul, Φ.apply_symm_apply]; exact hCV
  · apply Φ.injective
    rw [map_add, map_mul, map_mul, map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply,
      Φ.apply_symm_apply, he, map_one]

/-- **Every rational cusp is principal for `Λ`** in the consistent L2944 reading: for every
`v ∈ Vec(K)` there is `(a b; c d) ∈ IsSL2OMon Λ` with `c⁻¹ d = v`. From `exists_row`,
`(c, d) = (c, c v)` with `c x + d y = 1`; take `a = y^*`, `b = -x^*`, and correct
`(a, b) ↦ (a + t c, b + t d)` with `t ∈ Λ`, `t - t^* = a b^* - b a^*` to make `a b^*` a
vector. -/
theorem principal_Λ : IsRightCuspidallyPrincipalMon Λ := by
  intro v hv
  obtain ⟨c, x, y, hc, hx, hy, hd, h1⟩ := exists_row v
  have hTv : T v = v := (mem_Vec_iff_transpose v).1 hv
  have hU : IsUnit c := by
    have hm : c * (x + v * y) = 1 := by rw [mul_add, ← mul_assoc]; exact h1
    refine isUnit_of_nq ?_
    intro h0
    have := congrArg (fun z => nq (eE z)) hm
    simp only [map_mul, nq_mul, h0, zero_mul, map_one] at this
    have h1' : nq (1 : H) = 1 := by simp [nq]
    rw [h1'] at this
    exact zero_ne_one this
  set d := c * v with hddef
  set a := T y with hadef
  set b := -T x with hbdef
  have ha : a ∈ Λ := T_mem_Λ hy
  have hb : b ∈ Λ := neg_mem (T_mem_Λ hx)
  have hdet : d * T a - c * T b = 1 := by
    rw [hadef, hbdef, map_neg, transpose_transpose, transpose_transpose, mul_neg,
      sub_neg_eq_add, add_comm]
    exact h1
  have hdet' : a * T d - b * T c = 1 := det_rev hdet
  have hcd : c * T d = d * T c := by
    rw [hddef, transpose_mul, hTv, mul_assoc]
  have hu : a * T b ∈ Λ := mul_mem ha (T_mem_Λ hb)
  obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩, -⟩ := mem_Λ_iff.1 hu
  obtain ⟨z, hz⟩ : ∃ z, eE (a * T b) = z := ⟨_, rfl⟩
  rw [hz] at hp hq
  set t : Clf qf := eE.symm ⟨0, z.imK, 0, z.imK⟩ with htdef
  have ht : t ∈ Λ := by
    rw [mem_Λ_iff, htdef, eE.apply_symm_apply]
    refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨p + q, ?_⟩, ⟨0, by simp⟩⟩
    push_cast; linarith
  have htt : t - T t = a * T b - b * T a := by
    have hTu : T (a * T b) = b * T a := by rw [transpose_mul, transpose_transpose]
    rw [← hTu]
    apply eE.injective
    rw [map_sub, map_sub, eE_transpose, eE_transpose, htdef, eE.apply_symm_apply, hz]
    ext <;> simp [CasesSmall.rev]
  refine ⟨!![a + t * c, b + t * d; c, d], ?_, by simpa using hU, ?_⟩
  · rw [isSL2OMon_iff]
    refine ⟨?_, ?_, hcd, ?_⟩
    · change (a + t * c) * T d - (b + t * d) * T c = 1
      calc (a + t * c) * T d - (b + t * d) * T c =
            (a * T d - b * T c) + t * (c * T d - d * T c) := by noncomm_ring
        _ = 1 := by rw [hdet', hcd, sub_self, mul_zero, add_zero]
    · change (a + t * c) * T (b + t * d) = (b + t * d) * T (a + t * c)
      rw [← sub_eq_zero]
      have key : (a + t * c) * T (b + t * d) - (b + t * d) * T (a + t * c) =
          (a * T b - b * T a) + (a * T d - b * T c) * T t - t * (d * T a - c * T b) +
            t * (c * T d - d * T c) * T t := by
        simp only [map_add, transpose_mul]; noncomm_ring
      rw [key, hdet', hdet, hcd, sub_self, ← htt]; noncomm_ring
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [add_mem ha (mul_mem ht hc), add_mem hb (mul_mem ht hd), hc, hd]
  · change Ring.inverse c * d = v
    rw [hddef, ← mul_assoc, Ring.inverse_mul_cancel c hU, one_mul]

/-! ### The cusp `(1 + e₂)/2` of item 40 is integral for `Λ` -/

theorem v₁_mem_Λ : v₁ ∈ Λ := by
  rw [mem_Λ_iff, v₁, eE.apply_symm_apply]
  exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩

theorem v₁_not_mem_stdO : v₁ ∉ stdO := by
  rintro ⟨a, b, c, d, h⟩
  rw [v₁, eE.apply_symm_apply] at h
  have h' := congrArg QuaternionAlgebra.re h
  simp only at h'
  have : (2 * a : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * a = 1)
  omega

theorem stdO_lt_Λ : stdO < Λ := lt_of_le_of_ne stdO_le_Λ fun h => v₁_not_mem_stdO (h ▸ v₁_mem_Λ)

/-! ### Headline -/

/-- The mixed reading (`SL_2` entries in `C^× ∪ {0}`): item 36's
`CuspidalIndefiniteOrder.not_cuspidallyPrincipal`, which holds for every subring. -/
theorem not_cuspidallyPrincipal_Λ : ¬ WeakEuclidean.IsRightCuspidallyPrincipal Λ :=
  not_cuspidallyPrincipal Λ

/-- **Headline: `cor:Euclidean-implies-unimodular` (L3135-3137) holds for the maximal order
`Λ ≅ M₂(ℤ)` of `Clf(ℚ², x² - y²)` in the consistent L2944 reading.** `Λ` is a maximal order
(`IsMaximalOrder`, L2368) properly containing `stdO = ℤ⟨e₁, e₂⟩`, it is `*`-stable, right
Clifford-Euclidean for `N = |nrd|` with `R^mon = 𝒪 ∩` the `defn:CliffordGroup` monoid
(`def:clifford-euclidean`, L2947-2960, as L2944 says), and right cuspidally principal
(`def:cpir`, L3125-3130) with `SL_2(Λ)` read with the same monoid (`IsSL2OMon`). In the mixed
reading (`SL_2` entries in `C^× ∪ {0}`) it is not right cuspidally principal (item 36). -/
theorem maximal_euclidean_and_principal_Λ :
    qf.Nondegenerate ∧ IsMaximalOrder Λ ∧ stdO < Λ ∧ IsStarStable qf Λ ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf Λ N ∧ IsRightCuspidallyPrincipalMon Λ ∧
      ¬ WeakEuclidean.IsRightCuspidallyPrincipal Λ :=
  ⟨qH_nondegenerate two_ne_zero (by norm_num) (by norm_num), isMaximalOrder_Λ, stdO_lt_Λ,
    Λ_starStable, covering_Λ, principal_Λ, not_cuspidallyPrincipal_Λ⟩

end CliffAuto.Orders.CuspidalMaximalOrder

