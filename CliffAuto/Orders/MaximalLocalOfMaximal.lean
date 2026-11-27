import Mathlib
import CliffAuto.BlackBox.ReinerLocalGlobal
import CliffAuto.Clifford.RealCliffordTable

/-!
# Completions of maximal orders are maximal (elimination of `MaximalLocalOfMaximal`)

NIGHT-QUEUE item 95. Proves the black box
`CliffAuto.BlackBox.ReinerLocalGlobal.MaximalLocalOfMaximal` (Reiner, *Maximal Orders*,
Corollary 11.6, direction "⇒", cited in the auto tex at L2667 and L2702, proof of
`prop:maximal-orders-unique`): for a finite-dimensional `ℚ`-algebra `A`, a maximal order `Λ`
and a prime `p`, the completion `Λ_p = compRing p Λ` is a maximal `ℤ_p`-order of `A_p`.

## Proof (the argument of Reiner Thm 5.3 / Cor 11.6, specialised to one prime)

* A `ℤ`-basis `e` of `Λ` is a `ℚ`-basis of `A` (`Orders.basisQ`), so `bE = 1 ⊗ e` is a
  `ℚ_p`-basis of `A_p`, and `compRing p Λ` is exactly the set `latt` of elements with
  coordinates in `ℤ_p` (`compRing_eq_latt`); this is a `ℤ_p`-order (`isLocalOrder_latt`).
* (`le_latt`) Let `Γ ⊇ Λ_p` be a `ℤ_p`-order. Its coordinates have bounded denominators
  `ℓ^N` (`Γ` lies in the `ℤ_p`-span of a finite set). Put
  `Λ' = {x ∈ A | 1 ⊗ x ∈ Γ, ℓ^k x ∈ Λ for some k}` (`= A ∩ Γ ∩ Λ[1/ℓ]`). It is a subring
  containing `Λ`, and `ℓ^N Λ' ⊆ Λ` (a rational number in `ℤ_p ∩ ℤ[1/ℓ]` is an integer,
  `int_of_mem`), so `Λ'` is an order and `Λ' = Λ` by maximality. Every `γ ∈ Γ` is
  `1 ⊗ x + y` with `x ∈ Λ'` and `y ∈ Λ_p` (density of `ℤ` in `ℤ_p`, `exists_int_approx`,
  via Mathlib's `PadicInt.appr`), hence `γ ∈ Λ_p`.
* The `p`-adic facts are transported from `ℚ_[ℓ]` along Mathlib's
  `Rat.HeightOneSpectrum.adicCompletion.padicEquiv`.

No new black box is introduced. `FiniteDimensional ℚ A` is not used (an order already gives a
finite basis).

## Consumers

`maximal_orders_unique_part3`, `iso_implies_conj_iff`: the theorems of
`CliffAuto.Clifford.RealCliffordTable` of the same names, without the hypothesis
`MaximalLocalOfMaximal` (all other black-box hypotheses unchanged).

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human. The proof follows the argument of Reiner Thm 5.3 / Cor 11.6 only in
outline (paraphrased, not checked line by line against the book).
-/

namespace CliffAuto.Orders.MaximalLocalOfMaximal

open NumberField Module IsDedekindDomain TensorProduct CliffAuto.Orders
open CliffAuto.BlackBox.ReinerLocalGlobal Rat.HeightOneSpectrum

/-! ### `p`-adic facts, transported from `ℚ_[ℓ]` -/

section Padic

variable (p : HeightOneSpectrum (𝓞 ℚ))

/-- The rational prime `ℓ` with `p = (ℓ)`. -/
noncomputable abbrev ell : ℕ := ((primesEquiv p : Nat.Primes) : ℕ)

instance fact_ell : Fact (ell p).Prime := ⟨(primesEquiv p).2⟩

theorem memZp_iff (x : p.adicCompletion ℚ) :
    x ∈ p.adicCompletionIntegers ℚ ↔ ‖adicCompletion.padicEquiv p x‖ ≤ 1 := by
  constructor
  · intro hx
    exact (adicCompletion.padicEquiv_bijOn p).mapsTo hx
  · intro h
    obtain ⟨y, hy, hxy⟩ := (adicCompletion.padicEquiv_bijOn p).surjOn
      (show adicCompletion.padicEquiv p x ∈ PadicInt.subring (ell p) from h)
    rwa [← (adicCompletion.padicEquiv p).injective hxy]

theorem padicEquiv_rat (r : ℚ) :
    adicCompletion.padicEquiv p (algebraMap ℚ (p.adicCompletion ℚ) r) = (r : ℚ_[ell p]) := by
  rw [eq_ratCast (algebraMap ℚ (p.adicCompletion ℚ)) r, map_ratCast]

theorem exists_pow_mul_mem (a : p.adicCompletion ℚ) :
    ∃ N : ℕ, (ell p : p.adicCompletion ℚ) ^ N * a ∈ p.adicCompletionIntegers ℚ := by
  have h1 : (1 : ℝ) < ell p := by exact_mod_cast (fact_ell p).out.one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖adicCompletion.padicEquiv p a‖ h1
  refine ⟨N, ?_⟩
  rw [memZp_iff, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact hN.le

theorem pow_mul_mem_mono {a : p.adicCompletion ℚ} {N M : ℕ}
    (h : (ell p : p.adicCompletion ℚ) ^ N * a ∈ p.adicCompletionIntegers ℚ) (hNM : N ≤ M) :
    (ell p : p.adicCompletion ℚ) ^ M * a ∈ p.adicCompletionIntegers ℚ := by
  have : (ell p : p.adicCompletion ℚ) ^ M * a =
      (ell p : p.adicCompletion ℚ) ^ (M - N) * ((ell p : p.adicCompletion ℚ) ^ N * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNM]
  rw [this]
  exact mul_mem (pow_mem (natCast_mem _ _) _) h

theorem exists_pow_mul_mem_fin {X : Type*} (t : Finset X) (f : X → p.adicCompletion ℚ) :
    ∃ N : ℕ, ∀ x ∈ t, (ell p : p.adicCompletion ℚ) ^ N * f x ∈ p.adicCompletionIntegers ℚ := by
  choose g hg using fun x => exists_pow_mul_mem p (f x)
  exact ⟨t.sup g, fun x hx => pow_mul_mem_mono p (hg x) (Finset.le_sup hx)⟩

/-- Density of `ℤ` in `ℤ_p`, in the form used: `ℓ^N a = m + ℓ^N y` with `m ∈ ℤ`, `y ∈ ℤ_p`. -/
theorem exists_int_approx (a : p.adicCompletion ℚ) (N : ℕ)
    (h : (ell p : p.adicCompletion ℚ) ^ N * a ∈ p.adicCompletionIntegers ℚ) :
    ∃ (m : ℤ) (y : p.adicCompletion ℚ), y ∈ p.adicCompletionIntegers ℚ ∧
      (ell p : p.adicCompletion ℚ) ^ N * a = m + (ell p : p.adicCompletion ℚ) ^ N * y := by
  rw [memZp_iff] at h
  let x : ℤ_[ell p] := ⟨_, h⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec N x)
  refine ⟨(PadicInt.appr x N : ℤ), (adicCompletion.padicEquiv p).symm (z : ℚ_[ell p]), ?_, ?_⟩
  · rw [memZp_iff, ContinuousAlgEquiv.apply_symm_apply]
    exact z.norm_le_one
  · have hzφ : adicCompletion.padicEquiv p ((adicCompletion.padicEquiv p).symm (z : ℚ_[ell p]))
        = z := (adicCompletion.padicEquiv p).apply_symm_apply _
    have hz' := congrArg (fun w : ℤ_[ell p] => (w : ℚ_[ell p])) hz
    rw [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_natCast] at hz'
    let ψ : p.adicCompletion ℚ →+* ℚ_[ell p] :=
      (adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv.toRingHom
    have hψ : ∀ w, ψ w = adicCompletion.padicEquiv p w := fun _ => rfl
    have hinj : Function.Injective ψ := (adicCompletion.padicEquiv p).injective
    apply hinj
    rw [show ψ ((ell p : p.adicCompletion ℚ) ^ N * a) = (x : ℚ_[ell p]) from rfl, map_add,
      map_intCast, map_mul, map_pow, map_natCast, hψ, hzφ, Int.cast_natCast]
    linear_combination -hz'

/-- A rational number which is `p`-integral and becomes an integer after multiplying by a
power of `ℓ` is an integer. -/
theorem int_of_mem (r : ℚ) (k : ℕ)
    (hr : algebraMap ℚ (p.adicCompletion ℚ) r ∈ p.adicCompletionIntegers ℚ) (t : ℤ)
    (ht : (ell p : ℚ) ^ k * r = t) : ∃ s : ℤ, r = s := by
  rw [memZp_iff, padicEquiv_rat] at hr
  have hle : ‖(t : ℚ_[ell p])‖ ≤ (ell p : ℝ) ^ (-k : ℤ) := by
    have : (t : ℚ_[ell p]) = ((ell p : ℚ_[ell p])) ^ k * (r : ℚ_[ell p]) := by
      rw [show (t : ℚ_[ell p]) = ((t : ℚ) : ℚ_[ell p]) by norm_cast, ← ht]; push_cast; ring
    rw [this, norm_mul, norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
    have : (0 : ℝ) ≤ ((ell p : ℝ) ^ k)⁻¹ := by positivity
    calc ((ell p : ℝ) ^ k)⁻¹ * ‖(r : ℚ_[ell p])‖ ≤ ((ell p : ℝ) ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hr this
      _ = _ := mul_one _
  obtain ⟨s, hs⟩ := (Padic.norm_int_le_pow_iff_dvd t k).1 hle
  refine ⟨s, ?_⟩
  have hne : ((ell p : ℚ)) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (fact_ell p).out.ne_zero)
  apply mul_left_cancel₀ hne
  rw [ht, hs]; push_cast; ring

end Padic

/-! ### The lattice `Λ_p` in coordinates -/

section Lattice

variable (p : HeightOneSpectrum (𝓞 ℚ)) {A : Type} [Ring A] [Algebra ℚ A]
  {ι : Type} [Fintype ι] [DecidableEq ι] (e : Basis ι ℚ A)

/-- The `ℚ_p`-basis `1 ⊗ e i` of `A_p`. -/
noncomputable abbrev bE : Basis ι (p.adicCompletion ℚ) (Loc A p) :=
  Algebra.TensorProduct.basis (p.adicCompletion ℚ) e

theorem bE_apply (i : ι) : bE p e i = 1 ⊗ₜ e i := Algebra.TensorProduct.basis_apply _ _

theorem bE_repr_tmul (x : A) (i : ι) :
    (bE p e).repr (1 ⊗ₜ x) i = algebraMap ℚ (p.adicCompletion ℚ) (e.repr x i) := by
  simp [bE]

theorem bE_repr_smul_tmul (c : p.adicCompletion ℚ) (x : A) (i : ι) :
    (bE p e).repr (c • (1 ⊗ₜ x)) i = c * algebraMap ℚ (p.adicCompletion ℚ) (e.repr x i) := by
  rw [map_smul, Finsupp.smul_apply, bE_repr_tmul, smul_eq_mul]

theorem bE_repr_sum (y : ι → p.adicCompletion ℚ) (i : ι) :
    (bE p e).repr (∑ j, y j • bE p e j) i = y i := by
  rw [Basis.repr_sum_self]

theorem bE_repr_mul (y z : Loc A p) (k : ι) :
    (bE p e).repr (y * z) k = ∑ i, ∑ j, (bE p e).repr y i * (bE p e).repr z j *
      algebraMap ℚ (p.adicCompletion ℚ) (e.repr (e i * e j) k) := by
  conv_lhs => rw [← (bE p e).sum_repr y, ← (bE p e).sum_repr z]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, bE_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    bE_repr_tmul, smul_eq_mul]

variable (Λ : Subring A) (he : ∀ i, e i ∈ Λ) (hint : ∀ x ∈ Λ, ∀ k, ∃ t : ℤ, e.repr x k = t)

include hint in
theorem alg_mem (x : A) (hx : x ∈ Λ) (k : ι) :
    algebraMap ℚ (p.adicCompletion ℚ) (e.repr x k) ∈ p.adicCompletionIntegers ℚ := by
  obtain ⟨t, ht⟩ := hint x hx k
  rw [ht, map_intCast]; exact intCast_mem _ _

/-- `Λ_p = ⊕ ℤ_p (1 ⊗ e i)`, as a subring of `A_p`. -/
def latt : Subring (Loc A p) where
  carrier := {y | ∀ k, (bE p e).repr y k ∈ p.adicCompletionIntegers ℚ}
  mul_mem' := fun {y z} hy hz k => by
    rw [bE_repr_mul]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (hy i) (hz j))
      (alg_mem p e Λ hint _ (Λ.mul_mem (he i) (he j)) k)
  one_mem' := fun k => by
    rw [Algebra.TensorProduct.one_def, bE_repr_tmul]; exact alg_mem p e Λ hint _ Λ.one_mem k
  add_mem' := fun {y z} hy hz k => by
    rw [map_add, Finsupp.add_apply]; exact add_mem (hy k) (hz k)
  zero_mem' := fun k => by rw [map_zero, Finsupp.zero_apply]; exact zero_mem _
  neg_mem' := fun {y} hy k => by rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hy k)

theorem mem_latt {y : Loc A p} :
    y ∈ latt p e Λ he hint ↔ ∀ k, (bE p e).repr y k ∈ p.adicCompletionIntegers ℚ := Iff.rfl

theorem tmul_mem_latt {x : A} (hx : x ∈ Λ) : (1 ⊗ₜ x : Loc A p) ∈ latt p e Λ he hint :=
  fun k => by rw [bE_repr_tmul]; exact alg_mem p e Λ hint x hx k

theorem sum_mem_latt {y : ι → p.adicCompletion ℚ} (hy : ∀ i, y i ∈ p.adicCompletionIntegers ℚ) :
    ∑ i, y i • bE p e i ∈ latt p e Λ he hint :=
  fun k => by rw [bE_repr_sum]; exact hy k

theorem compRing_eq_latt : compRing p Λ = latt p e Λ he hint := by
  apply le_antisymm
  · refine Subring.closure_le.2 ?_
    rintro _ ⟨c, hc, x, hx, rfl⟩ k
    rw [bE_repr_smul_tmul]
    exact mul_mem hc (alg_mem p e Λ hint x hx k)
  · intro y hy
    rw [← (bE p e).sum_repr y]
    refine sum_mem fun i _ => Subring.subset_closure ⟨_, hy i, e i, he i, ?_⟩
    rw [bE_apply]

theorem isLocalOrder_latt : IsLocalOrder p (latt p e Λ he hint) := by
  classical
  refine ⟨fun c hc y hy k => ?_, ⟨Finset.univ.image (bE p e), fun x hx => ?_⟩, ?_⟩
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact mul_mem hc (hy k)
  · let c : Loc A p → p.adicCompletion ℚ := fun y =>
      if h : ∃ i, bE p e i = y then (bE p e).repr x h.choose else 0
    have hc : ∀ i, c (bE p e i) = (bE p e).repr x i := by
      intro i
      have h : ∃ j, bE p e j = bE p e i := ⟨i, rfl⟩
      simp only [c, dif_pos h]
      rw [(bE p e).injective h.choose_spec]
    refine ⟨c, fun y => ?_, ?_⟩
    · simp only [c]; split_ifs
      · exact hx _
      · exact zero_mem _
    · rw [Finset.sum_image fun i _ j _ h => (bE p e).injective h]
      simp only [hc]
      exact ((bE p e).sum_repr x).symm
  · rw [eq_top_iff, ← (bE p e).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩ k
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

end Lattice

/-! ### The global order `Λ' = A ∩ Γ ∩ Λ[1/ℓ]` -/

section Global

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- `Λ[1/n] = {x | n^k x ∈ Λ for some k}`. -/
def invPow (Λ : Subring A) (n : ℕ) : Subring A where
  carrier := {x | ∃ k : ℕ, (n ^ k) • x ∈ Λ}
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact Λ.mul_mem hk hl
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact Λ.add_mem (Λ.toAddSubgroup.nsmul_mem hk _) (Λ.toAddSubgroup.nsmul_mem hl _)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg]; exact Λ.neg_mem hk⟩

variable (p : HeightOneSpectrum (𝓞 ℚ)) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Basis ι ℚ A)
  (Λ : Subring A) (he : ∀ i, e i ∈ Λ) (hint : ∀ x ∈ Λ, ∀ k, ∃ t : ℤ, e.repr x k = t)

/-- **Key step.** If `Λ` is maximal among orders containing it (with `ℤ`-basis `e`), every
`ℤ_p`-order `Γ ⊇ Λ_p` of `A_p` is contained in `Λ_p`. -/
theorem le_latt (hO : IsOrder Λ) (hmax : ∀ O' : Subring A, IsOrder O' → Λ ≤ O' → O' = Λ)
    {Γ : Subring (Loc A p)} (hΓ : IsLocalOrder p Γ) (hle : latt p e Λ he hint ≤ Γ) :
    Γ ≤ latt p e Λ he hint := by
  classical
  have hℓ : (ell p : ℚ) ≠ 0 := by exact_mod_cast (fact_ell p).out.ne_zero
  -- a uniform bound on the denominators of the coordinates of elements of `Γ`
  obtain ⟨s, hs⟩ := hΓ.2.1
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_fin p (s ×ˢ Finset.univ)
    (fun yi : Loc A p × ι => (bE p e).repr yi.1 yi.2)
  have hbound : ∀ γ ∈ Γ, ∀ i,
      (ell p : p.adicCompletion ℚ) ^ N * (bE p e).repr γ i ∈ p.adicCompletionIntegers ℚ := by
    intro γ hγ i
    obtain ⟨c, hc, rfl⟩ := hs γ hγ
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun y hy => ?_
    rw [mul_left_comm]
    exact mul_mem (hc y) (hN (y, i) (Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩))
  -- the order `Λ'`
  let Λ' : Subring A :=
    Γ.comap (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] Loc A p).toRingHom ⊓ invPow Λ (ell p)
  have hmemΛ' : ∀ x, x ∈ Λ' ↔ (1 ⊗ₜ x : Loc A p) ∈ Γ ∧ ∃ k : ℕ, (ell p ^ k) • x ∈ Λ :=
    fun x => Iff.rfl
  have hΛΛ' : Λ ≤ Λ' := fun x hx =>
    (hmemΛ' x).2 ⟨hle (tmul_mem_latt p e Λ he hint hx), 0, by simpa using hx⟩
  have hcoord : ∀ x ∈ Λ', ∀ i, ∃ t : ℤ, (ell p : ℚ) ^ N * e.repr x i = t := by
    intro x hx i
    obtain ⟨hxΓ, k, hk⟩ := (hmemΛ' x).1 hx
    have h1 := hbound _ hxΓ i
    rw [bE_repr_tmul, ← map_natCast (algebraMap ℚ (p.adicCompletion ℚ)), ← map_pow,
      ← map_mul] at h1
    obtain ⟨t, ht⟩ := hint _ hk i
    rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at ht
    refine int_of_mem p _ k h1 (ell p ^ N * t) ?_
    push_cast; rw [← ht]; push_cast; ring
  have hO' : IsOrder Λ' := by
    refine ⟨?_, ?_⟩
    · let L : Submodule ℤ A :=
        Submodule.span ℤ (Set.range fun i => ((ell p : ℚ) ^ N)⁻¹ • e i)
      have hLfg : L.FG := Submodule.fg_span (Set.finite_range _)
      have hle' : Λ'.toAddSubgroup.toIntSubmodule ≤ L := by
        intro x hx
        rw [← e.sum_repr x]
        refine Submodule.sum_mem _ fun i _ => ?_
        obtain ⟨t, ht⟩ := hcoord x hx i
        have : e.repr x i • e i = t • (((ell p : ℚ) ^ N)⁻¹ • e i) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← ht, mul_comm, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hℓ), one_mul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact (Submodule.fg_iff_addSubgroup_fg _).1 (Submodule.FG.of_le hLfg hle')
    · rw [eq_top_iff, ← hO.2]
      exact Algebra.adjoin_mono hΛΛ'
  have hEq : Λ' = Λ := hmax Λ' hO' hΛΛ'
  -- every `γ ∈ Γ` is `1 ⊗ x + (element of Λ_p)` with `x ∈ Λ'`
  intro γ hγ
  choose m y hy hmy using fun i => exists_int_approx p ((bE p e).repr γ i) N (hbound γ hγ i)
  let x : A := ∑ i, ((m i : ℚ) / (ell p : ℚ) ^ N) • e i
  have hyL := sum_mem_latt p e Λ he hint hy
  have hdecomp : γ = 1 ⊗ₜ x + ∑ i, y i • bE p e i := by
    refine (bE p e).ext_elem fun i => ?_
    rw [map_add, Finsupp.add_apply, bE_repr_sum, bE_repr_tmul, Basis.repr_sum_self, map_div₀,
      map_pow, map_intCast, map_natCast]
    have hℓ' : (ell p : p.adicCompletion ℚ) ^ N ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (p.adicCompletion ℚ)), ← map_pow]
      exact (map_ne_zero _).2 (pow_ne_zero _ hℓ)
    field_simp
    linear_combination hmy i
  have hxΛ' : x ∈ Λ' := by
    refine (hmemΛ' x).2 ⟨?_, N, ?_⟩
    · rw [eq_sub_of_add_eq hdecomp.symm]
      exact Γ.sub_mem hγ (hle hyL)
    · rw [Finset.smul_sum]
      refine Λ.sum_mem fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero _ hℓ),
        Int.cast_smul_eq_zsmul]
      exact Λ.toAddSubgroup.zsmul_mem (he i) _
  rw [hEq] at hxΛ'
  rw [hdecomp]
  exact Subring.add_mem _ (tmul_mem_latt p e Λ he hint hxΛ') hyL

end Global

/-! ### The black box -/

/-- **Black box `MaximalLocalOfMaximal` is a theorem** (Reiner, *Maximal Orders*, Corollary
11.6, direction "⇒"): for a finite-dimensional `ℚ`-algebra `A` and a maximal order `Λ`, every
completion `Λ_p` is a maximal `ℤ_p`-order of `A_p`. -/
theorem maximalLocalOfMaximal : MaximalLocalOfMaximal := by
  intro A _ _ _ Λ hΛ p
  obtain ⟨ι, _, _, ⟨b⟩⟩ := exists_basis hΛ.1
  let e := basisQ hΛ.1 b
  have he : ∀ i, e i ∈ Λ := fun i => by simp only [e, basisQ_apply]; exact (b i).2
  have hint : ∀ x ∈ Λ, ∀ k, ∃ t : ℤ, e.repr x k = t :=
    fun x hx k => ⟨_, basisQ_repr hΛ.1 b x hx k⟩
  rw [compRing_eq_latt p e Λ he hint]
  refine ⟨isLocalOrder_latt p e Λ he hint, fun Γ hΓ hle => ?_⟩
  exact le_antisymm (le_latt p e Λ he hint hΛ.1 hΛ.2 hΓ hle) hle

/-! ### Consumers without the black box `MaximalLocalOfMaximal` -/

section Corollaries

open IsDedekindDomain nonZeroDivisors
open CliffAuto.Clifford CliffAuto.Clifford.CSA
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal
open CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- `CliffAuto.Clifford.RealCliffordTable.maximal_orders_unique_part3` (tex L2624) with the
black box `MaximalLocalOfMaximal` discharged by `maximalLocalOfMaximal`. -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hSL : NrdClassSemilinear.{0, 0})
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  CliffAuto.Clifford.RealCliffordTable.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD
    hLB hSL maximalLocalOfMaximal hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

/-- `CliffAuto.Clifford.RealCliffordTable.iso_implies_conj_iff` (tex L2625) with the black
box `MaximalLocalOfMaximal` discharged by `maximalLocalOfMaximal`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hSL : NrdClassSemilinear.{0, 0})
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  CliffAuto.Clifford.RealCliffordTable.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB
    hSL maximalLocalOfMaximal hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

end Corollaries

end CliffAuto.Orders.MaximalLocalOfMaximal

