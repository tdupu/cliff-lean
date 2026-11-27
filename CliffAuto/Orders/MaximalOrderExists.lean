import Mathlib
import CliffAuto.Orders.MaximalOrdersFinal

/-!
# Maximal orders exist (elimination of the black box `MaximalOrderExists`)

NIGHT-QUEUE item 89. Proves `CliffAuto.BlackBox.ReinerLocalGlobal.MaximalOrderExists`
(Reiner, *Maximal orders*, Corollary 10.4, as used at auto tex L2696–2704 in the proof of
`prop:maximal-orders-unique` (3)): every finite-dimensional simple `ℚ`-algebra has a maximal
order (in the sense of `CliffAuto.Orders.IsMaximalOrder`).

Proof.
1. *An order exists* (`exists_order`). Let `e` be a `ℚ`-basis of `A` and `L` the `ℤ`-span of
   `1` and the `e i`. The left order `O_l(L) = {x | x L ⊆ L}` is a subring, contained in `L`
   (as `1 ∈ L`), hence finitely generated (`ℤ` is Noetherian); and `N • e i ∈ O_l(L)` for a
   common denominator `N` of the structure constants of `e`, so `O_l(L)` spans `A`.
2. *The trace form is nondegenerate* (`traceForm_nondegenerate`): its radical is a two-sided
   ideal (the trace is cyclic), not all of `A` because `tr(1) = dim A ≠ 0` in characteristic
   `0`, hence zero as `A` is simple. So the discriminant of every order is nonzero.
3. `CliffAuto.Orders.exists_maximal_and_finite` (`lem:discriminant-basics` (4)) then puts the
   order of step 1 inside a maximal order.

The corollaries `maximal_orders_unique_part3'` and `iso_implies_conj_iff'` are
`MaximalOrdersFinal.maximal_orders_unique_part3` / `iso_implies_conj_iff` with the hypothesis
`MaximalOrderExists` discharged.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrderExists

open Module CliffAuto.Orders

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem ltrace_add (a b : A) : ltrace (a + b) = ltrace a + ltrace b := by
  have : LinearMap.mulLeft ℚ (a + b) = LinearMap.mulLeft ℚ a + LinearMap.mulLeft ℚ b :=
    LinearMap.ext fun _ => add_mul _ _ _
  rw [ltrace, this, map_add]; rfl

theorem ltrace_neg (a : A) : ltrace (-a) = -ltrace a := by
  have : LinearMap.mulLeft ℚ (-a) = -LinearMap.mulLeft ℚ a :=
    LinearMap.ext fun _ => neg_mul _ _
  rw [ltrace, this, map_neg]; rfl

theorem ltrace_mul_comm [FiniteDimensional ℚ A] (a b : A) : ltrace (a * b) = ltrace (b * a) := by
  simp only [ltrace, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℚ _ _

theorem ltrace_one [FiniteDimensional ℚ A] : ltrace (1 : A) = (finrank ℚ A : ℚ) := by
  rw [ltrace, LinearMap.mulLeft_one]
  exact LinearMap.trace_one ℚ A

/-- The radical `{x | ∀ y, tr(x y) = 0}` of the trace form, as a two-sided ideal. -/
noncomputable def traceRadical [FiniteDimensional ℚ A] : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ∀ y, ltrace (x * y) = 0}
    (fun y => by simp [ltrace])
    (fun {x z} hx hz y => by
      rw [add_mul, ltrace_add, hx y, hz y, add_zero])
    (fun {x} hx y => by
      rw [neg_mul, ltrace_neg, hx y, neg_zero])
    (fun {a x} hx y => by
      rw [mul_assoc, ltrace_mul_comm, mul_assoc]
      exact hx _)
    (fun {x a} hx y => by
      rw [mul_assoc]
      exact hx _)

/-- The trace form of a finite-dimensional simple `ℚ`-algebra is nondegenerate. -/
theorem traceForm_nondegenerate [FiniteDimensional ℚ A] [IsSimpleRing A] :
    (traceForm (A := A)).Nondegenerate := by
  have hrad : ∀ x : A, (∀ y, ltrace (x * y) = 0) → x = 0 := by
    intro x hx
    have hmem : x ∈ traceRadical (A := A) := by
      rw [traceRadical, TwoSidedIdeal.mem_mk']; exact hx
    rcases IsSimpleOrder.eq_bot_or_eq_top (traceRadical (A := A)) with h | h
    · rw [h] at hmem
      exact (TwoSidedIdeal.mem_bot _).1 hmem
    · exfalso
      have h1 : (1 : A) ∈ traceRadical (A := A) := by rw [h]; exact TwoSidedIdeal.mem_top _
      rw [traceRadical, TwoSidedIdeal.mem_mk'] at h1
      have h2 : ltrace (1 * 1 : A) = 0 := h1 1
      rw [one_mul, ltrace_one] at h2
      have : 0 < finrank ℚ A := Module.finrank_pos
      exact this.ne' (by exact_mod_cast h2)
  refine ⟨fun x hx => hrad x fun y => by simpa [traceForm_apply] using hx y,
    fun y hy => hrad y fun x => ?_⟩
  rw [ltrace_mul_comm]
  simpa [traceForm_apply] using hy x

/-- Step 1: a finite-dimensional `ℚ`-algebra has an order (the left order of the `ℤ`-span of `1`
and a `ℚ`-basis). -/
theorem exists_order [FiniteDimensional ℚ A] : ∃ O : Subring A, IsOrder O := by
  classical
  let n := finrank ℚ A
  let e : Basis (Fin n) ℚ A := Module.finBasis ℚ A
  let S : Set A := insert 1 (Set.range e)
  let L : Submodule ℤ A := Submodule.span ℤ S
  let O : Subring A :=
    { carrier := {x | ∀ y ∈ L, x * y ∈ L}
      mul_mem' := fun {x y} hx hy z hz => by rw [mul_assoc]; exact hx _ (hy _ hz)
      one_mem' := fun y hy => by rwa [one_mul]
      add_mem' := fun {x y} hx hy z hz => by rw [add_mul]; exact L.add_mem (hx _ hz) (hy _ hz)
      zero_mem' := fun y _ => by rw [zero_mul]; exact L.zero_mem
      neg_mem' := fun {x} hx z hz => by rw [neg_mul]; exact L.neg_mem (hx _ hz) }
  have h1L : (1 : A) ∈ L := Submodule.subset_span (Set.mem_insert _ _)
  have heL : ∀ i, e i ∈ L := fun i =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hOL : ∀ x ∈ O, x ∈ L := fun x hx => by simpa using hx 1 h1L
  -- membership in `O` is tested on the generators of `L`
  have hmemO : ∀ x : A, (∀ s ∈ S, x * s ∈ L) → x ∈ O := by
    intro x hx y hy
    refine Submodule.span_induction (fun s hs => hx s hs) (by simp) ?_ ?_ hy
    · intro a b _ _ ha hb; rw [mul_add]; exact L.add_mem ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact L.smul_mem c ha
  -- a common denominator of the structure constants
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun t : Fin n × Fin n × Fin n => e.repr (e t.1 * e t.2.1) t.2.2)
  have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero N)
  have hNe : ∀ i, ((N : ℤ) : ℚ) • e i ∈ O := by
    intro i
    refine hmemO _ fun s hs => ?_
    rcases hs with rfl | ⟨j, rfl⟩
    · rw [mul_one, Int.cast_smul_eq_zsmul]; exact L.smul_mem _ (heL i)
    · rw [smul_mul_assoc, ← e.sum_repr (e i * e j), Finset.smul_sum]
      refine L.sum_mem fun k _ => ?_
      obtain ⟨z, hz⟩ := hN (i, j, k)
      rw [smul_smul]
      have : ((N : ℤ) : ℚ) * e.repr (e i * e j) k = (z : ℚ) := by
        rw [← zsmul_eq_mul]; exact hz.symm
      rw [this, Int.cast_smul_eq_zsmul]
      exact L.smul_mem _ (heL k)
  refine ⟨O, ?_, ?_⟩
  · -- finitely generated
    have hLfg : L.FG := Submodule.fg_span ((Set.finite_range e).insert 1)
    let O' : Submodule ℤ A := O.toAddSubgroup.toIntSubmodule
    have hle : O' ≤ L := fun x hx => hOL x hx
    have := Submodule.FG.of_le hLfg hle
    exact (Submodule.fg_iff_addSubgroup_fg O').1 this
  · -- spans
    rw [eq_top_iff]
    intro x _
    rw [← e.sum_repr x]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
    have : e i = ((N : ℤ) : ℚ)⁻¹ • (((N : ℤ) : ℚ) • e i) := by
      rw [smul_smul, inv_mul_cancel₀ hN0, one_smul]
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (hNe i)) _

/-- **Black box `MaximalOrderExists` is a theorem** (Reiner Corollary 10.4): every
finite-dimensional simple `ℚ`-algebra has a maximal order. Divergence: none (statement is the
black box verbatim). -/
theorem maximalOrderExists : CliffAuto.BlackBox.ReinerLocalGlobal.MaximalOrderExists := by
  intro A _ _ _ _
  obtain ⟨O, hO⟩ := exists_order (A := A)
  obtain ⟨κ, _, _, ⟨b⟩⟩ := exists_basis hO
  have hd : disc (fun i => (b i : A)) ≠ 0 := by
    rw [disc_eq_det_toMatrix₂ hO b]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (basisQ hO b)).1
      traceForm_nondegenerate
  obtain ⟨⟨M, hM, -⟩, -⟩ := exists_maximal_and_finite hO b hd O hO
  exact ⟨M, hM⟩

section Corollaries

open NumberField CliffAuto.Clifford CliffAuto.Clifford.CSA
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- `MaximalOrdersFinal.maximal_orders_unique_part3` (`prop:maximal-orders-unique` (3), tex
L2625-2626) without the hypothesis `MaximalOrderExists`, now a theorem. -/
theorem maximal_orders_unique_part3' (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hSAE : SplitAlmostEverywhere) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  MaximalOrdersFinal.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD hLB hR hSL
    maximalOrderExists hSAE hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

/-- `MaximalOrdersFinal.iso_implies_conj_iff` (`prop:maximal-orders-unique` (3), "In
particular", tex L2626) without the hypothesis `MaximalOrderExists`, now a theorem. -/
theorem iso_implies_conj_iff' (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hSAE : SplitAlmostEverywhere) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  MaximalOrdersFinal.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB hR hSL
    maximalOrderExists hSAE hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

end Corollaries

end CliffAuto.Orders.MaximalOrderExists

