import Mathlib
import CliffAuto.BlackBox.Reiner
import CliffAuto.Orders.MaximalOrdersFromReiner
import CliffAuto.Orders.MaximalOrdersGC

/-!
# Maximal `ℤ`-orders are maximal `𝓞_F`-orders (black box `MaximalOrdersOverCentre` removed)

NIGHT-QUEUE item 75. Proves `CliffAuto.BlackBox.Reiner.MaximalOrdersOverCentre` (the last clause
of Reiner Theorem 10.5 as cited at L2638 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, in the proof of
`prop:maximal-orders-unique`) at all universe levels.

Route:
* `isOrder_of_isOFOrder`: an `𝓞_F`-order is a `ℤ`-order. The `ℚ`-span of an `𝓞_F`-stable set is
  `F`-stable (every `f ∈ F` is `c / n` with `c ∈ 𝓞_F`, `n ∈ ℤ \ {0}`), so it contains the `F`-span.
* `ofLattice`, `isOFOrder_ofLattice`, `le_ofLattice`: for a `ℤ`-order `Λ`, `𝓞_F Λ` (the product
  `M * N` of the `ℤ`-submodules `M = 𝓞_F`, `N = Λ` of `A`) is an `𝓞_F`-order containing `Λ`:
  finitely generated (`Submodule.FG.mul`), a ring because `𝓞_F` is central (`M * N = N * M`).
* `maximalOrdersOverCentre`: the black box; then maximal `ℤ`-orders are `𝓞_F`-stable, hence
  maximal `𝓞_F`-orders, and conversely.

Corollaries: the main theorems of `MaximalOrdersFromReiner` (`conjClasses_bijection_of_reiner`,
`maxOrdersConj_iff_of_reiner`, `maximal_orders_part2_abstract`) and of `MaximalOrdersGC`
(`maximal_orders_unique_part2`, `maximal_orders_conj_iff_odd`, `bijection_of_nrd`,
`part3_setup`, `maximal_orders_unique_part3`, `iso_implies_conj_iff`) restated without the
hypothesis `hZ : MaximalOrdersOverCentre`. The other black-box hypotheses remain.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-16, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersOverCentre

open NumberField Module CliffAuto.BlackBox.Reiner CliffAuto.Orders

universe u v

section Main

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- Every `f ∈ F` is `c / n` with `c ∈ 𝓞_F` and `0 ≠ n ∈ ℤ`. -/
theorem exists_int_mul_mem [NumberField F] (f : F) : ∃ n : ℤ, n ≠ 0 ∧ ∃ c : 𝓞 F, (n : F) * f = c := by
  obtain ⟨n, hn, hint⟩ := exists_integral_multiples ℤ ℚ ({f} : Finset F)
  exact ⟨n, hn, ⟨n • f, hint f (Finset.mem_singleton_self f)⟩, by simp [zsmul_eq_mul]⟩

/-- The `ℚ`-span of an `𝓞_F`-stable set contains its `F`-span. -/
theorem span_rat_eq_top_of_span [NumberField F] [Algebra ℚ A] [IsScalarTower ℚ F A] (Λ : Subring A)
    (hstab : ∀ c : 𝓞 F, ∀ x ∈ Λ, algebraMap F A (c : F) * x ∈ Λ)
    (hspan : Submodule.span F (Λ : Set A) = ⊤) : Submodule.span ℚ (Λ : Set A) = ⊤ := by
  set S := Submodule.span ℚ (Λ : Set A)
  have hc : ∀ c : 𝓞 F, ∀ x ∈ S, algebraMap F A (c : F) * x ∈ S := by
    intro c x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hstab c y hy)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact S.smul_mem a hy
  let T : Submodule F A :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := by
        intro f x hx
        obtain ⟨n, hn, c, hc'⟩ := exists_int_mul_mem f
        have hf : f = ((n : ℚ)⁻¹ : ℚ) • (c : F) := by
          rw [← hc', Algebra.smul_def, ← mul_assoc]
          have : (algebraMap ℚ F ((n : ℚ)⁻¹)) * (n : F) = 1 := by
            rw [map_inv₀, map_intCast]
            exact inv_mul_cancel₀ (by exact_mod_cast hn)
          rw [this, one_mul]
        show f • x ∈ S
        rw [hf, smul_assoc, Algebra.smul_def (c : F) x]
        exact S.smul_mem _ (hc c x hx) }
  have : Submodule.span F (Λ : Set A) ≤ T := Submodule.span_le.2 Submodule.subset_span
  rw [hspan] at this
  exact eq_top_iff.2 fun x _ => (this (Submodule.mem_top : x ∈ ⊤) : x ∈ S)

/-- An `𝓞_F`-order is an order (a `ℤ`-order spanning `A` over `ℚ`). -/
theorem isOrder_of_isOFOrder [NumberField F] [Algebra ℚ A] [IsScalarTower ℚ F A] {Λ : Subring A} (h : IsOFOrder F Λ) : IsOrder Λ :=
  ⟨h.1.1, (MaximalOrdersFromReiner.span_eq_top_iff_adjoin_eq_top Λ).1
    (span_rat_eq_top_of_span Λ h.1.2.1 h.1.2.2)⟩

variable (F A) in
/-- `𝓞_F` as a `ℤ`-submodule of `A`. -/
def intsSub : Submodule ℤ A :=
  LinearMap.range ((algebraMap F A).toAddMonoidHom.comp
    (algebraMap (𝓞 F) F).toAddMonoidHom).toIntLinearMap

theorem mem_intsSub (c : 𝓞 F) : algebraMap F A (c : F) ∈ intsSub F A := ⟨c, rfl⟩

theorem intsSub_fg [NumberField F] : (intsSub F A).FG :=
  by rw [intsSub, LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _

theorem intsSub_mul_le : intsSub F A * intsSub F A ≤ intsSub F A := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  exact ⟨c * d, by simp⟩

theorem one_mem_intsSub : (1 : A) ∈ intsSub F A := ⟨1, by simp⟩

/-- `Λ` as a `ℤ`-submodule. -/
def latSub (Λ : Subring A) : Submodule ℤ A := Λ.toAddSubgroup.toIntSubmodule

theorem latSub_mul_le (Λ : Subring A) : latSub Λ * latSub Λ ≤ latSub Λ :=
  Submodule.mul_le.2 fun _ hx _ hy => Λ.mul_mem hx hy

theorem intsSub_comm (N : Submodule ℤ A) : intsSub F A * N = N * intsSub F A := by
  refine Submodule.mul_comm_of_commute ?_
  rintro _ ⟨c, rfl⟩ n _
  exact Algebra.commutes _ n

variable (F) in
/-- The `ℤ`-module `𝓞_F Λ`. -/
def prodSub (Λ : Subring A) : Submodule ℤ A := intsSub F A * latSub Λ

theorem prodSub_mul_le (Λ : Subring A) : prodSub F Λ * prodSub F Λ ≤ prodSub F Λ := by
  unfold prodSub
  calc intsSub F A * latSub Λ * (intsSub F A * latSub Λ)
      = intsSub F A * (latSub Λ * intsSub F A) * latSub Λ := by simp only [mul_assoc]
    _ = intsSub F A * intsSub F A * (latSub Λ * latSub Λ) := by
        rw [← intsSub_comm]; simp only [mul_assoc]
    _ ≤ intsSub F A * latSub Λ := mul_le_mul' intsSub_mul_le (latSub_mul_le Λ)

variable (F) in
/-- The subring `𝓞_F Λ`. -/
def ofLattice (Λ : Subring A) : Subring A where
  carrier := prodSub F Λ
  add_mem' := (prodSub F Λ).add_mem
  zero_mem' := (prodSub F Λ).zero_mem
  neg_mem' := (prodSub F Λ).neg_mem
  one_mem' := by
    rw [← mul_one (1 : A)]
    exact Submodule.mul_mem_mul one_mem_intsSub Λ.one_mem
  mul_mem' := fun ha hb => prodSub_mul_le Λ (Submodule.mul_mem_mul ha hb)

theorem mem_ofLattice {Λ : Subring A} {x : A} : x ∈ ofLattice F Λ ↔ x ∈ prodSub F Λ :=
  Iff.rfl

theorem le_ofLattice (Λ : Subring A) : Λ ≤ ofLattice F Λ := by
  intro x hx
  rw [mem_ofLattice, ← one_mul x]
  exact Submodule.mul_mem_mul one_mem_intsSub hx

/-- For an order `Λ`, `𝓞_F Λ` is an `𝓞_F`-order. -/
theorem isOFOrder_ofLattice [NumberField F] [Algebra ℚ A] [IsScalarTower ℚ F A]
    {Λ : Subring A} (h : IsOrder Λ) : IsOFOrder F (ofLattice F Λ) := by
  have hfg : (prodSub F Λ).FG := by
    refine intsSub_fg.mul ?_
    rw [latSub, Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact h.1
  have hspanQ : Submodule.span ℚ (Λ : Set A) = ⊤ :=
    (MaximalOrdersFromReiner.span_eq_top_iff_adjoin_eq_top Λ).2 h.2
  have hspanF : Submodule.span F (Λ : Set A) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ Submodule.span ℚ (Λ : Set A) := hspanQ ▸ Submodule.mem_top
    exact (Submodule.span_le_restrictScalars ℚ F (Λ : Set A)) hx
  refine ⟨⟨(Submodule.fg_iff_addSubgroup_fg _).1 hfg, ?_, ?_⟩, ?_⟩
  · intro c x hx
    have : algebraMap F A (c : F) * x ∈ intsSub F A * prodSub F Λ :=
      Submodule.mul_mem_mul (mem_intsSub c) hx
    refine (?_ : intsSub F A * prodSub F Λ ≤ prodSub F Λ) this
    unfold prodSub
    rw [← mul_assoc]
    exact mul_le_mul' intsSub_mul_le le_rfl
  · exact eq_top_iff.2 (hspanF ▸ Submodule.span_mono (le_ofLattice (F := F) Λ))
  · intro c
    rw [mem_ofLattice, ← mul_one (algebraMap F A (c : F))]
    exact Submodule.mul_mem_mul (mem_intsSub c) Λ.one_mem

end Main

/-- **`MaximalOrdersOverCentre` proved** (Reiner Theorem 10.5, last clause, as cited at L2638 of
the auto tex): for a number field `F` and an `F`-algebra `A` (with compatible `ℚ`-structure), a
subring is a maximal order (`Orders.IsMaximalOrder`: maximal `ℤ`-order spanning `A` over `ℚ`)
iff it is a maximal `𝓞_F`-order. The hypothesis `[FiniteDimensional F A]` of the black box is
not used. -/
theorem maximalOrdersOverCentre : MaximalOrdersOverCentre.{u, v} := by
  intro F _ _ A _ _ _ _ _ Λ
  constructor
  · rintro ⟨hΛ, hmax⟩
    have hL := isOFOrder_ofLattice (F := F) hΛ
    have heq : ofLattice F Λ = Λ :=
      hmax _ (isOrder_of_isOFOrder hL) (le_ofLattice (F := F) Λ)
    rw [heq] at hL
    exact ⟨hL, fun Λ' h' hle => hmax Λ' (isOrder_of_isOFOrder h') hle⟩
  · rintro ⟨hΛ, hmax⟩
    refine ⟨isOrder_of_isOFOrder hΛ, fun Λ' h' hle => ?_⟩
    have hL := isOFOrder_ofLattice (F := F) h'
    have heq : ofLattice F Λ' = Λ := hmax _ hL (hle.trans (le_ofLattice (F := F) Λ'))
    exact le_antisymm (heq ▸ le_ofLattice (F := F) Λ') hle

/-! ### Corollaries: `MaximalOrdersFromReiner` without `hZ` -/

section FromReiner

open CliffAuto.Orders.MaximalOrdersInner (innerAut)
open CliffAuto.Orders.MaximalOrdersProduct (MaxOrdersConj)

/-- `MaximalOrdersFromReiner.conjClasses_bijection_of_reiner` without `MaximalOrdersOverCentre`. -/
theorem conjClasses_bijection_of_reiner (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v})
    (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : A → F), finrank F A = n ^ 2 ∧ IsReducedNorm F n nrd ∧
      ∃ d : {Λ' : Subring A // IsMaximalOrder Λ'} → EichlerGroup F A n,
        (∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'}, ∀ g : EichlerGroup F A n,
          NrdClass F n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring A // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : Aˣ, Λ₂.1 = Λ₁.1.map (innerAut w : A →+* A)) ∧
        Function.Surjective d :=
  MaximalOrdersFromReiner.conjClasses_bijection_of_reiner hRN hCE hWD hMul hE hS
    maximalOrdersOverCentre F A hEc Λ hΛ

/-- `MaximalOrdersFromReiner.maxOrdersConj_iff_of_reiner` without `MaximalOrdersOverCentre`. -/
theorem maxOrdersConj_iff_of_reiner (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v})
    (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : A → F), finrank F A = n ^ 2 ∧ IsReducedNorm F n nrd ∧
      (MaxOrdersConj A ↔ ∀ g : EichlerGroup F A n, g = 1) :=
  MaximalOrdersFromReiner.maxOrdersConj_iff_of_reiner hRN hCE hWD hMul hE hS
    maximalOrdersOverCentre F A hEc Λ hΛ

open CliffAuto.Clifford in
/-- `MaximalOrdersFromReiner.maximal_orders_part2_abstract` without `MaximalOrdersOverCentre`. -/
theorem maximal_orders_part2_abstract {W : Type v} [AddCommGroup W] [Module ℚ W]
    {q : QuadraticForm ℚ W} {r : ℕ} {b : Module.Basis (Fin r) ℚ W}
    (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ CSA.Jscalar q b)
    (K : Type u) [Field K] [NumberField K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → EichlerGroup K (Clf q) n,
        (∀ Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}, ∀ g : EichlerGroup K (Clf q) n,
          NrdClass K n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d :=
  MaximalOrdersFromReiner.maximal_orders_part2_abstract hRN hCE hWD hMul hE hS
    maximalOrdersOverCentre hb hnd hr hr3 hδ K Λ hΛ

end FromReiner

/-! ### Corollaries: `MaximalOrdersGC` without `hZ` -/

section GC

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.BlackBox.ReinerLocal
open CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)
open IsDedekindDomain nonZeroDivisors

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- `MaximalOrdersGC.maximal_orders_unique_part2` (tex L2618-2623) without
`MaximalOrdersOverCentre`. -/
theorem maximal_orders_unique_part2 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
        (∀ (Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}) (M : AddSubgroup (Clf q))
          (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsConnecting K Λ Λ'.1 M →
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = latticeNrd nrd M →
          d Λ' = gcMk q b K I) ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d :=
  MaximalOrdersGC.maximal_orders_unique_part2 hRN hCE hWD hMul hE hS maximalOrdersOverCentre
    hLD hLB hR hb hnd hr hr3 hδ Λ hΛ

/-- `MaximalOrdersGC.maximal_orders_conj_iff_odd` (tex L2624) without
`MaximalOrdersOverCentre`. -/
theorem maximal_orders_conj_iff_odd (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      Odd (Nat.card (ClC q b K)) :=
  MaximalOrdersGC.maximal_orders_conj_iff_odd hRN hCE hWD hMul hE hS maximalOrdersOverCentre
    hLD hLB hR hb hnd hr hr3 hδ Λ hΛ

/-- `MaximalOrdersGC.bijection_of_nrd` without `MaximalOrdersOverCentre`. -/
theorem bijection_of_nrd (hCE : ConnectingLatticeExists.{0, 0})
    (hWD : NrdClassWellDefined.{0, 0}) (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (F : Type) [Field F] [NumberField F] (A : Type) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (n : ℕ) (nrd : A → F) (hn : finrank F A = n ^ 2)
    (hnrd : IsReducedNorm F n nrd) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ d : {Λ' : Subring A // IsMaximalOrder Λ'} → EichlerGroup F A n,
      (∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'}, ∀ g : EichlerGroup F A n,
        NrdClass F n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring A // IsMaximalOrder Λ'},
        d Λ₁ = d Λ₂ ↔ ∃ w : Aˣ, Λ₂.1 = Λ₁.1.map (innerAut w : A →+* A)) ∧
      Function.Surjective d :=
  MaximalOrdersGC.bijection_of_nrd hCE hWD hMul hE hS maximalOrdersOverCentre F A hEc n nrd hn
    hnrd Λ hΛ

/-- `MaximalOrdersGC.part3_setup` without `MaximalOrdersOverCentre`. -/
theorem part3_setup (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
      Function.Surjective d ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
        d Λ₁ = d Λ₂ ↔ ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁.1 : Set (Clf q)) = Λ₂.1) ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
        Nonempty (Λ₁.1 ≃+* Λ₂.1) ↔ d Λ₂ = d Λ₁ ∨ d Λ₂ = (d Λ₁)⁻¹) :=
  MaximalOrdersGC.part3_setup hRN hCE hWD hMul hE hS maximalOrdersOverCentre hLD hLB hR hSL hAS
    hb hnd hr hr3 hδ

/-- `MaximalOrdersGC.maximal_orders_unique_part3` (tex L2625-2626) without
`MaximalOrdersOverCentre`. -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  MaximalOrdersGC.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS maximalOrdersOverCentre hLD
    hLB hR hSL hAS hb hnd hr hr3 hδ

/-- `MaximalOrdersGC.iso_implies_conj_iff` (tex L2626) without `MaximalOrdersOverCentre`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  MaximalOrdersGC.iso_implies_conj_iff hRN hCE hWD hMul hE hS maximalOrdersOverCentre hLD hLB hR
    hSL hAS hb hnd hr hr3 hδ

end GC

end CliffAuto.Orders.MaximalOrdersOverCentre

