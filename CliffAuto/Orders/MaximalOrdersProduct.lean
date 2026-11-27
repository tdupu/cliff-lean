import Mathlib
import CliffAuto.Orders.MaximalOrdersMatrix
import CliffAuto.Orders.MaximalOrdersSplitCentre

/-!
# `prop:maximal-orders-unique` (1): maximal orders of a product; the `r` odd, `δ` square case

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627; part (1) L2617: "If `r` is even, or if `r`
is odd and `δ` is a square in `ℚ`, then all the maximal orders of `C` are conjugate."). The proof
reduces to factors at L2637-2639: "Thus `C ≅ C₊ × C₊` if `δ` is a square ... By [Reiner, Theorem
10.5], the maximal orders of a product are the products of maximal orders of the factors ...
Conjugation acts componentwise", and finishes (1) at L2670-2673. NIGHT-QUEUE item 58.

## Contents

* (a) `isMaximalOrder_iff_prod`: for `ℚ`-algebras `A`, `B`, a subring `Λ ⊆ A × B` is a maximal
  order iff `Λ = Λ₁ × Λ₂` with `Λ₁`, `Λ₂` maximal orders of `A`, `B` (the part of Reiner Thm 10.5
  used in the tex, for `ℤ`-orders over `ℚ`). Ingredients: `isOrder_pr₁/₂` (projections of an order
  are orders), `isOrder_prod`, `le_prod_pr` (`Λ ⊆ π₁Λ × π₂Λ`), `eq_prod_pr_of_isMaximalOrder`,
  `isMaximalOrder_pr₁/₂`, `isMaximalOrder_prod`.
* (b) `MaxOrdersConj A` ("any two maximal orders of `A` are conjugate by a unit of `A`");
  `maxOrdersConj_prod` (componentwise conjugation by `prodUnit u₁ u₂`),
  `maxOrdersConj_of_algEquiv` (transport), `maxOrdersConj_matrix_prod` (`M_N(ℚ) × M_N(ℚ)`).
* `maximal_orders_unique_prod`: part (1) for `C = Clf q` whenever `C ≃ₐ[ℚ] M_N(ℚ) × M_N(ℚ)`.
* `maximal_orders_unique_odd_square`: part (1) for `r` odd, `δ = s²` and `C₊ ≃ₐ[ℚ] M_N(ℚ)`
  (`C ≅ C₊ × C₊` from `CSA2.nonempty_equiv_prod`).

## Which cases of part (1) are now covered (with `MaximalOrdersMatrix`)

* `r` even, `C` split: `MaximalOrdersMatrix.maximal_orders_unique_split`.
* `r` odd, `δ` square, `C₊` split: this file.
* Remaining: `r` even with `C ≅ M_k(D)`, `D ≠ ℚ` a division algebra; and `r` odd, `δ` square with
  `C₊` not split. Both need conjugacy of maximal orders in a non-split central simple
  `ℚ`-algebra (the tex's Reiner/Eichler argument with `Cl_A(ℤ) = 1`), not formalized here.
  `MaxOrdersConj` of `C₊` would close the second case through `maxOrdersConj_prod`.

## Divergences

* Part (a) is stated for arbitrary `ℚ`-algebras `A`, `B` (finite dimensionality is not needed:
  `IsOrder` already includes finite generation over `ℤ` and `ℚ`-generation). Reiner 10.5 also says
  maximal `ℤ`-orders of a simple component with centre `F` are maximal `O_F`-orders; that clause
  is not formalized (not needed for `F = ℚ`).
* The split hypothesis is an explicit isomorphism (`C ≃ₐ[ℚ] M_N(ℚ)²`, or `C₊ ≃ₐ[ℚ] M_N(ℚ)`),
  added to the tex's "`r` odd and `δ` a square". `r > 3` is not used.
* Conventions as in `MaximalOrdersMatrix`: `C = Clf q = CliffordAlgebra (-q)`, `C₊ =
  CliffordAlgebra.even (-q)`, orthogonal basis `b` with `q (b j) ≠ 0`, `δ = Jscalar q b`;
  "conjugate" is `innerAut u '' Λ₁ = Λ₂` (or `Subring.map` form in `MaxOrdersConj`).

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-15, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersProduct

open CliffAuto.Orders CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.Orders.MaximalOrdersInner (innerAut)
open CliffAuto.Orders.MaximalOrdersMatrix (MQ mem_map_innerAut mem_map_algEquiv
  maximalOrders_conj_of_algEquiv)
open CliffAuto.Orders.MaximalOrdersSplitCentre (prodUnit)
open CliffAuto.Orders.ExCliffordOrder (isOrder_map isMaximalOrder_map)

section Product

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

/-- `π₁(Λ) ⊆ A`. -/
def pr₁ (Λ : Subring (A × B)) : Subring A := Λ.map (RingHom.fst A B)

/-- `π₂(Λ) ⊆ B`. -/
def pr₂ (Λ : Subring (A × B)) : Subring B := Λ.map (RingHom.snd A B)

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem le_prod_pr (Λ : Subring (A × B)) : Λ ≤ (pr₁ Λ).prod (pr₂ Λ) :=
  fun x hx => Subring.mem_prod.2 ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

theorem isOrder_pr₁ {Λ : Subring (A × B)} (hΛ : IsOrder Λ) : IsOrder (pr₁ Λ) := by
  refine ⟨?_, ?_⟩
  · have h1 := (Submodule.fg_iff_addSubgroup_fg Λ.toAddSubgroup.toIntSubmodule).2 hΛ.1
    have h2 := h1.map (LinearMap.fst ℤ A B)
    rw [Submodule.fg_iff_addSubgroup_fg] at h2
    convert h2 using 1
    ext x
    exact Iff.rfl
  · have h : Algebra.adjoin ℚ ((AlgHom.fst ℚ A B) '' (Λ : Set (A × B))) = ⊤ := by
      rw [← AlgHom.map_adjoin, hΛ.2]
      exact eq_top_iff.2 fun x _ => ⟨(x, 0), trivial, rfl⟩
    rw [pr₁, Subring.coe_map]
    exact h

theorem isOrder_pr₂ {Λ : Subring (A × B)} (hΛ : IsOrder Λ) : IsOrder (pr₂ Λ) := by
  refine ⟨?_, ?_⟩
  · have h1 := (Submodule.fg_iff_addSubgroup_fg Λ.toAddSubgroup.toIntSubmodule).2 hΛ.1
    have h2 := h1.map (LinearMap.snd ℤ A B)
    rw [Submodule.fg_iff_addSubgroup_fg] at h2
    convert h2 using 1
    ext x
    exact Iff.rfl
  · have h : Algebra.adjoin ℚ ((AlgHom.snd ℚ A B) '' (Λ : Set (A × B))) = ⊤ := by
      rw [← AlgHom.map_adjoin, hΛ.2]
      exact eq_top_iff.2 fun x _ => ⟨(0, x), trivial, rfl⟩
    rw [pr₂, Subring.coe_map]
    exact h

theorem isOrder_prod {O₁ : Subring A} {O₂ : Subring B} (h₁ : IsOrder O₁) (h₂ : IsOrder O₂) :
    IsOrder (O₁.prod O₂) := by
  refine ⟨?_, ?_⟩
  · have g1 := (Submodule.fg_iff_addSubgroup_fg O₁.toAddSubgroup.toIntSubmodule).2 h₁.1
    have g2 := (Submodule.fg_iff_addSubgroup_fg O₂.toAddSubgroup.toIntSubmodule).2 h₂.1
    have h := g1.prod g2
    rw [Submodule.fg_iff_addSubgroup_fg] at h
    convert h using 1
    ext x
    exact Iff.rfl
  · set S := Algebra.adjoin ℚ ((O₁.prod O₂ : Subring (A × B)) : Set (A × B))
    let T₁ : Subalgebra ℚ A :=
      { carrier := {x | (x, 0) ∈ S}
        mul_mem' := fun {x y} hx hy => by
          have := S.mul_mem hx hy
          simpa using this
        add_mem' := fun {x y} hx hy => by
          have := S.add_mem hx hy
          simpa using this
        algebraMap_mem' := fun c => by
          have h1 : ((1 : A), (0 : B)) ∈ S :=
            Algebra.subset_adjoin (Subring.mem_prod.2 ⟨O₁.one_mem, O₂.zero_mem⟩)
          have := S.smul_mem h1 c
          simpa [Algebra.algebraMap_eq_smul_one] using this }
    let T₂ : Subalgebra ℚ B :=
      { carrier := {y | (0, y) ∈ S}
        mul_mem' := fun {x y} hx hy => by
          have := S.mul_mem hx hy
          simpa using this
        add_mem' := fun {x y} hx hy => by
          have := S.add_mem hx hy
          simpa using this
        algebraMap_mem' := fun c => by
          have h1 : ((0 : A), (1 : B)) ∈ S :=
            Algebra.subset_adjoin (Subring.mem_prod.2 ⟨O₁.zero_mem, O₂.one_mem⟩)
          have := S.smul_mem h1 c
          simpa [Algebra.algebraMap_eq_smul_one] using this }
    have hT₁ : T₁ = ⊤ := eq_top_iff.2 (h₁.2 ▸ Algebra.adjoin_le fun x hx =>
      Algebra.subset_adjoin (Subring.mem_prod.2 ⟨hx, O₂.zero_mem⟩))
    have hT₂ : T₂ = ⊤ := eq_top_iff.2 (h₂.2 ▸ Algebra.adjoin_le fun y hy =>
      Algebra.subset_adjoin (Subring.mem_prod.2 ⟨O₁.zero_mem, hy⟩))
    refine eq_top_iff.2 fun z _ => ?_
    have ha : (z.1, (0 : B)) ∈ S := by
      have : z.1 ∈ T₁ := hT₁ ▸ trivial
      exact this
    have hb : ((0 : A), z.2) ∈ S := by
      have : z.2 ∈ T₂ := hT₂ ▸ trivial
      exact this
    have := S.add_mem ha hb
    simpa using this

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem prod_le_prod_iff {O₁ O₁' : Subring A} {O₂ O₂' : Subring B} :
    O₁.prod O₂ ≤ O₁'.prod O₂' ↔ O₁ ≤ O₁' ∧ O₂ ≤ O₂' := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have : ((x, (0 : B)) : A × B) ∈ O₁.prod O₂ := Subring.mem_prod.2 ⟨hx, O₂.zero_mem⟩
      exact (Subring.mem_prod.1 (h this)).1
    · have : (((0 : A), y) : A × B) ∈ O₁.prod O₂ := Subring.mem_prod.2 ⟨O₁.zero_mem, hy⟩
      exact (Subring.mem_prod.1 (h this)).2
  · rintro ⟨h₁, h₂⟩ z hz
    exact Subring.mem_prod.2 ⟨h₁ (Subring.mem_prod.1 hz).1, h₂ (Subring.mem_prod.1 hz).2⟩

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem prod_inj {O₁ O₁' : Subring A} {O₂ O₂' : Subring B} (h : O₁.prod O₂ = O₁'.prod O₂') :
    O₁ = O₁' ∧ O₂ = O₂' := by
  obtain ⟨a, b⟩ := prod_le_prod_iff.1 h.le
  obtain ⟨c, d⟩ := prod_le_prod_iff.1 h.ge
  exact ⟨le_antisymm a c, le_antisymm b d⟩

/-- A maximal order is the product of its projections. -/
theorem eq_prod_pr_of_isMaximalOrder {Λ : Subring (A × B)} (hΛ : IsMaximalOrder Λ) :
    Λ = (pr₁ Λ).prod (pr₂ Λ) :=
  (hΛ.2 _ (isOrder_prod (isOrder_pr₁ hΛ.1) (isOrder_pr₂ hΛ.1)) (le_prod_pr Λ)).symm

theorem isMaximalOrder_pr₁ {Λ : Subring (A × B)} (hΛ : IsMaximalOrder Λ) :
    IsMaximalOrder (pr₁ Λ) := by
  refine ⟨isOrder_pr₁ hΛ.1, fun O' hO' hle => ?_⟩
  have hP := hΛ.2 (O'.prod (pr₂ Λ)) (isOrder_prod hO' (isOrder_pr₂ hΛ.1))
    ((le_prod_pr Λ).trans (prod_le_prod_iff.2 ⟨hle, le_rfl⟩))
  rw [eq_prod_pr_of_isMaximalOrder hΛ] at hP
  exact (prod_inj hP).1

theorem isMaximalOrder_pr₂ {Λ : Subring (A × B)} (hΛ : IsMaximalOrder Λ) :
    IsMaximalOrder (pr₂ Λ) := by
  refine ⟨isOrder_pr₂ hΛ.1, fun O' hO' hle => ?_⟩
  have hP := hΛ.2 ((pr₁ Λ).prod O') (isOrder_prod (isOrder_pr₁ hΛ.1) hO')
    ((le_prod_pr Λ).trans (prod_le_prod_iff.2 ⟨le_rfl, hle⟩))
  rw [eq_prod_pr_of_isMaximalOrder hΛ] at hP
  exact (prod_inj hP).2

theorem isMaximalOrder_prod {O₁ : Subring A} {O₂ : Subring B} (h₁ : IsMaximalOrder O₁)
    (h₂ : IsMaximalOrder O₂) : IsMaximalOrder (O₁.prod O₂) := by
  refine ⟨isOrder_prod h₁.1 h₂.1, fun O' hO' hle => ?_⟩
  have hle₁ : O₁ ≤ pr₁ O' := fun x hx =>
    ⟨(x, 0), hle (Subring.mem_prod.2 ⟨hx, O₂.zero_mem⟩), rfl⟩
  have hle₂ : O₂ ≤ pr₂ O' := fun y hy =>
    ⟨(0, y), hle (Subring.mem_prod.2 ⟨O₁.zero_mem, hy⟩), rfl⟩
  have e₁ := h₁.2 _ (isOrder_pr₁ hO') hle₁
  have e₂ := h₂.2 _ (isOrder_pr₂ hO') hle₂
  refine le_antisymm ?_ hle
  have := le_prod_pr O'
  rwa [e₁, e₂] at this

/-- **Maximal orders of a product** (Reiner Thm 10.5 as used at tex L2638): `Λ ⊆ A × B` is a
maximal order iff it is `Λ₁ × Λ₂` for maximal orders `Λ₁` of `A`, `Λ₂` of `B`. -/
theorem isMaximalOrder_iff_prod {Λ : Subring (A × B)} :
    IsMaximalOrder Λ ↔ ∃ (Λ₁ : Subring A) (Λ₂ : Subring B),
      IsMaximalOrder Λ₁ ∧ IsMaximalOrder Λ₂ ∧ Λ = Λ₁.prod Λ₂ := by
  constructor
  · intro h
    exact ⟨_, _, isMaximalOrder_pr₁ h, isMaximalOrder_pr₂ h, eq_prod_pr_of_isMaximalOrder h⟩
  · rintro ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩
    exact isMaximalOrder_prod h₁ h₂

end Product

/-! ### Conjugacy -/

/-- All maximal orders of `A` are conjugate by units of `A`. -/
def MaxOrdersConj (A : Type*) [Ring A] [Algebra ℚ A] : Prop :=
  ∀ Λ₁ Λ₂ : Subring A, IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
    ∃ u : Aˣ, Λ₂ = Λ₁.map (innerAut u : A →+* A)

section Conj

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem map_innerAut_prod (u₁ : Aˣ) (u₂ : Bˣ) (O₁ : Subring A) (O₂ : Subring B) :
    (O₁.prod O₂).map (innerAut (prodUnit u₁ u₂) : A × B →+* A × B) =
      (O₁.map (innerAut u₁ : A →+* A)).prod (O₂.map (innerAut u₂ : B →+* B)) := by
  ext z
  rw [mem_map_innerAut, Subring.mem_prod, Subring.mem_prod, mem_map_innerAut, mem_map_innerAut]
  rfl

theorem maxOrdersConj_prod (hA : MaxOrdersConj A) (hB : MaxOrdersConj B) :
    MaxOrdersConj (A × B) := by
  intro Λ Λ' h h'
  obtain ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩ := isMaximalOrder_iff_prod.1 h
  obtain ⟨Λ₁', Λ₂', h₁', h₂', rfl⟩ := isMaximalOrder_iff_prod.1 h'
  obtain ⟨u₁, rfl⟩ := hA _ _ h₁ h₁'
  obtain ⟨u₂, rfl⟩ := hB _ _ h₂ h₂'
  exact ⟨prodUnit u₁ u₂, (map_innerAut_prod u₁ u₂ Λ₁ Λ₂).symm⟩

theorem maxOrdersConj_of_algEquiv (e : A ≃ₐ[ℚ] B) (hB : MaxOrdersConj B) : MaxOrdersConj A := by
  intro Λ₁ Λ₂ h₁ h₂
  obtain ⟨v, hv⟩ := hB _ _ (isMaximalOrder_map e h₁) (isMaximalOrder_map e h₂)
  let u : Aˣ := Units.map (e.symm : B →* A) v
  refine ⟨u, Subring.ext fun x => ?_⟩
  have hu : e (↑u⁻¹ * x * ↑u) = ↑v⁻¹ * e x * ↑v := by
    simp [u, map_mul]
  rw [mem_map_innerAut, ← mem_map_algEquiv e Λ₁, ← mem_map_algEquiv e Λ₂, hv,
    mem_map_innerAut, hu]

end Conj

theorem maxOrdersConj_matrix (N : ℕ) : MaxOrdersConj (MQ N) :=
  fun _ _ h₁ h₂ => maximalOrders_conj_of_algEquiv AlgEquiv.refl h₁ h₂

theorem maxOrdersConj_matrix_prod (N : ℕ) : MaxOrdersConj (MQ N × MQ N) :=
  maxOrdersConj_prod (maxOrdersConj_matrix N) (maxOrdersConj_matrix N)

/-! ### Clifford -/

section Clifford

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

/-- **`prop:maximal-orders-unique` (1), `C ≅ M_N(ℚ) × M_N(ℚ)`** (tex L2617; proof L2637-2639,
L2670-2673): all maximal orders of `C = Clf q` are conjugate by a unit of `C`. -/
theorem maximal_orders_unique_prod {N : ℕ} (e : Clf q ≃ₐ[ℚ] MQ N × MQ N)
    {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ := by
  obtain ⟨u, hu⟩ := maxOrdersConj_of_algEquiv e (maxOrdersConj_matrix_prod N) _ _ h₁ h₂
  exact ⟨u, by rw [hu, Subring.coe_map]; rfl⟩

variable {q} {r : ℕ} {b : Module.Basis (Fin r) ℚ W}

/-- **`prop:maximal-orders-unique` (1), `r` odd, `δ = s²`, `C₊` split** (tex L2617): with
`C ≅ C₊ × C₊` (tex L2637, `CSA2.nonempty_equiv_prod`) and `C₊ ≅ M_N(ℚ)`, all maximal orders of
`C` are conjugate. Divergence: the hypothesis `C₊ ≃ₐ[ℚ] M_N(ℚ)` is added. -/
theorem maximal_orders_unique_odd_square (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) {s : ℚ} (hs : Jscalar q b = s ^ 2) {N : ℕ}
    (ePlus : CliffordAlgebra.even (-q) ≃ₐ[ℚ] MQ N)
    {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ := by
  obtain ⟨k, rfl⟩ := hr
  obtain ⟨φ⟩ := nonempty_equiv_prod two_ne_zero hb hnd (even_two_mul k) hs
  exact maximal_orders_unique_prod q (φ.trans (AlgEquiv.prodCongr ePlus ePlus)) h₁ h₂

end Clifford

end CliffAuto.Orders.MaximalOrdersProduct

