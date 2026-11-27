import Mathlib
import CliffAuto.Orders.Basic
import CliffAuto.Orders.MaximalOrdersInner

/-!
# `prop:maximal-orders-unique`, proof of part (3): ring isomorphisms of orders extend to `C`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2704). The proof of part (3)
opens (L2688):

> A ring isomorphism between maximal orders extends to a `ℚ`-algebra automorphism of `C`,
> which preserves `K`.

and concludes (L2690):

> So two maximal orders `Λ₁, Λ₂` are isomorphic if and only if `Λ₂` is conjugate to `Λ₁` or to
> `α(Λ₁)`.

This file proves the extension step, which `MaximalOrdersInner` left open, and combines it with
`MaximalOrdersInner.exists_ringAut_image_iff_even` / `exists_ringAut_image_iff_odd`.

* `exists_algEquiv_extending` / `extendOrderIso`: for `ℚ`-algebras `A`, `B` and orders
  `O ⊆ A`, `O' ⊆ B` (`IsOrder`: a subring that is a finitely generated `ℤ`-module and generates
  the algebra over `ℚ`), every ring isomorphism `O ≃+* O'` extends to a `ℚ`-algebra isomorphism
  `A ≃ₐ[ℚ] B`.
* `ringHom_eq_of_eqOn_order`: the extension is unique, even among ring homomorphisms `A →+* B`
  (a ring homomorphism between `ℚ`-algebras is `ℚ`-linear).
* `existsUnique_algEquiv_extending`: existence and uniqueness together.
* `nonempty_ringEquiv_iff_even` (`r` even) and `nonempty_ringEquiv_iff_odd` (`r` odd, `δ` not a
  square): for orders `Λ₁, Λ₂` of `C = Clf q`, `Λ₁ ≃+* Λ₂` iff `Λ₂ = u Λ₁ u⁻¹`, resp. iff
  `Λ₂ = u Λ₁ u⁻¹` or `Λ₂ = u α(Λ₁) u⁻¹`, for a unit `u` of `C`.

## Divergences

* The proof uses a `ℤ`-basis of `O` (which is a `ℚ`-basis of `A`, `Orders.basisQ`) instead of the
  tex's implicit "every `c ∈ C` is `λ/n`"; the two are equivalent. `A` need not be assumed
  finite-dimensional: `IsOrder` already forces it.
* Part (b) is stated for orders, not only maximal orders: maximality is not used. Maximal orders
  are orders (`IsMaximalOrder.1`), so the tex sentence is the special case.
* "preserves `K`" is not restated here; it is `MaximalOrdersUnique.ringAut_fixes_centre_or_
  involute_comp`, used inside `MaximalOrdersInner`.
* Hypotheses of part (b) are exactly those of `MaximalOrdersInner`: `C = Clf q =
  CliffordAlgebra (-q)`, `b` an orthogonal basis (`IsOrthoBasis q b`), nondegenerate as
  `∀ j, q (b j) ≠ 0`, `δ = Jscalar q b`, `α = CliffordAlgebra.involute`; `r > 3` is not used.
  The case `r` odd, `δ` a square (`C ≅ C₊ × C₊`) is not treated, as in `MaximalOrdersInner`.
* Conjugation is `innerAut u x = u x u⁻¹`; "conjugate" is read as equality of the images as
  subsets of `C`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-13, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.OrderIsoExtends

open CliffAuto.Orders Module

universe u

section Extension

variable {A B : Type u} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

/-- The `ℚ`-linear map `A → B` sending a `ℤ`-basis `b` of `O` to `e (b i)`, viewed in `B`. -/
noncomputable def extLin {O : Subring A} {O' : Subring B} (hO : IsOrder O) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) (e : O →+* O') : A →ₗ[ℚ] B :=
  (basisQ hO b).constr ℚ fun i => (e (b i) : B)

theorem extLin_apply_mem {O : Subring A} {O' : Subring B} (hO : IsOrder O) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) (e : O →+* O') (x : O) :
    extLin hO b e x = e x := by
  have hx : (x : A) = ∑ i, ((b.repr x i : ℤ) : ℚ) • (b i : A) := coe_eq_sum b x x.2
  have hex : (e x : B) = ∑ i, ((b.repr x i : ℤ) : ℚ) • (e (b i) : B) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [map_sum, Int.cast_smul_eq_zsmul]
  rw [hx, hex, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  rw [extLin, ← basisQ_apply hO b i, Basis.constr_basis]

/-- The ring homomorphism `A →+* B` extending a ring homomorphism `O →+* O'` of orders (only
the source needs to be an order here). -/
noncomputable def extAlgHom {O : Subring A} {O' : Subring B} (hO : IsOrder O) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) (e : O →+* O') : A →ₐ[ℚ] B :=
  AlgHom.ofLinearMap (extLin hO b e)
    (by simpa using extLin_apply_mem hO b e 1)
    (by
      intro x y
      have h : (LinearMap.mul ℚ A).compr₂ (extLin hO b e) =
          (LinearMap.mul ℚ B).compl₁₂ (extLin hO b e) (extLin hO b e) := by
        refine (basisQ hO b).ext fun i => (basisQ hO b).ext fun j => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          basisQ_apply]
        have := extLin_apply_mem hO b e (b i * b j)
        rw [Subring.coe_mul] at this
        rw [this, extLin_apply_mem, extLin_apply_mem, map_mul, Subring.coe_mul]
      exact LinearMap.congr_fun₂ h x y)

theorem extAlgHom_apply_mem {O : Subring A} {O' : Subring B} (hO : IsOrder O) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) (e : O →+* O') (x : O) :
    extAlgHom hO b e x = e x :=
  extLin_apply_mem hO b e x

/-- **Uniqueness.** Two ring homomorphisms `A →+* B` agreeing on an order `O ⊆ A` are equal
(ring homomorphisms between `ℚ`-algebras are `ℚ`-linear, and a `ℤ`-basis of `O` is a `ℚ`-basis
of `A`). -/
theorem ringHom_eq_of_eqOn_order {O : Subring A} (hO : IsOrder O) (f g : A →+* B)
    (h : ∀ x ∈ O, f x = g x) : f = g := by
  obtain ⟨κ, _, _, ⟨b⟩⟩ := exists_basis hO
  have : f.toRatAlgHom.toLinearMap = g.toRatAlgHom.toLinearMap :=
    (basisQ hO b).ext fun i => by simpa [basisQ_apply] using h _ (b i).2
  ext x
  exact LinearMap.congr_fun this x

/-- **Proof of `prop:maximal-orders-unique` (3), L2688** (existence form): every ring
isomorphism `e : O ≃+* O'` between orders `O ⊆ A`, `O' ⊆ B` of `ℚ`-algebras extends to a
`ℚ`-algebra isomorphism `A ≃ₐ[ℚ] B`. -/
theorem exists_algEquiv_extending {O : Subring A} {O' : Subring B} (hO : IsOrder O)
    (hO' : IsOrder O') (e : O ≃+* O') : ∃ E : A ≃ₐ[ℚ] B, ∀ x : O, E x = e x := by
  obtain ⟨κ, _, _, ⟨b⟩⟩ := exists_basis hO
  obtain ⟨κ', _, _, ⟨b'⟩⟩ := exists_basis hO'
  let F := extAlgHom hO b e.toRingHom
  let G := extAlgHom hO' b' e.symm.toRingHom
  have hF : ∀ x : O, F x = e x := extAlgHom_apply_mem hO b e.toRingHom
  have hG : ∀ x : O', G x = e.symm x := extAlgHom_apply_mem hO' b' e.symm.toRingHom
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
  · apply AlgHom.toRingHom_injective
    refine ringHom_eq_of_eqOn_order hO' _ _ fun x hx => ?_
    change F (G x) = x
    rw [show G x = _ from hG ⟨x, hx⟩, hF]
    simp
  · apply AlgHom.toRingHom_injective
    refine ringHom_eq_of_eqOn_order hO _ _ fun x hx => ?_
    change G (F x) = x
    rw [show F x = _ from hF ⟨x, hx⟩, hG]
    simp

/-- The extension of a ring isomorphism of orders (L2688), chosen by
`exists_algEquiv_extending`; it is unique by `ringHom_eq_of_eqOn_order`. -/
noncomputable def extendOrderIso {O : Subring A} {O' : Subring B} (hO : IsOrder O)
    (hO' : IsOrder O') (e : O ≃+* O') : A ≃ₐ[ℚ] B :=
  (exists_algEquiv_extending hO hO' e).choose

theorem extendOrderIso_apply_mem {O : Subring A} {O' : Subring B} (hO : IsOrder O)
    (hO' : IsOrder O') (e : O ≃+* O') (x : O) : extendOrderIso hO hO' e x = e x :=
  (exists_algEquiv_extending hO hO' e).choose_spec x

/-- **Existence and uniqueness of the extension** (L2688). -/
theorem existsUnique_algEquiv_extending {O : Subring A} {O' : Subring B} (hO : IsOrder O)
    (hO' : IsOrder O') (e : O ≃+* O') : ∃! E : A ≃ₐ[ℚ] B, ∀ x : O, E x = e x := by
  refine ⟨extendOrderIso hO hO' e, extendOrderIso_apply_mem hO hO' e, fun E hE => ?_⟩
  have := ringHom_eq_of_eqOn_order hO (E : A →+* B) (extendOrderIso hO hO' e : A →+* B)
    fun x hx => by
      change E x = extendOrderIso hO hO' e x
      rw [hE ⟨x, hx⟩, extendOrderIso_apply_mem hO hO' e ⟨x, hx⟩]
  ext x
  exact RingHom.congr_fun this x

/-- An isomorphism of orders `Λ₁ ≃+* Λ₂` in `A` is induced by a ring automorphism of `A`:
`Λ₂ = E(Λ₁)`. Conversely a ring automorphism `E` of `A` restricts to `Λ₁ ≃+* E(Λ₁)`. -/
theorem nonempty_ringEquiv_iff_exists_ringAut {Λ₁ Λ₂ : Subring A} (h₁ : IsOrder Λ₁)
    (h₂ : IsOrder Λ₂) :
    Nonempty (Λ₁ ≃+* Λ₂) ↔ ∃ E : A ≃+* A, E '' (Λ₁ : Set A) = Λ₂ := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(extendOrderIso h₁ h₂ e).toRingEquiv, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change extendOrderIso h₁ h₂ e x ∈ Λ₂
      rw [extendOrderIso_apply_mem h₁ h₂ e ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).2
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, ?_⟩
      change extendOrderIso h₁ h₂ e (e.symm ⟨y, hy⟩ : Λ₁) = y
      rw [extendOrderIso_apply_mem h₁ h₂ e, RingEquiv.apply_symm_apply]
  · rintro ⟨E, hE⟩
    have hmap : Λ₁.map (E : A →+* A) = Λ₂ := by
      apply SetLike.coe_injective
      rw [Subring.coe_map]
      exact hE
    exact ⟨RingEquiv.trans (Λ₁.equivMapOfInjective (E : A →+* A) E.injective)
      (RingEquiv.subringCongr hmap)⟩

end Extension

/-! ### The Clifford case (part (b)) -/

section Clifford

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.Orders.MaximalOrdersUnique CliffAuto.Orders.MaximalOrdersInner

variable {W : Type u} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

/-- **`prop:maximal-orders-unique` (3), L2688-2690, `r` even**: two orders `Λ₁, Λ₂` of
`C = Clf q` (in particular two maximal orders) are isomorphic as rings iff `Λ₂ = u Λ₁ u⁻¹` for a
unit `u` of `C`. Hypotheses as in `MaximalOrdersInner.exists_ringAut_image_iff_even`. -/
theorem nonempty_ringEquiv_iff_even (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Even r) {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsOrder Λ₁) (h₂ : IsOrder Λ₂) :
    Nonempty (Λ₁ ≃+* Λ₂) ↔ ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ := by
  rw [nonempty_ringEquiv_iff_exists_ringAut h₁ h₂]
  exact exists_ringAut_image_iff_even hb hnd hr _ _

/-- **`prop:maximal-orders-unique` (3), L2688-2690, `r` odd, `δ` not a square**: two orders
`Λ₁, Λ₂` of `C = Clf q` (in particular two maximal orders) are isomorphic as rings iff `Λ₂` is
conjugate to `Λ₁` or to `α(Λ₁)`, `α = CliffordAlgebra.involute`. Hypotheses as in
`MaximalOrdersInner.exists_ringAut_image_iff_odd`. -/
theorem nonempty_ringEquiv_iff_odd (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) {Λ₁ Λ₂ : Subring (Clf q)}
    (h₁ : IsOrder Λ₁) (h₂ : IsOrder Λ₂) :
    Nonempty (Λ₁ ≃+* Λ₂) ↔
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ ∨
        innerAut u '' (alpha '' (Λ₁ : Set (Clf q))) = Λ₂ := by
  rw [nonempty_ringEquiv_iff_exists_ringAut h₁ h₂]
  exact exists_ringAut_image_iff_odd hb hnd hr hδ _ _

end Clifford

end CliffAuto.Orders.OrderIsoExtends
