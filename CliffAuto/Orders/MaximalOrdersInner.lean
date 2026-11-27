import Mathlib
import TauCeti.Algebra.CentralSimple.SkolemNoether
import CliffAuto.Orders.MaximalOrdersUnique

/-!
# `prop:maximal-orders-unique`, part (3): automorphisms of `C` are inner (PARTIAL)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2704). Row stays PARTIAL.

The proof of part (3) opens (L2688-2690):

> A ring isomorphism between maximal orders extends to a `ℚ`-algebra automorphism of `C`,
> which preserves `K`. If it fixes `K` pointwise it is inner by the Skolem--Noether theorem
> [Reiner, Theorem 7.21], and otherwise its composite with the parity involution is inner.
> [...] So two maximal orders `Λ₁, Λ₂` are isomorphic if and only if `Λ₂` is conjugate to `Λ₁`
> or to `α(Λ₁)`.

`MaximalOrdersUnique.ringAut_fixes_centre_or_involute_comp` already proves "preserves `K`, fixes
it pointwise or `α ∘ e` does". This file adds the Skolem-Noether step, using Tau Ceti's
`TauCeti.skolemNoether` / `TauCeti.exists_unit_conj_of_algEquiv`
(`TauCeti/Algebra/CentralSimple/SkolemNoether.lean`, built here for this purpose), and the
resulting statement about images of subsets (in particular of maximal orders):

* `inner_of_fixes_center`: in a finite-dimensional simple algebra over a field `F` whose centre
  is a field, a ring automorphism fixing the centre pointwise is inner (Skolem-Noether over the
  centre).
* `ringAut_inner_of_isCentral`: in a central simple `ℚ`-algebra every ring automorphism is inner.
* `ringAut_inner_even` (`r` even, `C` central simple over `ℚ`): every ring automorphism of `C`
  is `x ↦ u x u⁻¹`.
* `ringAut_inner_or_involute_inner` (`r` odd, `δ` not a square): every ring automorphism `e`
  of `C` is inner, or `α ∘ e` is inner.
* `exists_ringAut_image_iff_even` / `exists_ringAut_image_iff_odd`: for any subsets `Λ₁, Λ₂` of
  `C` (e.g. maximal orders), `Λ₂ = e(Λ₁)` for some ring automorphism `e` of `C` iff
  `Λ₂ = u Λ₁ u⁻¹` (`r` even), resp. iff `Λ₂ = u Λ₁ u⁻¹` or `Λ₂ = u α(Λ₁) u⁻¹` (`r` odd, `δ` not a
  square), for a unit `u` of `C`. This is the sentence "two maximal orders are isomorphic iff
  `Λ₂` is conjugate to `Λ₁` or to `α(Λ₁)`" (L2690), with "isomorphic" read as "isomorphic
  through an automorphism of `C`".

## What remains of part (3) and of the proposition

* The extension step (L2688): a ring isomorphism `Λ₁ ≃+* Λ₂` of orders extends to an
  automorphism of `C = ℚ ⊗ Λᵢ`. Not formalized; hence "isomorphic" above means "via an
  automorphism of `C`".
* Everything that needs Reiner's ideal theory (normal ideals, reduced norms of ideals, Eichler's
  theorem, the invariant `d(Λ₁, Λ₂)`, `Nrd(α M) = σ(Nrd M)`, the choice of `Λ` with `c = 0`), and
  so the bijection of part (2) and the count of part (3); see `MaximalOrdersUnique`.

## Divergences

* Conventions as in `MaximalOrdersUnique`: `C = Clf q = CliffordAlgebra (-q)`, `q` with an
  orthogonal basis `b`, nondegenerate means `∀ j, q (b j) ≠ 0`, `ω = Jelt q b`,
  `δ = Jscalar q b`, `α = CliffordAlgebra.involute`. The hypothesis `r > 3` is not used.
* The `r` odd, `δ` a square case (`C ≅ C₊ × C₊`) is not treated: there an automorphism may swap
  the two factors.
* Statements are about arbitrary subsets `Λ ⊆ C`; maximality is not used.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-13, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersInner

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.Orders.MaximalOrdersUnique

/-! ### Inner automorphisms -/

section Inner

variable {A : Type*} [Ring A]

/-- The inner automorphism `x ↦ u x u⁻¹`. -/
def innerAut (u : Aˣ) : A ≃+* A where
  toFun x := u * x * ↑u⁻¹
  invFun x := ↑u⁻¹ * x * u
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

@[simp] theorem innerAut_apply (u : Aˣ) (x : A) : innerAut u x = u * x * ↑u⁻¹ := rfl

end Inner

/-! ### Skolem-Noether over the centre -/

section SkolemNoether

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSimpleRing A]

/-- **Skolem-Noether over the centre.** In a finite-dimensional simple `F`-algebra `A` whose
centre `Z(A)` is a field, a ring automorphism fixing `Z(A)` pointwise is inner. (Proof of
`prop:maximal-orders-unique` (3), L2689, `Reiner Theorem 7.21` applied over `K = Z(C)`.) -/
theorem inner_of_fixes_center (hfield : IsField (Subalgebra.center F A)) (e : A ≃+* A)
    (he : ∀ z ∈ Subalgebra.center F A, e z = z) :
    ∃ u : Aˣ, ∀ x : A, e x = u * x * ↑u⁻¹ := by
  set Z := Subalgebra.center F A
  let _ : Field Z := hfield.toField
  let _ : Algebra Z A := RingHom.toAlgebra' Z.val.toRingHom
    (fun z x => (Subalgebra.mem_center_iff.mp z.2 x).symm)
  have : IsScalarTower F Z A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsCentral Z A := by
    refine ⟨fun x hx => ?_⟩
    have hxF : x ∈ Z := by
      rw [Subalgebra.mem_center_iff] at hx ⊢
      exact hx
    exact ⟨⟨x, hxF⟩, rfl⟩
  let eZ : A ≃ₐ[Z] A := { e with commutes' := fun z => he z z.2 }
  exact @TauCeti.exists_unit_conj_of_algEquiv Z A _ _ _ _ _
    (Module.Finite.of_restrictScalars_finite F Z A) eZ

/-- **Central simple `ℚ`-algebras**: every ring automorphism is inner (Skolem-Noether over `ℚ`;
a ring automorphism of a `ℚ`-algebra is `ℚ`-linear). -/
theorem ringAut_inner_of_isCentral {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    [IsSimpleRing A] [Algebra.IsCentral ℚ A] (e : A ≃+* A) :
    ∃ u : Aˣ, ∀ x : A, e x = u * x * ↑u⁻¹ :=
  TauCeti.exists_unit_conj_of_algEquiv ℚ (toRatAlgEquiv e)

end SkolemNoether

/-! ### The rational Clifford algebra -/

section Clifford

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

theorem finiteDimensional_clf (b : Module.Basis (Fin r) ℚ W) : FiniteDimensional ℚ (Clf q) :=
  Module.Finite.of_basis (clfBasis q b)

/-- **`r` even** (`prop:maximal-orders-unique`, proof L2633 and L2688-2689): `C` is central
simple over `ℚ`, so every ring automorphism of `C` is inner. -/
theorem ringAut_inner_even (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Even r)
    (e : Clf q ≃+* Clf q) : ∃ u : (Clf q)ˣ, ∀ x, e x = u * x * ↑u⁻¹ := by
  have := finiteDimensional_clf (q := q) b
  have := isCentral_of_even two_ne_zero hb hnd hr
  have := isSimpleRing_of_even two_ne_zero hb hnd hr
  exact ringAut_inner_of_isCentral e

/-- **Proof of part (3), first sentences** (`prop:maximal-orders-unique`, L2688-2689): for `r`
odd and `δ` not a square, every ring automorphism `e` of `C` is inner, or its composite
`α ∘ e` with the parity involution `α = CliffordAlgebra.involute` is inner. -/
theorem ringAut_inner_or_involute_inner (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) (e : Clf q ≃+* Clf q) :
    ∃ u : (Clf q)ˣ, (∀ x, e x = u * x * ↑u⁻¹) ∨ (∀ x, involute (e x) = u * x * ↑u⁻¹) := by
  have := finiteDimensional_clf (q := q) b
  have := isSimpleRing_of_odd two_ne_zero hb hnd hr hδ
  have hfield := isField_center_of_odd two_ne_zero hb hnd hr hδ
  rcases ringAut_fixes_centre_or_involute_comp hb hnd hr hδ e with h | h
  · obtain ⟨u, hu⟩ := inner_of_fixes_center hfield e h
    exact ⟨u, Or.inl hu⟩
  · let f : Clf q ≃+* Clf q := e.trans (involuteEquiv : Clf q ≃ₐ[ℚ] Clf q).toRingEquiv
    obtain ⟨u, hu⟩ := inner_of_fixes_center hfield f h
    exact ⟨u, Or.inr hu⟩

/-- The parity involution as a ring automorphism. -/
def alpha : Clf q ≃+* Clf q := (involuteEquiv : Clf q ≃ₐ[ℚ] Clf q).toRingEquiv

@[simp] theorem alpha_apply (x : Clf q) : alpha x = involute x := rfl

/-- **`r` even**: for subsets `Λ₁, Λ₂ ⊆ C` (for instance maximal orders), `Λ₂` is the image of
`Λ₁` under a ring automorphism of `C` iff `Λ₂ = u Λ₁ u⁻¹` for a unit `u`. (With `r` even this is
the remark at L557 that isomorphic maximal orders are conjugate, modulo the extension step.) -/
theorem exists_ringAut_image_iff_even (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Even r) (Λ₁ Λ₂ : Set (Clf q)) :
    (∃ e : Clf q ≃+* Clf q, e '' Λ₁ = Λ₂) ↔ ∃ u : (Clf q)ˣ, innerAut u '' Λ₁ = Λ₂ := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨u, hu⟩ := ringAut_inner_even hb hnd hr e
    refine ⟨u, Set.image_congr fun x _ => (hu x).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨innerAut u, rfl⟩

/-- **Proof of part (3), L2690**: for `r` odd, `δ` not a square, and subsets `Λ₁, Λ₂ ⊆ C` (for
instance maximal orders), `Λ₂` is the image of `Λ₁` under a ring automorphism of `C` iff `Λ₂` is
conjugate to `Λ₁` or to `α(Λ₁)`. The paper's "isomorphic" is here "isomorphic through an
automorphism of `C`"; the extension of a ring isomorphism of orders to `C` is not formalized. -/
theorem exists_ringAut_image_iff_odd (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) (Λ₁ Λ₂ : Set (Clf q)) :
    (∃ e : Clf q ≃+* Clf q, e '' Λ₁ = Λ₂) ↔
      ∃ u : (Clf q)ˣ, innerAut u '' Λ₁ = Λ₂ ∨ innerAut u '' (alpha '' Λ₁) = Λ₂ := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨u, hu | hu⟩ := ringAut_inner_or_involute_inner hb hnd hr hδ e
    · exact ⟨u, Or.inl (Set.image_congr fun x _ => (hu x).symm)⟩
    · -- `e = α ∘ inn(u) = inn(α u) ∘ α`
      let v : (Clf q)ˣ := Units.map (alpha : Clf q ≃+* Clf q).toMonoidHom u
      refine ⟨v, Or.inr ?_⟩
      rw [Set.image_image]
      refine Set.image_congr fun x _ => ?_
      have h := congrArg involute (hu x)
      rw [involute_involute] at h
      rw [h]
      simp [v, alpha_apply, map_mul, Units.coe_map_inv]
  · rintro ⟨u, rfl | rfl⟩
    · exact ⟨innerAut u, rfl⟩
    · exact ⟨alpha.trans (innerAut u), by rw [Set.image_image]; rfl⟩

end Clifford

end CliffAuto.Orders.MaximalOrdersInner
