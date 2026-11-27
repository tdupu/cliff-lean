import Mathlib
import CliffAuto.Orders.OrderIsoExtends

/-!
# `prop:maximal-orders-unique`, part (3) mechanism when `r` is odd and `δ` is a square

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2708, proof of (3) L2687-2700).
NIGHT-QUEUE item 26. The row stays PARTIAL; nothing here proves the blocked part of the
proposition (the count of isomorphism classes, which needs Reiner's ideal theory).

## What the tex says about `r` odd, `δ` a square

Part (3) (L2624) is stated only "In the situation of (2)", i.e. `r` odd and `δ` NOT a square,
and its proof (L2688-2690) applies Skolem-Noether over the field `K = ℚ(ω)`. For `δ` a square
the tex only records `C ≅ C₊ × C₊` (L2637) and, in part (1) (L2617, proof L2670-2673), that all
maximal orders are conjugate (each factor `C₊` is central simple over `ℚ`). It says nothing about
automorphisms of `C` or isomorphism classes of maximal orders in this case; so this file covers
a case the tex does not state. (With part (1), every maximal order is conjugate to every other,
so in this case there is exactly one isomorphism class; that consequence is not formalized,
since part (1) is not.)

## Contents

1. Abstract (`section Product`), for finite-dimensional central simple `ℚ`-algebras `A`, `B`
   (Mathlib's `Algebra.IsCentral ℚ A` + `IsSimpleRing A`):
   * `central_idempotent_prod`: the central idempotents of `A × B` are `0, (1,0), (0,1), 1`.
   * `inner_of_fixes_idempotent`: a ring automorphism of `A × B` fixing `(1,0)` is conjugation by
     a unit `(u₁, u₂)` (Skolem-Noether on each factor, Tau Ceti
     `TauCeti.exists_unit_conj_of_algEquiv` via `MaximalOrdersInner.ringAut_inner_of_isCentral`).
   * `ringAut_prod_self`: every ring (equivalently `ℚ`-algebra) automorphism `f` of `A × A` is
     inner, or `Prod.swap ∘ f` is inner.
2. Clifford (`section Clifford`), `r` odd and `δ = s²`:
   * `ringAut_Jelt` (`r` odd, any `δ`): every ring automorphism sends `ω ↦ ±ω`.
   * `inner_of_fixes_Jelt_split`: an automorphism fixing `ω` is inner (transport through
     `CSA2.nonempty_equiv_prod : C ≃ₐ[ℚ] C₊ × C₊`; the image of `ω` is central and not a scalar,
     which forces the transported automorphism to fix `(1,0)`).
   * `ringAut_inner_or_involute_inner_split`: every ring automorphism `e` of `C` is inner, or
     `α ∘ e` is inner, `α = CliffordAlgebra.involute` (mirror of
     `MaximalOrdersInner.ringAut_inner_or_involute_inner`).
   * `involute_central_idempotent`: `α` sends `(1 + s⁻¹ω)/2` to `(1 - s⁻¹ω)/2`, so (`ω² = s²`) it
     swaps the two central idempotents `ε± = (1 ± ω/s)/2` of `C`; hence the alternative with
     `α` is the "swap" case of `ringAut_prod_self`.
3. Orders: `exists_ringAut_image_iff_split` and `nonempty_ringEquiv_iff_split` (mirrors of
   `exists_ringAut_image_iff_odd` and `OrderIsoExtends.nonempty_ringEquiv_iff_odd` without the
   non-square hypothesis), and `nonempty_ringEquiv_iff_odd'` (`r` odd, any `δ`): orders
   `Λ₁, Λ₂` of `C` are isomorphic as rings iff `Λ₂ = u Λ₁ u⁻¹` or `Λ₂ = u α(Λ₁) u⁻¹`.

## Divergences

* Conventions as in `MaximalOrdersInner`: `C = Clf q = CliffordAlgebra (-q)`, `b` an orthogonal
  basis (`IsOrthoBasis q b`), nondegenerate as `∀ j, q (b j) ≠ 0`, `ω = Jelt q b`,
  `δ = Jscalar q b`, "`δ` a square" as `Jscalar q b = s ^ 2`, `α = CliffordAlgebra.involute`.
  The hypothesis `r > 3` is not used. The tex's `C₊` is `CliffordAlgebra.even (-q)`.
* The `r` odd, `δ` square case is outside the tex statement of part (3) (see above): these
  results extend the proof's first sentences (L2688-2690) to that case; they do not prove any
  printed claim beyond what `MaximalOrdersInner`/`OrderIsoExtends` already cover.
* The abstract lemma is proved for `A × B` with possibly different factors where possible; the
  swap statement `ringAut_prod_self` needs `B = A`.
* Orders: as in `OrderIsoExtends`, stated for orders (`IsOrder`), maximality is not used;
  "conjugate" is equality of images as subsets of `C`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-13, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersSplitCentre

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.Orders CliffAuto.Orders.MaximalOrdersUnique CliffAuto.Orders.MaximalOrdersInner
open CliffAuto.Orders.OrderIsoExtends

universe u

/-! ### Automorphisms of a product of two central simple algebras -/

section Product

variable {A B : Type*} [Ring A] [Ring B]

section NoAlg

/-- The unit `(u₁, u₂)` of `A × B`. -/
def prodUnit (u₁ : Aˣ) (u₂ : Bˣ) : (A × B)ˣ where
  val := (u₁, u₂)
  inv := ((u₁⁻¹ : Aˣ), (u₂⁻¹ : Bˣ))
  val_inv := by simp [Prod.ext_iff]
  inv_val := by simp [Prod.ext_iff]

theorem idem_rat {a : ℚ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linear_combination h)

/-- A ring automorphism of `A × B` fixing the idempotent `(1, 0)` maps `A × 0` into itself. -/
theorem map_inl_of_fixes {f : A × B ≃+* A × B} (hf : f (1, 0) = (1, 0)) (a : A) :
    f (a, 0) = ((f (a, 0)).1, 0) := by
  have : f (a, 0) = f (a, 0) * (1, 0) := by
    rw [← hf, ← map_mul]; simp
  refine Prod.ext rfl ?_
  rw [this]; simp

theorem fixes_snd_of_fixes {f : A × B ≃+* A × B} (hf : f (1, 0) = (1, 0)) :
    f (0, 1) = (0, 1) := by
  have h : ((0, 1) : A × B) = 1 - (1, 0) := by simp [Prod.ext_iff]
  rw [h, map_sub, map_one, hf]

/-- A ring automorphism of `A × B` fixing `(1, 0)` maps `0 × B` into itself. -/
theorem map_inr_of_fixes {f : A × B ≃+* A × B} (hf : f (1, 0) = (1, 0)) (c : B) :
    f (0, c) = (0, (f (0, c)).2) := by
  have : f (0, c) = f (0, c) * (0, 1) := by
    rw [← fixes_snd_of_fixes hf, ← map_mul]; simp
  refine Prod.ext ?_ rfl
  rw [this]; simp

theorem symm_fixes {f : A × B ≃+* A × B} (hf : f (1, 0) = (1, 0)) : f.symm (1, 0) = (1, 0) := by
  rw [RingEquiv.symm_apply_eq, hf]

/-- The restriction to the first factor of an automorphism fixing `(1, 0)`. -/
def resFst (f : A × B ≃+* A × B) (hf : f (1, 0) = (1, 0)) : A ≃+* A where
  toFun a := (f (a, 0)).1
  invFun a := (f.symm (a, 0)).1
  left_inv a := by
    change (f.symm ((f (a, 0)).1, 0)).1 = a
    rw [← map_inl_of_fixes hf, RingEquiv.symm_apply_apply]
  right_inv a := by
    change (f ((f.symm (a, 0)).1, 0)).1 = a
    rw [← map_inl_of_fixes (symm_fixes hf), RingEquiv.apply_symm_apply]
  map_mul' a a' := by
    rw [show ((a * a', 0) : A × B) = (a, 0) * (a', 0) by simp, map_mul, Prod.fst_mul]
  map_add' a a' := by
    rw [show ((a + a', 0) : A × B) = (a, 0) + (a', 0) by simp, map_add, Prod.fst_add]

/-- The restriction to the second factor of an automorphism fixing `(1, 0)`. -/
def resSnd (f : A × B ≃+* A × B) (hf : f (1, 0) = (1, 0)) : B ≃+* B where
  toFun c := (f (0, c)).2
  invFun c := (f.symm (0, c)).2
  left_inv c := by
    change (f.symm (0, (f (0, c)).2)).2 = c
    rw [← map_inr_of_fixes hf, RingEquiv.symm_apply_apply]
  right_inv c := by
    change (f (0, (f.symm (0, c)).2)).2 = c
    rw [← map_inr_of_fixes (symm_fixes hf), RingEquiv.apply_symm_apply]
  map_mul' c c' := by
    rw [show ((0, c * c') : A × B) = (0, c) * (0, c') by simp, map_mul, Prod.snd_mul]
  map_add' c c' := by
    rw [show ((0, c + c') : A × B) = (0, c) + (0, c') by simp, map_add, Prod.snd_add]

theorem eq_resFst_resSnd {f : A × B ≃+* A × B} (hf : f (1, 0) = (1, 0)) (x : A × B) :
    f x = (resFst f hf x.1, resSnd f hf x.2) := by
  have hx : x = (x.1, 0) + (0, x.2) := by simp
  rw [hx, map_add, map_inl_of_fixes hf, map_inr_of_fixes hf]
  simp [resFst, resSnd]


end NoAlg

variable [Algebra ℚ A] [Algebra ℚ B]

/-- The centre of `A × B` projects into the centre of `A`. -/
theorem fst_mem_center {z : A × B} (hz : z ∈ Subalgebra.center ℚ (A × B)) :
    z.1 ∈ Subalgebra.center ℚ A := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro g
  simpa using congrArg Prod.fst (hz (g, 0))

/-- The centre of `A × B` projects into the centre of `B`. -/
theorem snd_mem_center {z : A × B} (hz : z ∈ Subalgebra.center ℚ (A × B)) :
    z.2 ∈ Subalgebra.center ℚ B := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro g
  simpa using congrArg Prod.snd (hz (0, g))

/-- For central `ℚ`-algebras `A`, `B`, the centre of `A × B` is `ℚ × ℚ`. -/
theorem exists_eq_of_mem_center [Algebra.IsCentral ℚ A] [Algebra.IsCentral ℚ B] {z : A × B}
    (hz : z ∈ Subalgebra.center ℚ (A × B)) :
    ∃ a c : ℚ, z = (algebraMap ℚ A a, algebraMap ℚ B c) := by
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).mp (fst_mem_center hz)
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff ℚ).mp (snd_mem_center hz)
  exact ⟨a, c, Prod.ext ha hc⟩

/-- **Central idempotents of `A × B`** for nonzero central `ℚ`-algebras `A`, `B`: they are
exactly `0`, `(1,0)`, `(0,1)` and `1`. -/
theorem central_idempotent_prod [Nontrivial A] [Nontrivial B] [Algebra.IsCentral ℚ A]
    [Algebra.IsCentral ℚ B] {z : A × B} (hz : z ∈ Subalgebra.center ℚ (A × B))
    (hidem : z * z = z) : z = 0 ∨ z = (1, 0) ∨ z = (0, 1) ∨ z = 1 := by
  obtain ⟨a, c, rfl⟩ := exists_eq_of_mem_center hz
  have ha : a * a = a := (algebraMap ℚ A).injective (by
    simpa [map_mul] using congrArg Prod.fst hidem)
  have hc : c * c = c := (algebraMap ℚ B).injective (by
    simpa [map_mul] using congrArg Prod.snd hidem)
  rcases idem_rat ha with rfl | rfl <;> rcases idem_rat hc with rfl | rfl <;> simp [Prod.ext_iff]

variable [FiniteDimensional ℚ A] [IsSimpleRing A] [Algebra.IsCentral ℚ A]
  [FiniteDimensional ℚ B] [IsSimpleRing B] [Algebra.IsCentral ℚ B]

/-- **Skolem-Noether for `A × B`.** For finite-dimensional central simple `ℚ`-algebras `A`, `B`,
a ring automorphism of `A × B` fixing the central idempotent `(1, 0)` (equivalently, fixing the
centre `ℚ × ℚ` pointwise) is conjugation by a unit `(u₁, u₂)`. -/
theorem inner_of_fixes_idempotent (f : A × B ≃+* A × B) (hf : f (1, 0) = (1, 0)) :
    ∃ U : (A × B)ˣ, ∀ x, f x = U * x * ↑U⁻¹ := by
  obtain ⟨u₁, h₁⟩ := ringAut_inner_of_isCentral (resFst f hf)
  obtain ⟨u₂, h₂⟩ := ringAut_inner_of_isCentral (resSnd f hf)
  refine ⟨prodUnit u₁ u₂, fun x => ?_⟩
  rw [eq_resFst_resSnd hf, h₁, h₂]
  rfl

omit [FiniteDimensional ℚ A] [IsSimpleRing A] [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- A ring automorphism of `A × B` fixing a central element `z` outside `ℚ` fixes `(1, 0)`. -/
theorem fixes_idempotent_of_fixes (f : A × B ≃+* A × B) {z : A × B}
    (hz : z ∈ Subalgebra.center ℚ (A × B)) (hzq : ∀ t : ℚ, z ≠ algebraMap ℚ (A × B) t)
    (hfz : f z = z) : f (1, 0) = (1, 0) := by
  obtain ⟨a, c, rfl⟩ := exists_eq_of_mem_center hz
  have hac : a - c ≠ 0 := by
    intro h
    apply hzq a
    rw [sub_eq_zero.mp h]; rfl
  have hrep : ((1, 0) : A × B) =
      algebraMap ℚ (A × B) (a - c)⁻¹ * ((algebraMap ℚ A a, algebraMap ℚ B c) -
        algebraMap ℚ (A × B) c) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.algebraMap_apply, Prod.fst_mul, Prod.fst_sub, ← map_sub, ← map_mul,
        inv_mul_cancel₀ hac, map_one]
    · simp
  have hcomm : ∀ t : ℚ, f (algebraMap ℚ (A × B) t) = algebraMap ℚ (A × B) t :=
    (toRatAlgEquiv f).commutes
  rw [hrep, map_mul, map_sub, hcomm, hcomm, hfz]

/-- **Automorphisms of `A × A`** (NIGHT-QUEUE item 26, part (1)). For a finite-dimensional central
simple `ℚ`-algebra `A`, every ring automorphism `f` of `A × A` (equivalently every `ℚ`-algebra
automorphism) either preserves the two central idempotents `(1,0)`, `(0,1)`, and is then
conjugation by a unit `U = (u₁, u₂)`, or swaps them, and is then the swap composed with such a
conjugation. -/
theorem ringAut_prod_self (f : A × A ≃+* A × A) :
    ∃ U : (A × A)ˣ, (∀ x, f x = U * x * ↑U⁻¹) ∨ (∀ x, (f x).swap = U * x * ↑U⁻¹) := by
  have hc : f (1, 0) ∈ Subalgebra.center ℚ (A × A) := by
    rw [Subalgebra.mem_center_iff]
    intro g
    obtain ⟨y, rfl⟩ := f.surjective g
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  have hi : f (1, 0) * f (1, 0) = f (1, 0) := by rw [← map_mul]; simp
  rcases central_idempotent_prod hc hi with h | h | h | h
  · exact absurd (f.injective (h.trans (map_zero f).symm)) (by simp [Prod.ext_iff])
  · obtain ⟨U, hU⟩ := inner_of_fixes_idempotent f h
    exact ⟨U, Or.inl hU⟩
  · let g : A × A ≃+* A × A := f.trans RingEquiv.prodComm
    have hg : g (1, 0) = (1, 0) := by
      simp only [g, RingEquiv.trans_apply, RingEquiv.coe_prodComm, h, Prod.swap_prod_mk]
    obtain ⟨U, hU⟩ := inner_of_fixes_idempotent g hg
    exact ⟨U, Or.inr fun x => by simpa [g] using hU x⟩
  · exact absurd (f.injective (h.trans (map_one f).symm)) (by simp [Prod.ext_iff])

end Product

/-! ### The Clifford algebra with split centre -/

section Clifford

variable {W : Type u} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

/-- `ω = Jelt q b` is not a rational scalar (`r > 0`). -/
theorem Jelt_ne_algebraMap (hb : IsOrthoBasis q b) (hr : 0 < r) (t : ℚ) :
    Jelt q b ≠ algebraMap ℚ (Clf q) t := by
  intro h
  have h1 := (repr_add_smul_Jelt hb hr 0 1).2
  have h2 := (repr_add_smul_Jelt hb hr t 0).2
  simp only [map_zero, zero_add, one_smul, zero_smul, add_zero] at h1 h2
  rw [h, h2] at h1
  exact zero_ne_one h1

/-- Central elements of `C` (`r` odd) are `a + c ω`. -/
theorem eq_add_smul_of_mem_center (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    {x : Clf q} (hx : x ∈ Subalgebra.center ℚ (Clf q)) :
    ∃ a c : ℚ, x = algebraMap ℚ (Clf q) a + c • Jelt q b := by
  have hfix := (mem_center_iff_fixed hb hnd x).mp hx
  exact ⟨_, _, eq_add_smul_Jelt hb hr.pos (fun S h1 h2' =>
    repr_eq_zero_of_fixed two_ne_zero hb hfix (Finset.nonempty_iff_ne_empty.mpr h1) (Or.inl h2'))⟩

/-- For `r` odd, every ring automorphism of `C` sends `ω` to `±ω` (no hypothesis on `δ`: the
other square roots `±s` of `δ = s²` in `Z(C) = ℚ[ω]` are scalars, and `ω` is not). -/
theorem ringAut_Jelt (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    (e : Clf q ≃+* Clf q) : e (Jelt q b) = Jelt q b ∨ e (Jelt q b) = -Jelt q b := by
  set ω := Jelt q b
  set δ := Jscalar q b
  have hcen := center_eq_adjoin_Jelt (K := ℚ) two_ne_zero hb hnd hr
  have hωc : ω ∈ Subalgebra.center ℚ (Clf q) := hcen ▸ Algebra.subset_adjoin rfl
  have heωc : e ω ∈ Subalgebra.center ℚ (Clf q) := by
    rw [Subalgebra.mem_center_iff] at hωc ⊢
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hωc]
  have hsq : ω * ω = algebraMap ℚ (Clf q) δ := Jelt_mul_Jelt hb
  have hδ0 : δ ≠ 0 := Jscalar_ne_zero hnd
  have hcomm : ∀ t : ℚ, e (algebraMap ℚ (Clf q) t) = algebraMap ℚ (Clf q) t :=
    (toRatAlgEquiv e).commutes
  have heq : e ω * e ω = algebraMap ℚ (Clf q) δ := by rw [← map_mul, hsq, hcomm]
  obtain ⟨a, c, hac⟩ := eq_add_smul_of_mem_center hb hnd hr heωc
  -- compute `(a + c ω)² = (a² + c² δ) + 2 a c ω`
  have hexp : e ω * e ω = algebraMap ℚ (Clf q) (a * a + c * c * δ) + (2 * a * c) • ω := by
    rw [hac]
    have hsq' : ω * ω = δ • (1 : Clf q) := by rw [hsq, Algebra.algebraMap_eq_smul_one]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, one_mul,
      mul_one, smul_mul_assoc, mul_smul_comm, hsq', show Jelt q b = ω from rfl]
    module
  rw [heq] at hexp
  have hn := repr_add_smul_Jelt hb hr.pos (a * a + c * c * δ) (2 * a * c)
  rw [← hexp] at hn
  have hδ' := repr_add_smul_Jelt hb hr.pos δ 0
  simp only [zero_smul, add_zero] at hδ'
  rw [hδ'.1] at hn
  rw [hδ'.2] at hn
  obtain ⟨h0, h1⟩ := hn
  -- `c ≠ 0`, since otherwise `ω` would be a scalar
  have hc : c ≠ 0 := by
    rintro rfl
    apply Jelt_ne_algebraMap hb hr.pos a
    apply e.injective
    rw [hcomm, hac]; simp
  have ha : a = 0 := by
    have : (2 * c) * a = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hc)
  subst ha
  have hc2 : (c - 1) * (c + 1) = 0 := by
    have : (c * c - 1) * δ = 0 := by linear_combination -h0
    have := (mul_eq_zero.mp this).resolve_right hδ0
    linear_combination this
  rcases mul_eq_zero.mp hc2 with h | h
  · left; rw [hac, show c = 1 by linear_combination h]; simp; rfl
  · right; rw [hac, show c = -1 by linear_combination h]; simp; rfl

/-- **`r` odd, `δ = s²`: automorphisms fixing `ω` are inner.** Via `C ≅ C₊ × C₊`
(`CSA2.nonempty_equiv_prod`) and `inner_of_fixes_idempotent`. -/
theorem inner_of_fixes_Jelt_split (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    {s : ℚ} (hs : Jscalar q b = s ^ 2) (e : Clf q ≃+* Clf q) (he : e (Jelt q b) = Jelt q b) :
    ∃ u : (Clf q)ˣ, ∀ x, e x = u * x * ↑u⁻¹ := by
  obtain ⟨k, rfl⟩ := hr
  have hm : Even (2 * k) := even_two_mul k
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  have : IsSimpleRing (CliffordAlgebra.even (-q)) :=
    isSimpleRing_even_of_odd two_ne_zero hb hnd hm
  have : Algebra.IsCentral ℚ (CliffordAlgebra.even (-q)) :=
    isCentral_even_of_odd two_ne_zero hb hnd ⟨k, rfl⟩
  obtain ⟨φ⟩ := nonempty_equiv_prod two_ne_zero hb hnd hm hs
  set ω := Jelt q b
  let f := (φ.symm.toRingEquiv.trans e).trans φ.toRingEquiv
  have hf : ∀ y, f y = φ (e (φ.symm y)) := fun _ => rfl
  have hcen := center_eq_adjoin_Jelt (K := ℚ) two_ne_zero hb hnd ⟨k, rfl⟩
  have hωc : ω ∈ Subalgebra.center ℚ (Clf q) := hcen ▸ Algebra.subset_adjoin rfl
  have hφc : φ ω ∈ Subalgebra.center ℚ _ := by
    rw [Subalgebra.mem_center_iff] at hωc ⊢
    intro y
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [← map_mul, ← map_mul, hωc]
  have hφq : ∀ t : ℚ, φ ω ≠ algebraMap ℚ _ t := by
    intro t h
    apply Jelt_ne_algebraMap hb (Nat.succ_pos _) t
    apply φ.injective
    rw [h, AlgEquiv.commutes]
  have hfω : f (φ ω) = φ ω := by rw [hf, AlgEquiv.symm_apply_apply, he]
  obtain ⟨U, hU⟩ := inner_of_fixes_idempotent f (fixes_idempotent_of_fixes f hφc hφq hfω)
  refine ⟨Units.map φ.symm.toRingEquiv.toMonoidHom U, fun x => ?_⟩
  have := congrArg φ.symm (hU (φ x))
  rw [hf, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this
  rw [this, Units.coe_map, Units.coe_map_inv]
  simp [map_mul]

/-- **`r` odd, `δ = s²`** (NIGHT-QUEUE item 26, part (2); extends `prop:maximal-orders-unique`,
proof of (3), L2688-2689, to a case outside the printed statement, see the module doc): every ring automorphism `e` of
`C = Clf q` is inner, or its composite `α ∘ e` with the parity involution `α = involute` is
inner. Same shape as `MaximalOrdersInner.ringAut_inner_or_involute_inner` (`δ` not a square). -/
theorem ringAut_inner_or_involute_inner_split (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) {s : ℚ} (hs : Jscalar q b = s ^ 2) (e : Clf q ≃+* Clf q) :
    ∃ u : (Clf q)ˣ, (∀ x, e x = u * x * ↑u⁻¹) ∨ (∀ x, involute (e x) = u * x * ↑u⁻¹) := by
  rcases ringAut_Jelt hb hnd hr e with h | h
  · obtain ⟨u, hu⟩ := inner_of_fixes_Jelt_split hb hnd hr hs e h
    exact ⟨u, Or.inl hu⟩
  · obtain ⟨u, hu⟩ := inner_of_fixes_Jelt_split hb hnd hr hs (e.trans alpha) (by
      change involute (e (Jelt q b)) = Jelt q b
      rw [h, map_neg, involute_Jelt hr, neg_neg])
    exact ⟨u, Or.inr hu⟩

/-- **`r` odd, `δ = s²`: `α` swaps the two central idempotents** `ε± = (1 ± ω/s)/2`.
(Informal remark, not formalized: hence `α` is not inner, as inner automorphisms fix the
centre.) Cf. `prop:maximal-orders-unique` proof, L2680 ("sends `ω` to `-ω`"). -/
theorem involute_central_idempotent (hr : Odd r) (s : ℚ) :
    involute ((2 : ℚ)⁻¹ • (1 + s⁻¹ • Jelt q b)) = (2 : ℚ)⁻¹ • (1 - s⁻¹ • Jelt q b) := by
  rw [map_smul, map_add, map_one, map_smul, involute_Jelt hr, smul_neg, ← sub_eq_add_neg]

/-- **Images of subsets, `r` odd, `δ = s²`**: `Λ₂` is the image of `Λ₁` under a ring
automorphism of `C` iff `Λ₂` is conjugate to `Λ₁` or to `α(Λ₁)`. Mirror of
`MaximalOrdersInner.exists_ringAut_image_iff_odd` without the non-square hypothesis. -/
theorem exists_ringAut_image_iff_split (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) {s : ℚ} (hs : Jscalar q b = s ^ 2) (Λ₁ Λ₂ : Set (Clf q)) :
    (∃ e : Clf q ≃+* Clf q, e '' Λ₁ = Λ₂) ↔
      ∃ u : (Clf q)ˣ, innerAut u '' Λ₁ = Λ₂ ∨ innerAut u '' (alpha '' Λ₁) = Λ₂ := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨u, hu | hu⟩ := ringAut_inner_or_involute_inner_split hb hnd hr hs e
    · exact ⟨u, Or.inl (Set.image_congr fun x _ => (hu x).symm)⟩
    · let v : (Clf q)ˣ := Units.map (alpha : Clf q ≃+* Clf q).toMonoidHom u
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

/-- **Orders, `r` odd, `δ = s²`** (NIGHT-QUEUE item 26, part (3); the sentence of
`prop:maximal-orders-unique`, proof of (3), L2690, in a case outside the printed statement): two orders `Λ₁, Λ₂` of
`C = Clf q` (in particular two maximal orders) are isomorphic as rings iff `Λ₂` is conjugate to
`Λ₁` or to `α(Λ₁)`. Mirror of `OrderIsoExtends.nonempty_ringEquiv_iff_odd` without the
non-square hypothesis. -/
theorem nonempty_ringEquiv_iff_split (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) {s : ℚ} (hs : Jscalar q b = s ^ 2) {Λ₁ Λ₂ : Subring (Clf q)}
    (h₁ : IsOrder Λ₁) (h₂ : IsOrder Λ₂) :
    Nonempty (Λ₁ ≃+* Λ₂) ↔
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ ∨
        innerAut u '' (alpha '' (Λ₁ : Set (Clf q))) = Λ₂ := by
  rw [nonempty_ringEquiv_iff_exists_ringAut h₁ h₂]
  exact exists_ringAut_image_iff_split hb hnd hr hs _ _

/-- **`r` odd, any `δ`**: the two cases combined. -/
theorem nonempty_ringEquiv_iff_odd' (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsOrder Λ₁) (h₂ : IsOrder Λ₂) :
    Nonempty (Λ₁ ≃+* Λ₂) ↔
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ ∨
        innerAut u '' (alpha '' (Λ₁ : Set (Clf q))) = Λ₂ := by
  by_cases hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b
  · exact nonempty_ringEquiv_iff_odd hb hnd hr hδ h₁ h₂
  · push Not at hδ
    obtain ⟨s, hs⟩ := hδ
    exact nonempty_ringEquiv_iff_split hb hnd hr hs.symm h₁ h₂

end Clifford

end CliffAuto.Orders.MaximalOrdersSplitCentre
