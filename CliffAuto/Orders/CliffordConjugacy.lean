import CliffAuto.Domains.Stabilizer
import CliffAuto.Orders.Basic

/-!
# `def:clifford-conjugacy`: Clifford conjugate orders

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`def:clifford-conjugacy` (L7598-7602) and the remark after it (L7604-7616).

> Let `O, O'` be orders in a Clifford algebra `Clf`. If `x^{-1} O x = O'` for some
> `x ∈ Clf^mon`, then `O` and `O'` are Clifford conjugate.

> Under the assumption that `x ∈ Clf^mon`, an element `u ∈ Clf` is a Clifford unit if and only
> if `x^{-1} u x` is, so two Clifford conjugate orders have isomorphic groups of Clifford units.

Main declarations:
* `conjBy x`: the inner automorphism `y ↦ x⁻¹ y x` of `Clf q`, as an `F`-algebra equivalence;
* `CliffordConjugate O O'`: the definition;
* `CliffordConjugate.refl`, `.symm`, `.trans`, `cliffordConjugate_equivalence`;
* `conj_mem_cliffordGroup_iff`: first half of the remark (`u ∈ Clf^×` iff `x⁻¹ u x ∈ Clf^×`);
* `CliffordConjugate.cliffordUnitsEquiv`: second half of the remark, `O^× ≃* O'^×`;
* `CliffordConjugate.isOrder`: over `ℚ`, Clifford conjugates of orders are orders.

## Choice of encoding

There are several parallel encodings of the Clifford monoid in `lean-auto`. This file uses the
general one of `CliffAuto.Clifford.Conjugations` (`cliffordMonoid q`, `cliffordGroup q` for
`Clf q = CliffordAlgebra (-q)`, any quadratic space), because it is the one used by most files
(about twenty, including `Cusps.Completable`, `Domains.Stabilizer`, `CasesO4.Index120`), and
because the needed infrastructure already exists for it: closure of `Clf^mon ∩ U(Clf)` under
inverses over a field (`CliffAuto.Cusps.inverse_mem_monoid`) and the Clifford-unit group
`O^× = U(O) ∩ Clf^×` as a subgroup of `(Clf q)ˣ` (`CliffAuto.Domains.cliffordUnits`). The
`d`-indexed encoding of `CliffAuto.Orders.Clifford` (a `Set`, used by a handful of files) is not
used. Orders are `CliffAuto.Orders.IsOrder` (`Orders.Basic`).

## Divergences

* `x^{-1}` must exist, so `x` is taken to be a unit of `Clf q` lying in `Clf^mon`, i.e. an
  element of the Clifford group `Clf^×`. This is exactly what the printed condition requires.
* `x^{-1} O x = O'` is `O.map (conjBy x) = O'`.
* Generality: the relation is defined for arbitrary subrings of `Clf q`, over a field `F`, with
  `Clf q` nontrivial and finite-dimensional (needed for `x⁻¹ ∈ Clf^mon`, i.e. symmetry; the
  manuscript's Nakayama argument for this, L1500, is replaced by
  `CliffAuto.Cusps.inverse_mem_monoid`). The manuscript's "orders" are recovered for `F = ℚ`
  by adding `IsOrder` hypotheses; `CliffordConjugate.isOrder` shows the relation preserves
  being an order.
* "Isomorphic groups of Clifford units" is given as an explicit `MulEquiv`
  `u ↦ x⁻¹ u x` between the subgroups `cliffordUnits q O` and `cliffordUnits q O'` of
  `(Clf q)ˣ`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity of
the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Orders.CliffordConjugacy

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps CliffAuto.Domains

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

/-- Conjugation `y ↦ x⁻¹ y x` by a unit `x` of `Clf q`, as an `F`-algebra automorphism. -/
def conjBy (x : (Clf q)ˣ) : Clf q ≃ₐ[F] Clf q where
  toFun y := ↑x⁻¹ * y * x
  invFun y := x * y * ↑x⁻¹
  left_inv y := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by simp [Algebra.commutes, mul_assoc]

variable {q}

theorem conjBy_apply (x : (Clf q)ˣ) (y : Clf q) : conjBy q x y = ↑x⁻¹ * y * x := rfl

theorem conjBy_one (y : Clf q) : conjBy q 1 y = y := by simp [conjBy_apply]

theorem conjBy_mul (x y : (Clf q)ˣ) (z : Clf q) :
    conjBy q (x * y) z = conjBy q y (conjBy q x z) := by
  simp [conjBy_apply, mul_inv_rev, mul_assoc]

theorem conjBy_inv (x : (Clf q)ˣ) (z : Clf q) : conjBy q x⁻¹ (conjBy q x z) = z := by
  simp [conjBy_apply, mul_assoc]

theorem map_conjBy_mul (x y : (Clf q)ˣ) (O : Subring (Clf q)) :
    (O.map (conjBy q x : Clf q →+* Clf q)).map (conjBy q y : Clf q →+* Clf q) =
      O.map (conjBy q (x * y) : Clf q →+* Clf q) := by
  rw [Subring.map_map]
  congr 1
  ext z
  simp [conjBy_mul]

theorem map_conjBy_one (O : Subring (Clf q)) :
    O.map (conjBy q 1 : Clf q →+* Clf q) = O := by
  ext z
  simp [conjBy_one]

variable (q)

/-- `def:clifford-conjugacy` (L7598-7602): `O` and `O'` are *Clifford conjugate* if
`x^{-1} O x = O'` for some `x ∈ Clf^mon`. Since `x^{-1}` must exist, `x` ranges over units of
`Clf q` that lie in the Clifford monoid `cliffordMonoid q` (`defn:CliffordGroup`).

DIVERGENCE: defined for arbitrary subrings of `Clf q` over a field `F` (the manuscript's orders
are the case `F = ℚ` with `IsOrder`; see `CliffordConjugate.isOrder`). -/
def CliffordConjugate (O O' : Subring (Clf q)) : Prop :=
  ∃ x : (Clf q)ˣ, (x : Clf q) ∈ cliffordMonoid q ∧
    O.map (conjBy q x : Clf q →+* Clf q) = O'

variable {q}

theorem CliffordConjugate.refl (O : Subring (Clf q)) : CliffordConjugate q O O :=
  ⟨1, (cliffordMonoid q).one_mem, map_conjBy_one O⟩

theorem CliffordConjugate.trans {O O' O'' : Subring (Clf q)} (h : CliffordConjugate q O O')
    (h' : CliffordConjugate q O' O'') : CliffordConjugate q O O'' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  exact ⟨x * y, by simpa using (cliffordMonoid q).mul_mem hx hy, (map_conjBy_mul x y O).symm⟩

/-- Membership in a Clifford conjugate: `u ∈ x⁻¹ O x` iff `x u x⁻¹ ∈ O`. -/
theorem mem_map_conjBy_iff (x : (Clf q)ˣ) (O : Subring (Clf q)) (u : Clf q) :
    u ∈ O.map (conjBy q x : Clf q →+* Clf q) ↔ conjBy q x⁻¹ u ∈ O := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [conjBy_inv] using hz
  · intro h
    refine ⟨_, h, ?_⟩
    simp [conjBy_apply, mul_assoc]

/-- Conjugation by `x` as an automorphism of the unit group `(Clf q)ˣ`: `u ↦ x⁻¹ u x`. -/
def unitsConj (x : (Clf q)ˣ) : (Clf q)ˣ ≃* (Clf q)ˣ := MulAut.conj x⁻¹

theorem coe_unitsConj (x u : (Clf q)ˣ) :
    ((unitsConj x u : (Clf q)ˣ) : Clf q) = conjBy q x u := by
  simp [unitsConj, conjBy_apply]

section Field

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

/-- The inverse of an invertible element of `Clf^mon` lies in `Clf^mon`
(from `CliffAuto.Cusps.inverse_mem_monoid`). -/
theorem inv_mem_cliffordMonoid {x : (Clf q)ˣ} (hx : (x : Clf q) ∈ cliffordMonoid q) :
    ((x⁻¹ : (Clf q)ˣ) : Clf q) ∈ cliffordMonoid q := by
  have := inverse_mem_monoid q hx x.isUnit
  rwa [Ring.inverse_unit] at this

theorem CliffordConjugate.symm {O O' : Subring (Clf q)} (h : CliffordConjugate q O O') :
    CliffordConjugate q O' O := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x⁻¹, inv_mem_cliffordMonoid hx, ?_⟩
  rw [map_conjBy_mul, mul_inv_cancel, map_conjBy_one]

variable (q) in
/-- Clifford conjugacy is an equivalence relation on subrings of `Clf q`. -/
theorem cliffordConjugate_equivalence : Equivalence (CliffordConjugate q) :=
  ⟨CliffordConjugate.refl, CliffordConjugate.symm, CliffordConjugate.trans⟩

/-- The remark after `def:clifford-conjugacy` (L7609-7611): for `x ∈ Clf^mon` invertible, an
element `u ∈ Clf` lies in the Clifford group `Clf^×` iff `x^{-1} u x` does. -/
theorem conj_mem_cliffordGroup_iff {x : (Clf q)ˣ} (hx : (x : Clf q) ∈ cliffordMonoid q)
    (u : Clf q) : conjBy q x u ∈ cliffordGroup q ↔ u ∈ cliffordGroup q := by
  have hxi := inv_mem_cliffordMonoid hx
  have key : ∀ (y : (Clf q)ˣ), (y : Clf q) ∈ cliffordMonoid q →
      ((y⁻¹ : (Clf q)ˣ) : Clf q) ∈ cliffordMonoid q →
      ∀ v, v ∈ cliffordGroup q → conjBy q y v ∈ cliffordGroup q := by
    intro y hy hyi v hv
    have hvm := group_mem_monoid q hv
    have hvu : IsUnit v := ((IsUnit.mem_submonoid_iff v).1 (Submonoid.mem_inf.1 hv).2)
    refine mem_group q ?_ ?_
    · exact (cliffordMonoid q).mul_mem ((cliffordMonoid q).mul_mem hyi hvm) hy
    · exact ((y⁻¹).isUnit.mul hvu).mul y.isUnit
  constructor
  · intro h
    have := key x⁻¹ hxi (by simpa using hx) _ h
    rwa [conjBy_inv] at this
  · exact key x hx hxi u

/-- The Clifford units of `x⁻¹ O x` are the conjugates `x⁻¹ u x` of the Clifford units `u` of
`O`, for `x ∈ Clf^mon` invertible. -/
theorem cliffordUnits_map_conjBy {x : (Clf q)ˣ} (hx : (x : Clf q) ∈ cliffordMonoid q)
    (O : Subring (Clf q)) :
    cliffordUnits q (O.map (conjBy q x : Clf q →+* Clf q)) =
      (cliffordUnits q O).map (unitsConj x).toMonoidHom := by
  ext u
  rw [Subgroup.mem_map_equiv]
  have hc : ∀ v : (Clf q)ˣ,
      (((unitsConj x).symm v : (Clf q)ˣ) : Clf q) = conjBy q x⁻¹ v := by
    intro v
    simp [unitsConj, conjBy_apply]
  change ((u : Clf q) ∈ _ ∧ ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ _ ∧ (u : Clf q) ∈ cliffordGroup q) ↔
    ((((unitsConj x).symm u : (Clf q)ˣ) : Clf q) ∈ O ∧
      ((((unitsConj x).symm u)⁻¹ : (Clf q)ˣ) : Clf q) ∈ O ∧
      (((unitsConj x).symm u : (Clf q)ˣ) : Clf q) ∈ cliffordGroup q)
  rw [← map_inv, hc, hc, mem_map_conjBy_iff, mem_map_conjBy_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact (conj_mem_cliffordGroup_iff (inv_mem_cliffordMonoid hx) _).symm

/-- The remark after `def:clifford-conjugacy` (L7611-7612): two Clifford conjugate orders have
isomorphic groups of Clifford units `O^× = U(O) ∩ Clf^×`. -/
noncomputable def CliffordConjugate.cliffordUnitsEquiv {O O' : Subring (Clf q)}
    (h : CliffordConjugate q O O') : cliffordUnits q O ≃* cliffordUnits q O' :=
  ((cliffordUnits q O).equivMapOfInjective (unitsConj h.choose).toMonoidHom
      (unitsConj h.choose).injective).trans
    (MulEquiv.subgroupCongr (by
      have e := cliffordUnits_map_conjBy h.choose_spec.1 O
      rw [h.choose_spec.2] at e
      exact e.symm))

end Field

/-! ### Orders over `ℚ` -/

section Rat

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

/-- A Clifford conjugate of an order (over `ℚ`) is an order: `x^{-1} O x` is the image of `O`
under a `ℚ`-algebra automorphism. -/
theorem CliffordConjugate.isOrder {O O' : Subring (Clf q)} (h : CliffordConjugate q O O')
    (hO : IsOrder O) : IsOrder O' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨hfg, hgen⟩ := hO
  refine ⟨?_, ?_⟩
  · rw [show (O.map (conjBy q x : Clf q →+* Clf q)).toAddSubgroup =
        O.toAddSubgroup.map (conjBy q x : Clf q →+* Clf q).toAddMonoidHom from
        AddSubgroup.ext fun _ => Iff.rfl]
    have := hfg
    infer_instance
  · have e : ((O.map (conjBy q x : Clf q →+* Clf q)) : Set (Clf q)) =
        (conjBy q x : Clf q →ₐ[ℚ] Clf q) '' O := by
      ext y; simp
    rw [e, ← AlgHom.map_adjoin, hgen]
    exact eq_top_iff.2 fun y _ => ⟨(conjBy q x).symm y, trivial, by simp⟩

end Rat

end CliffAuto.Orders.CliffordConjugacy
