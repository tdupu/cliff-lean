import CliffAuto.Orders.ClosedUnderConj

/-!
# `L:proper-inputs`: six equivalent forms of right unimodularity

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `L:proper-inputs`
(L3103-3114), with the definition of the Clifford units `S^× = U(S) ∩ Clf(W,q)^×` (L1505)
used for `𝒪^×` in item `I:units`.

Main declaration: `proper_inputs`, a `List.TFAE` of the six items.

Paper convention: `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)` (`CliffAuto.Clifford.Clf`).
`SL_2(𝒪)` is `IsSL2O` from `CliffAuto.Orders.ClosedUnderConj` (`eqn:clifford-algebraic` and
`def:clifford-bianchi-groups`).

## Method

Each equivalence is checked entrywise against `eqn:clifford-algebraic`, using three moves on
`SL_2(𝒪)`:
* `(a b; c d) ↦ (-b a; -d c) = g(-S)` and `(a b; c d) ↦ (b -a; d -c) = gS` (`isSL2O_swap`,
  `isSL2O_swap'`), giving `I:left ⇔ I:right` and `I:bottom ⇔ I:invert`;
* the Clifford adjoint (`L:closed-under-conj`, `sl2O_closed_under_adjoint`), giving
  `I:left ⇔ I:top` and `I:right ⇔ I:bottom`;
* `diag(u, u^{*-1}) g` for a Clifford unit `u` (`isSL2O_unit_mul`), giving `I:top ⇔ I:units`.

Remark on the printed proof: the identity `SgS = (-d c; b -a)` quoted for `I:invert` moves the
bottom row `(μ, ν)` to the top row `(-ν, μ)`; the bottom-row statement `I:invert` follows instead
from `g(-S) = (-b a; -d c)`, which is what is used here. The lemma itself is as printed.

## Fidelity (divergences)

* Generality: any field `K` and any quadratic space `(W, q)` in place of `ℂ_n`.
* `𝒪` is any subring with `𝒪^* = \bar{𝒪} = 𝒪` (`IsCliffordStable`); the order hypothesis of
  `def:clifford-stable` is not used.
* `μ, ν` range over all of `Clf q` rather than over `𝒪` (each item forces `μ, ν ∈ 𝒪` anyway);
  this is a strengthening.
* `𝒪^×` in `I:units` is read as the group of Clifford units of `𝒪` (L1505:
  `S^× = U(S) ∩ Clf(W,q)^×`): `IsCliffordUnit`. (For ring units outside the Clifford group the
  matrix `(uμ uν; * *)` need not have entries in the Clifford monoid.)

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs in this file
are AI-generated. The proofs are checked by the Lean kernel; the fidelity of each statement to the
manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Orders.ProperInputs

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-- The Clifford units `𝒪^× = U(𝒪) ∩ Clf(W,q)^×` of `𝒪` (L1505). -/
def IsCliffordUnit (q : QuadraticForm K W) (O : Subring (Clf q)) (u : (Clf q)ˣ) : Prop :=
  u ∈ vecGroup q ∧ (u : Clf q) ∈ O ∧ ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ O

/-! ### Auxiliary facts -/

theorem neg_one_mem_vecGroup : (-1 : (Clf q)ˣ) ∈ vecGroup q := by
  apply Subgroup.subset_closure
  change ((-1 : (Clf q)ˣ) : Clf q) ∈ Vec q
  rw [Units.val_neg, Units.val_one, ← map_one (algebraMap K (Clf q)), ← map_neg]
  exact algebraMap_mem_Vec q _

theorem inMon_unit_mul {u : (Clf q)ˣ} (hu : u ∈ vecGroup q) {x : Clf q} (hx : InMon q x) :
    InMon q ((u : Clf q) * x) := by
  rcases hx with rfl | ⟨v, hv, rfl⟩
  · left; simp
  · exact Or.inr ⟨u * v, mul_mem hu hv, rfl⟩

theorem inMon_neg {x : Clf q} (hx : InMon q x) : InMon q (-x) := by
  have := inMon_unit_mul neg_one_mem_vecGroup hx
  simpa using this

theorem transpose_mem {O : Subring (Clf q)} (hO : IsCliffordStable q O) {x : Clf q}
    (hx : x ∈ O) : transpose q x ∈ O := by
  have : transpose q x ∈ transpose q '' (O : Set (Clf q)) := ⟨x, hx, rfl⟩
  rw [hO.1] at this; exact this

/-- `SL_2(𝒪)` membership of `(a b; c d)` written out entrywise (`eqn:clifford-algebraic`). -/
theorem isSL2O_iff {O : Subring (Clf q)} {a b c d : Clf q} :
    IsSL2O q O !![a, b; c, d] ↔
      (InMon q a ∧ InMon q b ∧ InMon q c ∧ InMon q d) ∧
      a * transpose q d - b * transpose q c = 1 ∧
      a * transpose q b ∈ Vec q ∧ c * transpose q d ∈ Vec q ∧
      (a ∈ O ∧ b ∈ O ∧ c ∈ O ∧ d ∈ O) := by
  constructor
  · rintro ⟨⟨hm, hd, ht, hb⟩, hO⟩
    refine ⟨⟨hm 0 0, hm 0 1, hm 1 0, hm 1 1⟩, hd, ht, hb, hO 0 0, hO 0 1, hO 1 0, hO 1 1⟩
  · rintro ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩
    refine ⟨⟨fun i j => ?_, hd, ht, hb⟩, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> assumption
    · fin_cases i <;> fin_cases j <;> assumption

/-! ### The three moves -/

/-- `g ↦ g(-S) = (-b a; -d c)` preserves `SL_2(𝒪)`. -/
theorem isSL2O_swap {O : Subring (Clf q)} {a b c d : Clf q} (h : IsSL2O q O !![a, b; c, d]) :
    IsSL2O q O !![-b, a; -d, c] := by
  obtain ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩ := isSL2O_iff.1 h
  refine isSL2O_iff.2 ⟨⟨inMon_neg mb, ma, inMon_neg md, mc⟩, ?_, ?_, ?_, neg_mem ob, oa, neg_mem od, oc⟩
  · rw [map_neg, ← hd]; noncomm_ring
  · rw [neg_mul]; exact neg_mem (mul_star_mem_Vec_of_mem ht)
  · rw [neg_mul]; exact neg_mem (mul_star_mem_Vec_of_mem hb)

/-- `g ↦ gS = (b -a; d -c)` preserves `SL_2(𝒪)`. -/
theorem isSL2O_swap' {O : Subring (Clf q)} {a b c d : Clf q} (h : IsSL2O q O !![a, b; c, d]) :
    IsSL2O q O !![b, -a; d, -c] := by
  obtain ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩ := isSL2O_iff.1 h
  refine isSL2O_iff.2 ⟨⟨mb, inMon_neg ma, md, inMon_neg mc⟩, ?_, ?_, ?_, ob, neg_mem oa, od, neg_mem oc⟩
  · rw [map_neg, ← hd]; noncomm_ring
  · rw [map_neg, mul_neg]; exact neg_mem (mul_star_mem_Vec_of_mem ht)
  · rw [map_neg, mul_neg]; exact neg_mem (mul_star_mem_Vec_of_mem hb)

theorem cliffordAdjoint_of (a b c d : Clf q) :
    cliffordAdjoint q !![a, b; c, d] = !![bar q a, bar q c; bar q b, bar q d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The Clifford adjoint `(a b; c d) ↦ (ā c̄; b̄ d̄)` preserves `SL_2(𝒪)` (`L:closed-under-conj`). -/
theorem isSL2O_adjoint {O : Subring (Clf q)} (hO : IsCliffordStable q O) {a b c d : Clf q}
    (h : IsSL2O q O !![a, b; c, d]) :
    IsSL2O q O !![bar q a, bar q c; bar q b, bar q d] := by
  rw [← cliffordAdjoint_of]; exact sl2O_closed_under_adjoint hO h

/-- `diag(u, u^{*-1}) (a b; c d) = (ua ub; u^{*-1}c u^{*-1}d)` preserves `SL_2(𝒪)` for a Clifford
unit `u` of `𝒪`. -/
theorem isSL2O_unit_mul {O : Subring (Clf q)} (hO : IsCliffordStable q O) {u : (Clf q)ˣ}
    (hu : IsCliffordUnit q O u) {a b c d : Clf q} (h : IsSL2O q O !![a, b; c, d]) :
    IsSL2O q O !![(u : Clf q) * a, u * b;
      transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * c, transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) * d] := by
  obtain ⟨hug, huO, huiO⟩ := hu
  obtain ⟨⟨ma, mb, mc, md⟩, hd, ht, hb, oa, ob, oc, od⟩ := isSL2O_iff.1 h
  have hw : transposeUnit q u⁻¹ ∈ vecGroup q := transposeUnit_mem q (inv_mem hug)
  have hwv : ((transposeUnit q u⁻¹ : (Clf q)ˣ) : Clf q) =
      transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) := rfl
  set w : Clf q := transpose q ((u⁻¹ : (Clf q)ˣ) : Clf q) with hwdef
  have htw : transpose q w = ((u⁻¹ : (Clf q)ˣ) : Clf q) := transpose_transpose q _
  refine isSL2O_iff.2 ⟨⟨inMon_unit_mul hug ma, inMon_unit_mul hug mb, ?_, ?_⟩, ?_, ?_, ?_,
    mul_mem huO oa, mul_mem huO ob, mul_mem (transpose_mem hO huiO) oc,
    mul_mem (transpose_mem hO huiO) od⟩
  · rw [← hwv]; exact inMon_unit_mul hw mc
  · rw [← hwv]; exact inMon_unit_mul hw md
  · rw [transpose_mul, transpose_mul, htw,
      show (u : Clf q) * a * (transpose q d * ((u⁻¹ : (Clf q)ˣ) : Clf q)) -
          (u : Clf q) * b * (transpose q c * ((u⁻¹ : (Clf q)ˣ) : Clf q)) =
          (u : Clf q) * (a * transpose q d - b * transpose q c) * ((u⁻¹ : (Clf q)ˣ) : Clf q) by
        noncomm_ring, hd, mul_one, u.mul_inv]
  · have := ClosedUnderConj.conj_mem_Vec q hug ht
    rw [transpose_mul]; simpa only [mul_assoc] using this
  · have := ClosedUnderConj.conj_mem_Vec q hw hb
    rw [hwv] at this
    rw [transpose_mul]; simpa only [mul_assoc] using this

/-! ### `L:proper-inputs` -/

/-- `L:proper-inputs` (L3103-3114): "Suppose that `𝒪` is Clifford-stable
(Definition `def:clifford-stable`). The following are equivalent for a pair of elements in
`(μ,ν)`."
1. (`I:left`) `∃ (μ̄ *; ν̄ *) ∈ SL_2(𝒪)`;
2. (`I:right`) `∃ (* μ̄; * ν̄) ∈ SL_2(𝒪)`;
3. (`I:top`) `∃ (μ ν; * *) ∈ SL_2(𝒪)`;
4. (`I:bottom`) `∃ (* *; μ ν) ∈ SL_2(𝒪)`, i.e. `(μ,ν)` is right unimodular;
5. (`I:invert`) `∃ (* *; -ν μ) ∈ SL_2(𝒪)`;
6. (`I:units`) `∀ u ∈ 𝒪^×, ∃ (uμ uν; * *) ∈ SL_2(𝒪)`.

Divergences (see the file header): any field `K` and quadratic space `(W, q)` in place of `ℂ_n`;
`𝒪` any Clifford-stable subring (no order hypothesis); `μ, ν ∈ Clf q` arbitrary; `𝒪^×` is the
group of Clifford units `U(𝒪) ∩ Clf(W,q)^×` (L1505). -/
theorem proper_inputs {O : Subring (Clf q)} (hO : IsCliffordStable q O) (μ ν : Clf q) :
    List.TFAE
      [∃ b d, IsSL2O q O !![bar q μ, b; bar q ν, d],
       ∃ a c, IsSL2O q O !![a, bar q μ; c, bar q ν],
       ∃ c d, IsSL2O q O !![μ, ν; c, d],
       ∃ a b, IsSL2O q O !![a, b; μ, ν],
       ∃ a b, IsSL2O q O !![a, b; -ν, μ],
       ∀ u : (Clf q)ˣ, IsCliffordUnit q O u →
         ∃ c d, IsSL2O q O !![(u : Clf q) * μ, u * ν; c, d]] := by
  tfae_have 1 → 2 := fun ⟨b, d, h⟩ => ⟨-b, -d, isSL2O_swap h⟩
  tfae_have 2 → 1 := fun ⟨a, c, h⟩ => ⟨-a, -c, isSL2O_swap' h⟩
  tfae_have 1 → 3 := fun ⟨b, d, h⟩ => ⟨bar q b, bar q d, by
    simpa only [bar_bar] using isSL2O_adjoint hO h⟩
  tfae_have 3 → 1 := fun ⟨c, d, h⟩ => ⟨bar q c, bar q d, isSL2O_adjoint hO h⟩
  tfae_have 2 → 4 := fun ⟨a, c, h⟩ => ⟨bar q a, bar q c, by
    simpa only [bar_bar] using isSL2O_adjoint hO h⟩
  tfae_have 4 → 2 := fun ⟨a, b, h⟩ => ⟨bar q a, bar q b, isSL2O_adjoint hO h⟩
  tfae_have 4 → 5 := fun ⟨a, b, h⟩ => ⟨-b, a, isSL2O_swap h⟩
  tfae_have 5 → 4 := fun ⟨a, b, h⟩ => ⟨b, -a, by
    have := isSL2O_swap' h; rwa [neg_neg] at this⟩
  tfae_have 3 → 6 := fun ⟨c, d, h⟩ u hu => ⟨_, _, isSL2O_unit_mul hO hu h⟩
  tfae_have 6 → 3 := fun h => by
    have h1 : IsCliffordUnit q O 1 := ⟨one_mem _, by simp [one_mem], by simp [one_mem]⟩
    simpa using h 1 h1
  tfae_finish

end CliffAuto.Orders.ProperInputs
