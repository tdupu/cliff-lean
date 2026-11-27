import CliffAuto.Cusps.CompletableLocal

/-!
# `cor:class-set-finite`: finiteness of `Γ \ \widehat V`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`cor:class-set-finite` (L4924-4927), with its proof (L4929-4940), the setting of
`sec:cusps` (L4789-4796: `K`, `O`, `\widehat V`, `Γ`) and the cusp machinery of
`thm:finitely-many-cusp-classes` (`CliffAuto.Cusps.CuspClasses`).

Main declarations: `cor_class_set_finite` (the corollary) and
`cor_class_set_finite_closed` (its first paragraph, the case of an order closed under the
Clifford conjugations).

## Proof (as printed)

The printed proof does NOT use Jordan–Zassenhaus. For `O` closed under the Clifford
conjugations it identifies `Γ \ \widehat V` with `SL_2(O) \ SL_2(K) / P` (`SL_2(K)` acts
transitively on `\widehat V`, the stabilizer of `∞` is the upper triangular subgroup `P`),
and cites finiteness of this double coset space from \cite[Prop. 6.2]{Elstrodt1988} (reduction
theory). In general it passes to `O_c = O ∩ O^* ∩ \bar O ∩ O'`, an order closed under the
Clifford conjugations, and uses that `O_c`-equivalent cusps are `O`-equivalent.

Here:
* `exists_moeb_eq`: every cusp is `g ∞` for some `g ∈ SL_2(K)` (`g = A_0`, `lem:completable` (1));
* `moeb_P`: `P` fixes `∞`;
* `finite_of_doubleCosetsFinite`: if `SL_2(O') \ SL_2(K) / P` is finite and `O' ⊆ O`, then
  `Γ \ \widehat V` (for `O`) is finite. Only the surjection `SL_2(K) → \widehat V`, `g ↦ g∞`,
  is needed, not the full bijection;
* `Oc`, `Oc_closed`, `Oc_isOrder`, `Oc_le`: the order `O_c`.

The cited finiteness of `SL_2(O) \ SL_2(K) / P` (EGM 1988, Prop. 6.2) is not in Mathlib or
Tau Ceti (nor is Jordan–Zassenhaus), so it is the explicit hypothesis `hEGM`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Cusps.ClassSetFinite

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps CliffAuto.Domains CliffAuto.Orders

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-! ### The parabolic subgroup and double cosets -/

/-- The subgroup `P ⊆ SL_2(K)` of upper triangular matrices (the stabilizer of `∞`). -/
def InP (p : M₂) : Prop := InSL2 q ⊤ p ∧ p 1 0 = 0

/-- `SL_2(O) \ SL_2(K) / P` is finite: there is a finite set `S ⊆ SL_2(K)` of double coset
representatives, i.e. every `g ∈ SL_2(K)` is `γ s p` with `γ ∈ SL_2(O)`, `s ∈ S`, `p ∈ P`. -/
def DoubleCosetsFinite (O : Subring (Clf q)) : Prop :=
  ∃ S : Finset M₂, (∀ s ∈ S, InSL2 q ⊤ s) ∧
    ∀ g : M₂, InSL2 q ⊤ g → ∃ γ : M₂, InSL2 q O γ ∧ ∃ s ∈ S, ∃ p : M₂, InP q p ∧ g = γ * s * p

/-- `O` is closed under the Clifford conjugations `*`, `‾` and `'`. -/
def ClosedConj (O : Subring (Clf q)) : Prop :=
  ∀ z ∈ O, transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O

/-! ### The order `O_c = O ∩ O^* ∩ \bar O ∩ O'` -/

/-- `O_c = O ∩ O^* ∩ \bar O ∩ O'`, as the set of `z` with `z, z^*, \bar z, z' ∈ O` (the three
conjugations are involutions, so `z ∈ O^*` iff `z^* ∈ O`, etc.). -/
def Oc (O : Subring (Clf q)) : Subring (Clf q) where
  carrier := {z | z ∈ O ∧ transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O}
  one_mem' := ⟨one_mem _, by rw [transpose_one]; exact one_mem _,
    by rw [bar_one]; exact one_mem _, by rw [map_one]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2, ha3⟩ ⟨hb, hb1, hb2, hb3⟩
    refine ⟨mul_mem ha hb, ?_, ?_, ?_⟩
    · rw [transpose_mul]; exact mul_mem hb1 ha1
    · rw [bar_mul]; exact mul_mem hb2 ha2
    · rw [map_mul]; exact mul_mem ha3 hb3
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _,
    by rw [map_zero]; exact zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨ha, ha1, ha2, ha3⟩ ⟨hb, hb1, hb2, hb3⟩
    exact ⟨add_mem ha hb, by rw [map_add]; exact add_mem ha1 hb1,
      by rw [map_add]; exact add_mem ha2 hb2, by rw [map_add]; exact add_mem ha3 hb3⟩
  neg_mem' := by
    rintro a ⟨ha, ha1, ha2, ha3⟩
    exact ⟨neg_mem ha, by rw [map_neg]; exact neg_mem ha1,
      by rw [map_neg]; exact neg_mem ha2, by rw [map_neg]; exact neg_mem ha3⟩

theorem Oc_le (O : Subring (Clf q)) : Oc q O ≤ O := fun _ h => h.1

/-- `O_c` is closed under the Clifford conjugations. -/
theorem Oc_closed (O : Subring (Clf q)) : ClosedConj q (Oc q O) := by
  rintro z ⟨h0, h1, h2, h3⟩
  refine ⟨⟨h1, ?_, ?_, ?_⟩, ⟨h2, ?_, ?_, ?_⟩, ⟨h3, ?_, ?_, ?_⟩⟩
  · rw [transpose_transpose]; exact h0
  · rw [bar_transpose]; exact h3
  · rw [parity_transpose]; exact h2
  · rw [transpose_bar]; exact h3
  · rw [bar_bar]; exact h0
  · rw [parity_bar]; exact h1
  · rw [transpose_parity]; exact h2
  · rw [bar_parity]; exact h1
  · rw [parity, involute_involute]; exact h0

/-- `O_c` is an order. -/
theorem Oc_isOrder {O : Subring (Clf q)} (hOrd : IsOrder O) : IsOrder (Oc q O) := by
  refine ⟨?_, ?_⟩
  · have hfg : O.toAddSubgroup.toIntSubmodule.FG :=
      (Submodule.fg_iff_addSubgroup_fg _).2 hOrd.1
    have h : (Oc q O).toAddSubgroup.toIntSubmodule.FG :=
      hfg.of_le (fun x hx => (Oc_le q O) hx)
    exact (Submodule.fg_iff_addSubgroup_fg _).1 h
  · rw [eq_top_iff]
    intro z _
    obtain ⟨m1, hm1, e1⟩ := Local.exists_nsmul_mem hOrd z
    obtain ⟨m2, hm2, e2⟩ := Local.exists_nsmul_mem hOrd (transpose q z)
    obtain ⟨m3, hm3, e3⟩ := Local.exists_nsmul_mem hOrd (bar q z)
    obtain ⟨m4, hm4, e4⟩ := Local.exists_nsmul_mem hOrd (parity q z)
    set n := m1 * m2 * m3 * m4 with hn
    have hn0 : n ≠ 0 := by positivity
    have hmem : n • z ∈ Oc q O := by
      refine ⟨Local.nsmul_mem_of_dvd ⟨m2 * m3 * m4, by rw [hn]; ring⟩ e1, ?_, ?_, ?_⟩
      · rw [map_nsmul]; exact Local.nsmul_mem_of_dvd ⟨m1 * m3 * m4, by rw [hn]; ring⟩ e2
      · rw [map_nsmul]; exact Local.nsmul_mem_of_dvd ⟨m1 * m2 * m4, by rw [hn]; ring⟩ e3
      · rw [map_nsmul]; exact Local.nsmul_mem_of_dvd ⟨m1 * m2 * m3, by rw [hn]; ring⟩ e4
    have hz : z = ((n : ℚ)⁻¹) • (n • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn0),
        one_smul]
    rw [hz]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin hmem) _

/-! ### Transitivity and the stabilizer of `∞` -/

section Action

variable [Nontrivial (Clf q)] [Module.Finite ℚ (Clf q)]

omit [Module.Finite ℚ (Clf q)] in
/-- `SL_2(K)` acts transitively on `\widehat V`: every cusp is `g ∞` with `g ∈ SL_2(K)`. -/
theorem exists_moeb_eq (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) (x : Cusp q) :
    ∃ g : M₂, InSL2 q ⊤ g ∧ moeb q g none = x.1 := by
  obtain ⟨x, hx⟩ := x
  cases x with
  | none => exact ⟨1, one_mem_SL2 q ⊤, moeb_one q _⟩
  | some v =>
    refine ⟨At q v 0, At_mem q hU hx (zero_mem _), ?_⟩
    simp [moeb, At]

omit [Nontrivial (Clf q)] [Module.Finite ℚ (Clf q)] in
/-- `P` fixes `∞`. -/
theorem moeb_P {p : M₂} (hp : InP q p) : moeb q p none = none := by
  simp [moeb, hp.2]

/-- If `SL_2(O') \ SL_2(K) / P` is finite and `O' ⊆ O`, then `Γ \ \widehat V` is finite for
`Γ = SL_2(O)`: every cusp `g ∞` is `γ (s ∞)` with `γ ∈ SL_2(O')`, `s ∈ S`. -/
theorem finite_of_doubleCosetsFinite (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    {O' O : Subring (Clf q)} (hle : O' ≤ O) (hfin : DoubleCosetsFinite q O') :
    Finite (Quot (GammaRel q O)) := by
  obtain ⟨S, hS, hdec⟩ := hfin
  let f : S → Quot (GammaRel q O) := fun s =>
    Quot.mk _ ⟨moeb q s.1 none, (cocycle_exists q hU (hS s.1 s.2) none trivial).1⟩
  refine Finite.of_surjective f ?_
  intro X
  induction X using Quot.ind with | mk x => ?_
  obtain ⟨g, hg, hgx⟩ := exists_moeb_eq q hU x
  obtain ⟨γ, hγ, s, hs, p, hp, rfl⟩ := hdec g hg
  have hγ' := ((InSL2_iff q O' γ).1 hγ).2
  have hss := hS s hs
  refine ⟨⟨s, hs⟩, Quot.sound ⟨γ, ?_, ?_⟩⟩
  · rw [InSL2_iff] at hγ ⊢
    exact ⟨fun i j => hle (hγ.1 i j), hγ.2⟩
  · rw [← hgx, moeb_mul q hU (mul_mem_SL2 q hU hγ' hss) hp.1 (x := none) trivial, moeb_P q hp,
      moeb_mul q hU hγ' hss (x := none) trivial]

end Action

/-! ### The corollary -/

/-- `cor:class-set-finite`, first paragraph of the proof: for an order `O` closed under the
Clifford conjugations, `Γ \ \widehat V` is finite, given the finiteness of
`SL_2(O) \ SL_2(K) / P` (\cite[Prop. 6.2]{Elstrodt1988}, as cited in the printed proof; taken as
the hypothesis `hEGM`). -/
theorem cor_class_set_finite_closed [Module.Finite ℚ (Clf q)] (ρ : Clf q →ₗ[ℚ] ℚ)
    (hρ : ρ 1 = 1) (hq : IsStronglyAnisotropic q ρ) (O : Subring (Clf q))
    (hEGM : DoubleCosetsFinite q O) : Finite (Quot (GammaRel q O)) := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  exact finite_of_doubleCosetsFinite q
    (fun x hx hx0 => isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0) le_rfl hEGM

/-- `cor:class-set-finite` (auto tex L4924-4927):
"For any `*`-stable order `O`, even if not closed under the other Clifford conjugations, the
set `Γ \ \widehat V` is finite."

Here `Γ \ \widehat V` is `Quot (GammaRel q O)`, the orbits of `SL_2(O)` (`InSL2 q O`) on
`\widehat V = Vec(K) ∪ {∞}` under the Möbius action `moeb`; the orbits of `PSL_2(O)` are the
same since `-1` acts trivially. An order is `IsOrder` (finitely generated additive group
spanning `K` over `ℚ`).

Divergences:
* **Added hypothesis `hEGM`.** The printed proof cites \cite[Prop. 6.2]{Elstrodt1988} for the
  finiteness of `SL_2(O_c) \ SL_2(K) / P` when `O_c` is an order closed under the Clifford
  conjugations. This reduction-theory result is in neither Mathlib nor Tau Ceti, so it is
  assumed, for every such order, as `hEGM` (in the form `DoubleCosetsFinite`). Everything
  else in the printed proof (transitivity of `SL_2(K)` on `\widehat V`, `P` fixing `∞`, the
  order `O_c = O ∩ O^* ∩ \bar O ∩ O'` being an order closed under the Clifford conjugations, and
  `O_c`-equivalence implying `O`-equivalence) is proved.
* The printed proof does not use Jordan–Zassenhaus (`Cl(O)` finite), and the workspace does
  not derive the corollary from it: the map `Γ \ \widehat V → Cl^cusp(O)` of
  `thm:finitely-many-cusp-classes` is injective only on completable cusps, and
  `Cl^cusp(O) → Cl(O)` need not be injective (`rem:cusp-map-not-injective`).
* Setting as in `thm_finitely_many_cusp_classes`: `K = Clf(q)` over `ℚ` with `Clf(q)`
  finite-dimensional and `(W, q)` strongly anisotropic with respect to a functional `ρ` with
  `ρ 1 = 1` (in place of "`q` positive definite"); `O` an order in `K`.
* The hypothesis `_hO` (`O` is `*`-stable) is not needed for the finiteness of
  `Quot (GammaRel q O)`; it is what makes `GammaRel q O` an equivalence relation
  (`gammaRel_equivalence`), so that this quotient is the orbit set. -/
theorem cor_class_set_finite [Module.Finite ℚ (Clf q)] (ρ : Clf q →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    (hq : IsStronglyAnisotropic q ρ)
    (hEGM : ∀ O' : Subring (Clf q), IsOrder O' → ClosedConj q O' → DoubleCosetsFinite q O')
    (O : Subring (Clf q)) (hOrd : IsOrder O) (_hO : ∀ z ∈ O, transpose q z ∈ O) :
    Finite (Quot (GammaRel q O)) := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  exact finite_of_doubleCosetsFinite q
    (fun x hx hx0 => isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0) (Oc_le q O)
    (hEGM _ (Oc_isOrder q hOrd) (Oc_closed q O))

end CliffAuto.Cusps.ClassSetFinite
