import Mathlib
import CliffAuto.Clifford.CSA2

/-!
# Maximal orders of rational Clifford algebras (`prop:maximal-orders-unique`): PARTIAL

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (L2801-2827), proof L2829-2902.

## What is formalized

The proposition rests on the ideal theory of maximal orders over Dedekind domains in
Reiner, *Maximal Orders* (1975): normal ideals and their reduced norms (§§22, 24), the Eichler
condition and Eichler's theorem (§34, Corollary 34.21), the local-global correspondence of
lattices (Theorem 5.3, Corollary 11.6) and local indices (§§31-32). None of this is in Mathlib
or in Tau Ceti `85ed098` (searched: no maximal orders over Dedekind domains, no reduced norm of
ideals, no Eichler theorem, no ray class groups attached to an algebra). The bijection
"conjugacy classes of maximal orders ≃ `G_C`" of part (2), the conjugacy statement of
part (1), and the count of part (3) are therefore **not** formalized. We do not state them
with these Reiner inputs as hypotheses, since the hypotheses would be the conclusions.

What is formalized, faithfully, are the steps of the proof that do not need Reiner:

* **Reduction to central simple algebras** (L2833-2840). Already proved in
  `CliffAuto.Clifford.CSA2` (`corollary_L2159_odd`, `corollary_L2159_even`): for `r` even, `C`
  is central simple over `ℚ`; for `r` odd, `Z(C) = ℚ[ω]`, `ω² = δ`, `C ≅ C_+ ⊗ Z(C)`,
  `C_+` central simple; `C` is simple with field centre if `δ` is not a square, and
  `C ≅ C_+ × C_+` if it is. `reduction_to_centre_odd` re-exports the `r` odd, `δ` non-square
  case in the paper's notation (`ω = Jelt q b`, `δ = Jscalar q b`).
* **First step of part (3)** (L2877-2879): `ringAut_fixes_centre_or_involute_comp`: for `r` odd
  and `δ` not a square, a ring automorphism `e` of `C` fixes `K = Z(C)` pointwise, or
  `α ∘ e` does, `α = CliffordAlgebra.involute` the parity involution (via `e ω = ± ω`,
  `involute_Jelt`). The subsequent Skolem-Noether step (Reiner Theorem 7.21) is NOT included:
  Tau Ceti's `TauCeti.exists_unit_conj_of_algEquiv` would give it, but that module is not built
  in this workspace (`.lake/packages/TauCeti/.lake/build` has no `SkolemNoether.olean`), and
  this file may not trigger a build.
* **The group theory of parts (2) and (3).**
  `closure_pow_eq_top_iff_odd` is the last step of the proof of (2) (L2867-2869): for a finite
  abelian group `H`, `m = 2^k` with `k ≥ 2` and a set `S ⊆ H`,
  `H / ⟨H^m, s^{m/2} : s ∈ S⟩` is trivial iff `|H|` is odd. With the bijection of (2) this is
  the "In particular" of (2).
  `two_mul_card_orbits_neg` is the last line of the proof of (3) (L2886): the involution
  `x ↦ -x` of a finite abelian group `G` has `½(|G| + |G[2]|)` orbits, and
  `card_orbits_neg_eq_card_iff` is the arithmetic behind the "In particular" of (3).

## Divergences

* `q = d_1x_1^2 + ⋯ + d_r x_r^2` is a quadratic form on a `ℚ`-space `W` with an orthogonal
  basis `b` (`IsOrthoBasis q b`), `d_j = q (b j)`; "nondegenerate" is `∀ j, q (b j) ≠ 0`.
  `Clf(q)` is `Clf q = CliffordAlgebra (-q)` (so `i_j² = -d_j`), `ω = Jelt q b`,
  `δ = Jscalar q b = (-1)^{r(r+1)/2} d_1⋯d_r`.
* The hypothesis `r > 3` is not needed in the formalized pieces; the group-theoretic lemma
  uses `m = 2^k`, `k ≥ 2`, which is `m = 2^{(r-1)/2}` with `r ≥ 5` odd.
* `G_C` is not constructed (no class groups of the centre with a narrow/wide choice attached to
  `C`); the group lemmas are for an arbitrary finite abelian group.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersUnique

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2

/-! ### Ring automorphisms of `ℚ`-algebras -/

section RatAlg

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A ring automorphism of a `ℚ`-algebra is `ℚ`-linear. -/
def toRatAlgEquiv (e : A ≃+* A) : A ≃ₐ[ℚ] A :=
  { e with
    commutes' := fun r => by
      have h := RingHom.ext_rat ((e : A →+* A).comp (algebraMap ℚ A)) (algebraMap ℚ A)
      exact congrArg (· r) (congrArg DFunLike.coe h) }

end RatAlg

/-! ### The Clifford algebra -/

section Clifford

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

/-- **Reduction to the centre, `r` odd, `δ` not a square** (proof of
`prop:maximal-orders-unique`, L2834-2838): `ω` is central, `ω² = δ`, `Z(C) = ℚ[ω]` is a field,
and `C` is simple (so `C` is central simple over `K = ℚ(ω)`). Re-export of `CSA2`. -/
theorem reduction_to_centre_odd (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) :
    Jelt q b * Jelt q b = algebraMap ℚ (Clf q) (Jscalar q b) ∧
    Subalgebra.center ℚ (Clf q) = Algebra.adjoin ℚ {Jelt q b} ∧
    IsField (Subalgebra.center ℚ (Clf q)) ∧ IsSimpleRing (Clf q) :=
  ⟨Jelt_mul_Jelt hb, center_eq_adjoin_Jelt two_ne_zero hb hnd hr,
    isField_center_of_odd two_ne_zero hb hnd hr hδ, isSimpleRing_of_odd two_ne_zero hb hnd hr hδ⟩

theorem involute_Jelt (hr : Odd r) : involute (Jelt q b) = -Jelt q b := by
  rw [Jelt, map_list_prod, List.map_ofFn]
  have : (⇑(involute : Clf q →ₐ[ℚ] Clf q) ∘ fun i => clfι q (b i)) =
      Neg.neg ∘ fun i => clfι q (b i) := by
    funext i; simp
  rw [this, ← List.map_ofFn, List.prod_map_neg, List.length_ofFn, hr.neg_one_pow, neg_one_mul]

/-- **First step of the proof of part (3)** (proof of `prop:maximal-orders-unique`, L2877-2879):
for `r` odd and `δ` not a square, a ring automorphism `e` of `C` preserves `K = Z(C) = ℚ[ω]`, and
either fixes `K` pointwise, or its composite `α ∘ e` with the parity involution
`α = (x ↦ x') = CliffordAlgebra.involute` does. (Skolem-Noether over `K`, Reiner Theorem 7.21,
then makes `e` resp. `α ∘ e` inner; that last step is not formalized here, see the module doc.) -/
theorem ringAut_fixes_centre_or_involute_comp (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0)
    (hr : Odd r) (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) (e : Clf q ≃+* Clf q) :
    (∀ z ∈ Subalgebra.center ℚ (Clf q), e z = z) ∨
    (∀ z ∈ Subalgebra.center ℚ (Clf q), involute (e z) = z) := by
  obtain ⟨hsq, hcen, hfield, -⟩ := reduction_to_centre_odd hb hnd hr hδ
  set ω := Jelt q b
  have hωc : ω ∈ Subalgebra.center ℚ (Clf q) := hcen ▸ Algebra.subset_adjoin rfl
  -- An automorphism fixing `ω` fixes the centre `ℚ[ω]` pointwise.
  have fixes : ∀ f : Clf q ≃ₐ[ℚ] Clf q, f ω = ω → ∀ z ∈ Subalgebra.center ℚ (Clf q), f z = z := by
    intro f hf z hz
    rw [hcen] at hz
    have hle : Algebra.adjoin ℚ {ω} ≤ AlgHom.equalizer (f : Clf q →ₐ[ℚ] Clf q) (AlgHom.id ℚ _) :=
      Algebra.adjoin_le (by simpa using hf)
    exact hle hz
  -- `e ω` is a square root of `δ` in the field `Z(C)`, so `e ω = ± ω`.
  have heωc : e ω ∈ Subalgebra.center ℚ (Clf q) := by
    rw [Subalgebra.mem_center_iff] at hωc ⊢
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, hωc]
  have hδmap : e (algebraMap ℚ (Clf q) (Jscalar q b)) = algebraMap ℚ (Clf q) (Jscalar q b) :=
    (toRatAlgEquiv e).commutes _
  have hpm : e ω = ω ∨ e ω = -ω := by
    let a : Subalgebra.center ℚ (Clf q) := ⟨e ω, heωc⟩
    let w : Subalgebra.center ℚ (Clf q) := ⟨ω, hωc⟩
    have hmul : (a - w) * (a + w) = 0 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add,
        Subalgebra.coe_zero, a, w]
      have hc : e ω * ω = ω * e ω := ((Subalgebra.mem_center_iff.mp hωc) (e ω))
      have : e ω * e ω = ω * ω := by rw [← map_mul, hsq, hδmap]
      calc (e ω - ω) * (e ω + ω) = e ω * e ω - ω * ω + (e ω * ω - ω * e ω) := by noncomm_ring
        _ = 0 := by rw [this, hc]; abel
    let _ := hfield.toField
    rcases mul_eq_zero.mp hmul with h | h
    · left; exact congrArg Subtype.val (sub_eq_zero.mp h)
    · right; exact congrArg Subtype.val (eq_neg_of_add_eq_zero_left h)
  rcases hpm with h | h
  · left
    exact fixes (toRatAlgEquiv e) h
  · right
    let f : Clf q ≃+* Clf q := e.trans (involuteEquiv : Clf q ≃ₐ[ℚ] Clf q).toRingEquiv
    have hf : (toRatAlgEquiv f) ω = ω := by
      change involute (e ω) = ω
      rw [h, map_neg, involute_Jelt hr, neg_neg]
    exact fixes (toRatAlgEquiv f) hf

end Clifford

/-! ### Group theory of parts (2) and (3) -/

section Groups

/-- **Last step of the proof of part (2)** (L2867-2869): for a finite abelian group `H`
(`= Cl_C(K)`), `m = 2^k` with `k ≥ 2` (`m = 2^{(r-1)/2}`, `r ≥ 5`) and a set `S ⊆ H` (the
classes `[𝔭]`, `𝔭 ∈ S`), the quotient `H / ⟨H^m, s^{m/2} : s ∈ S⟩` (`= G_C`) is trivial iff
`|H|` is odd. -/
theorem closure_pow_eq_top_iff_odd {H : Type*} [CommGroup H] [Finite H] {k : ℕ} (hk : 2 ≤ k)
    (S : Set H) :
    Subgroup.closure (Set.range (fun x : H => x ^ 2 ^ k) ∪ (fun s => s ^ 2 ^ (k - 1)) '' S) = ⊤ ↔
      Odd (Nat.card H) := by
  constructor
  · intro htop
    -- the generators are squares, so squaring is surjective
    have hle : Subgroup.closure (Set.range (fun x : H => x ^ 2 ^ k) ∪
        (fun s => s ^ 2 ^ (k - 1)) '' S) ≤ (powMonoidHom 2 : H →* H).range := by
      rw [Subgroup.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨s, -, rfl⟩)
      · refine ⟨x ^ 2 ^ (k - 1), ?_⟩
        simp only [powMonoidHom_apply, ← pow_mul]
        congr 1; rw [← pow_succ]; congr 1; omega
      · refine ⟨s ^ 2 ^ (k - 2), ?_⟩
        simp only [powMonoidHom_apply, ← pow_mul]
        congr 1; rw [← pow_succ]; congr 1; omega
    have hsurj : Function.Surjective (powMonoidHom 2 : H →* H) := by
      rw [← MonoidHom.range_eq_top]; exact top_le_iff.mp (htop ▸ hle)
    have hinj : Function.Injective (powMonoidHom 2 : H →* H) :=
      Finite.injective_iff_surjective.mpr hsurj
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hx1 : x ≠ 1 := by rintro rfl; simp at hx
    apply hx1
    apply hinj
    simp [← hx, pow_orderOf_eq_one]
  · intro hodd
    have hcop : (Nat.card H).Coprime (2 ^ k) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
    rw [eq_top_iff]
    intro x _
    apply Subgroup.subset_closure
    left
    exact ⟨(powCoprime hcop).symm x, (powCoprime hcop).apply_symm_apply x⟩

/-- **Last line of the proof of part (3)** (L2886): the involution `x ↦ -x` of a finite abelian
group `G` has `½(|G| + |G[2]|)` orbits, `G[2] = {x | 2x = 0}`. The orbits are those of the
action of `ℤˣ = {±1}`. -/
theorem two_mul_card_orbits_neg (G : Type*) [AddCommGroup G] [Finite G] :
    2 * Nat.card (MulAction.orbitRel.Quotient ℤˣ G) =
      Nat.card G + Nat.card {x : G // 2 • x = 0} := by
  classical
  have := Fintype.ofFinite G
  have : Fintype (MulAction.orbitRel.Quotient ℤˣ G) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group ℤˣ G
  have hU : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or u]
  rw [hU, Finset.sum_pair (by decide), Fintype.card_units_int] at hB
  have h1 : Fintype.card (MulAction.fixedBy G (1 : ℤˣ)) = Fintype.card G := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => by simp))]
  have h2 : Fintype.card (MulAction.fixedBy G (-1 : ℤˣ)) =
      Nat.card {x : G // 2 • x = 0} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [MulAction.mem_fixedBy, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
      two_nsmul, neg_eq_iff_add_eq_zero, add_comm]
  rw [h1, h2] at hB
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [hB, mul_comm]

/-- **"In particular" of part (3)**, arithmetic: the number `½(|G| + |G[2]|)` of orbits of
`x ↦ -x` equals `|G|` iff every element of `G` has order at most `2`. -/
theorem card_orbits_neg_eq_card_iff (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (MulAction.orbitRel.Quotient ℤˣ G) = Nat.card G ↔ ∀ x : G, 2 • x = 0 := by
  have h := two_mul_card_orbits_neg G
  have hle : Nat.card {x : G // 2 • x = 0} ≤ Nat.card G := Finite.card_subtype_le _
  constructor
  · intro heq x
    have hc : Nat.card {x : G // 2 • x = 0} = Nat.card G := by omega
    by_contra hx
    exact absurd hc (Finite.card_subtype_lt (p := fun y : G => 2 • y = 0) hx).ne
  · intro hall
    have hc : Nat.card {x : G // 2 • x = 0} = Nat.card G :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    omega

end Groups

end CliffAuto.Orders.MaximalOrdersUnique
