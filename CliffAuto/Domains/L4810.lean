import CliffAuto.Orders.Basic

/-!
# `L4810-theorem`: Jordan–Zassenhaus and finiteness of `Cl(O)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
theorem at L4810-4814 (`[Jordan-Zassenhaus {\cite[Theorem 26.4]{Reiner1975}}]`), with the
definitions it uses: order (L2290, `CliffAuto.Orders.IsOrder`), `O`-lattice and fractional
ideal (L4793-4797), and the left ideal class set `Cl(O)` (L4801-4805).

Main declarations: `jordan_zassenhaus` (the printed theorem), `JZStatement` (its first
sentence), `finite_classSet_of_jz` (the second sentence, deduced from the first, proved).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains.L4810

open Module CliffAuto.Orders

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- First sentence of the theorem for the order `O`: for every `r`, there are only finitely
many isomorphism classes of left `O`-lattices of `ℤ`-rank `r`. An `O`-lattice is a left
`O`-module that is finitely generated and free (= projective, = torsion-free) over `ℤ`, as in
Reiner §26; the classes are represented by a finite family `N` of `O`-modules. -/
def JZStatement (O : Subring A) : Prop :=
  ∀ r : ℕ, ∃ (ι : Type) (_ : Finite ι) (N : ι → ModuleCat.{0} O),
    ∀ (M : Type) [AddCommGroup M] [Module O M], Module.Finite ℤ M → Module.Free ℤ M →
      Module.finrank ℤ M = r → ∃ i, Nonempty (M ≃ₗ[O] N i)

/-- Fractional ideals (L4796): full left `O`-lattices in `K = A`, i.e. finitely generated left
`O`-submodules `L ⊆ A` with `ℚ L = A`. -/
def FracIdeal (O : Subring A) : Type :=
  {I : Submodule O A // I.FG ∧ Submodule.span ℚ (I : Set A) = ⊤}

/-- The equivalence defining `Cl(O)` (L4802): `I = J a` for some `a ∈ U(K)`. -/
def UnitEquiv (I J : Set A) : Prop := ∃ a : A, IsUnit a ∧ I = (· * a) '' J

/-- The left ideal class set `Cl(O)` (L4801-4805). -/
def ClassSet (O : Subring A) : Type :=
  Quot (fun I J : FracIdeal O => UnitEquiv (I.1 : Set A) (J.1 : Set A))

/-- An order spans `A` over `ℚ`. -/
theorem span_order_eq_top {O : Subring A} (hO : IsOrder O) :
    Submodule.span ℚ (O : Set A) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  have hx : x ∈ Algebra.adjoin ℚ (O : Set A) := by rw [hO.2]; trivial
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  refine (Submodule.span_le.2 ?_) hx
  have hcl : Submonoid.closure (O : Set A) ≤ O.toSubmonoid :=
    Submonoid.closure_le.2 subset_rfl
  exact fun y hy => Submodule.subset_span (hcl hy)

/-- Clearing denominators: if an additive subgroup `S` spans `A` over `ℚ`, every `x` has a
positive integer multiple in `S`. -/
theorem exists_nsmul_mem (S : AddSubgroup A) (hS : Submodule.span ℚ (S : Set A) = ⊤) (x : A) :
    ∃ N : ℕ, 0 < N ∧ N • x ∈ S := by
  have hx : x ∈ Submodule.span ℚ (S : Set A) := hS ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨N, hN, hy⟩ := hy
    obtain ⟨M, hM, hz⟩ := hz
    refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ hy _
    · rw [mul_smul]; exact AddSubgroup.nsmul_mem _ hz _
  | smul c y _ hy =>
    obtain ⟨N, hN, hy⟩ := hy
    refine ⟨c.den * N, Nat.mul_pos c.den_pos hN, ?_⟩
    have h : (c.den * N) • (c • y) = c.num • (N • y) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ N, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, smul_smul, Nat.cast_mul]
      congr 1
      rw [mul_right_comm, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
    rw [h]
    exact AddSubgroup.zsmul_mem _ hy _

/-- An isomorphism of fractional ideals is right multiplication by an element of `K`
(the first step of "an isomorphism of fractional ideals induces an automorphism of `K` as a
left `K`-module", L4797). -/
theorem exists_mul_right {O : Subring A} (hO : IsOrder O) {I J : Submodule O A}
    (hJ : Submodule.span ℚ (J : Set A) = ⊤) (e : J ≃ₗ[O] I) :
    ∃ m : ℕ, 0 < m ∧ (m : A) ∈ J ∧ ∃ c : A, ∀ x (hx : x ∈ J), (e ⟨x, hx⟩ : A) = x * c := by
  obtain ⟨m, hm, hmJ⟩ := exists_nsmul_mem J.toAddSubgroup hJ 1
  rw [nsmul_one] at hmJ
  refine ⟨m, hm, hmJ, (m : ℚ)⁻¹ • (e ⟨m, hmJ⟩ : A), fun x hx => ?_⟩
  obtain ⟨N, hN, hNO⟩ := exists_nsmul_mem O.toAddSubgroup (span_order_eq_top hO) x
  have h1 : ((⟨N • x, hNO⟩ : O) • (⟨m, hmJ⟩ : J)) = (N * m) • (⟨x, hx⟩ : J) := by
    apply Subtype.ext
    change (N • x) * (m : A) = (N * m) • x
    rw [smul_mul_assoc, ← Nat.cast_comm, ← nsmul_eq_mul, smul_smul, mul_comm]
  have h2 := congrArg (fun z => (e z : A)) h1
  simp only [map_smul, map_nsmul] at h2
  change (N • x) * (e ⟨m, hmJ⟩ : A) = (N * m) • (e ⟨x, hx⟩ : A) at h2
  have hNm : ((N * m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN hm).ne'
  apply smul_right_injective A hNm
  change ((N * m : ℕ) : ℚ) • (e ⟨x, hx⟩ : A) = ((N * m : ℕ) : ℚ) • (x * ((m : ℚ)⁻¹ • _))
  rw [Nat.cast_smul_eq_nsmul ℚ (N * m) (e ⟨x, hx⟩ : A), ← h2, smul_mul_assoc, mul_smul_comm,
    smul_smul, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), mul_one,
    Nat.cast_smul_eq_nsmul]

/-- Isomorphic fractional ideals are equivalent (L4797): if `J ≅ I` then `I = J a`,
`a ∈ U(K)`. -/
theorem unitEquiv_of_equiv {O : Subring A} (hO : IsOrder O) {I J : Submodule O A}
    (hI : Submodule.span ℚ (I : Set A) = ⊤) (hJ : Submodule.span ℚ (J : Set A) = ⊤)
    (e : J ≃ₗ[O] I) : UnitEquiv (I : Set A) (J : Set A) := by
  obtain ⟨m, hm, hmJ, c, hc⟩ := exists_mul_right hO hJ e
  obtain ⟨m', hm', hmI, c', hc'⟩ := exists_mul_right hO hI e.symm
  have cancel : ∀ k : ℕ, 0 < k → ∀ y z : A, (k : A) * y = (k : A) * z → y = z := by
    intro k hk y z h
    apply smul_right_injective A (Nat.cast_ne_zero.2 hk.ne' : (k : ℚ) ≠ 0)
    simpa [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using h
  have hcc' : c * c' = 1 := by
    apply cancel m hm
    have h := hc' _ (e ⟨m, hmJ⟩).2
    simp only [Subtype.coe_eta, LinearEquiv.symm_apply_apply] at h
    rw [hc m hmJ, mul_assoc] at h
    rw [mul_one, ← h]
  have hc'c : c' * c = 1 := by
    apply cancel m' hm'
    have h := hc _ (e.symm ⟨m', hmI⟩).2
    simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply] at h
    rw [hc' m' hmI, mul_assoc] at h
    rw [mul_one, ← h]
  refine ⟨c, ⟨⟨c, c', hcc', hc'c⟩, rfl⟩, Set.ext fun y => ⟨fun hy => ?_, ?_⟩⟩
  · refine ⟨(e.symm ⟨y, hy⟩ : A), (e.symm ⟨y, hy⟩).2, ?_⟩
    have h := hc _ (e.symm ⟨y, hy⟩).2
    simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨x, hx, rfl⟩
    show x * c ∈ I
    rw [← hc x hx]
    exact (e ⟨x, hx⟩).2

/-- A fractional ideal is an `O`-lattice of `ℤ`-rank at most `dim_ℚ A`. -/
theorem lattice_facts [FiniteDimensional ℚ A] {O : Subring A} (hO : IsOrder O)
    (I : FracIdeal O) :
    Module.Finite ℤ I.1 ∧ Module.Free ℤ I.1 ∧ finrank ℤ I.1 ≤ finrank ℚ A := by
  classical
  have : Module.Finite ℤ O :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg O.toAddSubgroup).2 hO.1)
  have : Module.Finite O I.1 := Module.Finite.iff_fg.2 I.2.1
  have hfin : Module.Finite ℤ I.1 := Module.Finite.trans O I.1
  have : Module.IsTorsionFree ℤ I.1 := ⟨fun r hr x y hxy => by
    have hr0 : r ≠ 0 := hr.ne_zero
    apply Subtype.ext
    have h : ((r • x : I.1) : A) = ((r • y : I.1) : A) := congrArg Subtype.val hxy
    have h' : (r : ℚ) • (x : A) = (r : ℚ) • (y : A) := by
      simpa [Int.cast_smul_eq_zsmul] using h
    exact smul_right_injective A (Int.cast_ne_zero.2 hr0) h'⟩
  have hfree : Module.Free ℤ I.1 := Module.free_of_finite_type_torsion_free'
  refine ⟨hfin, hfree, ?_⟩
  let b := Module.Free.chooseBasis ℤ I.1
  have hZ : LinearIndependent ℤ (fun i => (b i : A)) :=
    b.linearIndependent.map' (I.1.subtype.toAddMonoidHom.toIntLinearMap)
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hQ : LinearIndependent ℚ (fun i => (b i : A)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ
  rw [Module.finrank_eq_card_chooseBasisIndex]
  exact hQ.fintype_card_le_finrank

/-- Second sentence of the theorem, deduced from the first ("As a consequence, `Cl(O)` is a
finite set"). -/
theorem finite_classSet_of_jz [FiniteDimensional ℚ A] {O : Subring A} (hO : IsOrder O)
    (hJZ : JZStatement O) : Finite (ClassSet O) := by
  classical
  choose ι hι N hN using hJZ
  let T := Σ r : Fin (finrank ℚ A + 1), ι r
  have : Finite T := by
    have := fun r : Fin (finrank ℚ A + 1) => hι r
    infer_instance
  have key : ∀ I : FracIdeal O, ∃ t : T, Nonempty (I.1 ≃ₗ[O] N t.1 t.2) := by
    intro I
    obtain ⟨hfin, hfree, hrk⟩ := lattice_facts hO I
    obtain ⟨i, hi⟩ := hN _ I.1 hfin hfree rfl
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hrk⟩, i⟩, hi⟩
  choose f hf using key
  have hT : ∀ t t' : T, t = t' → ∀ I J : FracIdeal O, Nonempty (I.1 ≃ₗ[O] N t.1 t.2) →
      Nonempty (J.1 ≃ₗ[O] N t'.1 t'.2) → Nonempty (I.1 ≃ₗ[O] J.1) := by
    rintro t _ rfl I J ⟨e₁⟩ ⟨e₂⟩
    exact ⟨e₁.trans e₂.symm⟩
  have : Finite (Set.range f) := Subtype.finite
  refine Finite.of_surjective (fun t : Set.range f => Quot.mk _ (Classical.choose t.2)) ?_
  rintro ⟨I⟩
  refine ⟨⟨f I, I, rfl⟩, Quot.sound ?_⟩
  set J := Classical.choose (⟨I, rfl⟩ : ∃ J, f J = f I)
  have hJ : f J = f I := Classical.choose_spec (⟨I, rfl⟩ : ∃ J, f J = f I)
  obtain ⟨e⟩ := hT _ _ hJ.symm I J (hf I) (hf J)
  exact unitEquiv_of_equiv hO J.2.2 I.2.2 e

/-- The first sentence of the theorem: Jordan–Zassenhaus for left `O`-lattices.

NOT PROVED: Reiner, *Maximal Orders*, Theorem 26.4. No version of the Jordan–Zassenhaus
theorem for noncommutative orders is in Mathlib (only the commutative class-group finiteness),
and its proof (geometry of numbers in each simple component) is out of scope here. -/
theorem jz_statement (hA : IsSemisimpleRing A) [FiniteDimensional ℚ A] {O : Subring A}
    (hO : IsOrder O) : JZStatement O := by
  sorry

/-- The unlabelled theorem `[Jordan-Zassenhaus {\cite[Theorem 26.4]{Reiner1975}}]`
(`cliff-revised-revision-01-auto.tex`, L4810-4814):

"If `O` is an order in a semisimple `ℚ`-algebra `K`, then there are only finitely many
isomorphism classes of left `O`-lattices of any given `ℤ`-rank. As a consequence, `Cl(O)` is a
finite set."

Formalization: `K = A` with `[Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]` and
`IsSemisimpleRing A`; `O` an order in the sense of L2290 (`IsOrder`). The first conjunct is
`JZStatement O`, the second is `Finite (ClassSet O)`.

Divergences:
* `[FiniteDimensional ℚ A]` is added explicitly; it follows from `IsOrder O` (the paper's
  algebras are finite-dimensional).
* "Left `O`-lattice" is taken in Reiner's sense (finitely generated over `O` and projective,
  i.e. free, over `ℤ`), not literally as printed at L4793 ("a finitely generated left
  `O`-module"): with torsion allowed the first sentence is false (e.g. the `O`-modules
  `O/pO`, `p` prime, have `ℤ`-rank `0` and are pairwise non-isomorphic). The `ℤ`-rank is
  `Module.finrank ℤ`.
* "Finitely many isomorphism classes" is stated as: there is a finite family of `O`-modules
  such that every lattice of rank `r` (in `Type`) is isomorphic to one of them.
* `Cl(O)` is the quotient of the set of fractional ideals (f.g. left `O`-submodules `I ⊆ A`
  with `ℚ I = A`) by `I ∼ J ⟺ I = J a, a ∈ U(A)`, taken with `Quot`; the relation is not
  proved to be an equivalence here (`CliffAuto.Cusps.unitEquiv_equivalence` does this for
  sets in `Clf q`), and finiteness of `Quot` of the relation implies finiteness of the
  quotient by the generated equivalence.

Status: PARTIAL. The first sentence (`jz_statement`) is a `sorry`; the deduction of the
second from the first (`finite_classSet_of_jz`) is proved, including the paper's remark
(L4797) that isomorphic fractional ideals differ by right multiplication by a unit
(`unitEquiv_of_equiv`). -/
theorem jordan_zassenhaus (hA : IsSemisimpleRing A) [FiniteDimensional ℚ A] {O : Subring A}
    (hO : IsOrder O) : JZStatement O ∧ Finite (ClassSet O) :=
  ⟨jz_statement hA hO, finite_classSet_of_jz hO (jz_statement hA hO)⟩

end CliffAuto.Domains.L4810
