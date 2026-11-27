import Mathlib
import CliffAuto.BlackBox.Reiner
import CliffAuto.Orders.MaximalOrdersProduct

/-!
# `prop:maximal-orders-unique` from Reiner black boxes (PARTIAL)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2704). NIGHT-QUEUE item 69.

Every result here takes some of the black-box `Prop`s of `CliffAuto.BlackBox.Reiner` as explicit
hypotheses (`hRN`, `hCE`, `hWD`, `hMul`, `hE`, `hS`, `hZ`). No axiom is added: plugging in
proofs of those `Prop`s gives unconditional theorems.

## Derived

* **Part (1), all cases** (tex L2617; proof L2670-2673), `maximal_orders_unique_part1`: for
  `r > 3` even, or `r` odd with `δ` a square, any two maximal orders of `C = Clf q` are
  conjugate. Uses only `ReducedNormExists`, `ConnectingLatticeExists`, `EichlerConjugacy`.
  Proved ingredients: `isMaximalOFOrder_rat_iff` (over `ℚ`, maximal `𝓞_ℚ`-orders are the
  maximal orders of `Orders/Basic`), `rayClassGroup_rat_eq_one` (`Cl_A(ℤ)` is trivial: positive
  generators, from `Rat.classNumber_eq`), `maxOrdersConj_of_reiner_rat` (every central simple
  `ℚ`-algebra of dimension `≠ 4` has all maximal orders conjugate), then `CSA2` (centrality,
  simplicity, dimensions `2^r`, `2^{r-1}`, `C ≅ C₊ × C₊`) and `MaximalOrdersProduct`
  (Reiner 10.5 for products, proved there). This removes the split hypotheses of
  `MaximalOrdersMatrix.maximal_orders_unique_split` / `MaximalOrdersProduct`.
* **Part (2), abstract bijection** (proof L2641-2668), `conjClasses_bijection_of_reiner`
  (any central simple `A` over a number field `F` with the Eichler condition) and
  `maximal_orders_part2_abstract` (`C`, `r > 3` odd, `δ` not a square, any number field `K` over
  which `C` is central): fixing a maximal order `Λ`, `Λ' ↦ d(Λ, Λ')` is well defined, is the class
  of `Nrd(M)` for every connecting lattice `M`, separates exactly the conjugacy classes, and is
  onto `Cl_C(𝓞_K)/H_C` (`EichlerGroup K (Clf q) n`). `maxOrdersConj_iff_of_reiner`: all maximal
  orders conjugate iff that group is trivial. The Eichler condition for `C` is proved
  (`finrank_rat_le_two`: `[K:ℚ] ≤ 2`, so `[C:K] ≥ 2^{r-1} > 4`).

## Not derived (remaining gaps)

* Part (2), identification `Cl_C(𝓞_K)/H_C = G_C` (L2675-2683): needs (a) `m_𝔭 ∣ 2` (Reiner
  32.19) and `m_𝔭 = 2 ⇔ 𝔭 ∈ S` (Reiner 31.9), (b) both real places of `K` ramify in `C` iff
  `s₊ - s₋ ≡ 3 mod 8` (classification of real Clifford algebras and the parity involution), so
  that `Cl_C(𝓞_K)` is the narrow or the wide class group; and a Lean `G_C`. Hence also the
  "in particular: iff `|Cl_C(K)|` odd" (whose group-theoretic last step is
  `MaximalOrdersUnique.closure_pow_eq_top_iff_odd`) is not yet assembled.
* Part (3) (L2687-2704): the reduction to "`Λ₂` conjugate to `Λ₁` or `α(Λ₁)`" is
  `OrderIsoExtends.nonempty_ringEquiv_iff_odd`, and the orbit count is
  `MaximalOrdersUnique.two_mul_card_orbits_neg`; still missing are `Nrd(α M) = σ(Nrd M)`
  (needs `nrd ∘ α = σ ∘ nrd`), `σ = -1` on `G_C` (`𝔞 σ(𝔞) = N(𝔞)𝓞_K`), and the construction of a
  maximal `Λ` with `d(Λ, α Λ) = 0` (local maximal orders, Reiner 5.3, 11.6, 12.8, 14.3).

## Divergences

* Conventions as in `MaximalOrdersProduct`: `C = Clf q = CliffordAlgebra (-q)`, orthogonal basis
  `b` with `q (b j) ≠ 0`, `δ = Jscalar q b`; conjugacy is `innerAut u '' Λ₁ = Λ₂` or
  `Λ₂ = Λ₁.map (innerAut w)`.
* In part (2) the centre is an abstract number field `K` with `[Algebra K (Clf q)]` and
  `[Algebra.IsCentral K (Clf q)]` (for instance `ℚ(√δ)` acting through `ω`), not
  `Subalgebra.center` itself (avoids an instance diamond on `ℚ`-structures).
* `Cl_C(𝓞_K)/H_C` is Reiner's group of `CliffAuto.BlackBox.Reiner`, not the tex's `G_C`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-16, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersFromReiner

open NumberField Module CliffAuto.BlackBox.Reiner CliffAuto.Orders nonZeroDivisors
open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open CliffAuto.Orders.MaximalOrdersInner (innerAut finiteDimensional_clf)
open CliffAuto.Orders.MaximalOrdersMatrix (mem_map_innerAut)
open CliffAuto.Orders.MaximalOrdersProduct (MaxOrdersConj maxOrdersConj_prod
  maxOrdersConj_of_algEquiv)

universe u v

/-! ### Conjugacy -/

theorem isConjBy_iff {A : Type*} [Ring A] (w : Aˣ) (Λ₁ Λ₂ : Subring A) :
    IsConjBy w Λ₁ Λ₂ ↔ Λ₂ = Λ₁.map (innerAut w : A →+* A) := by
  constructor
  · intro h
    ext x
    rw [h x, mem_map_innerAut]
  · rintro rfl x
    rw [mem_map_innerAut]

theorem eichlerCondition_of_finrank_ne_four {F : Type u} [Field F] [NumberField F]
    {A : Type v} [Ring A] [Algebra F A] (h : finrank F A ≠ 4) : EichlerCondition F A :=
  fun h' => h h'.1

/-! ### `F = ℚ` -/

section Rat

variable {A : Type v} [Ring A] [Algebra ℚ A]

theorem ringOfIntegers_rat_eq_int (c : 𝓞 ℚ) : ∃ z : ℤ, (c : ℚ) = z := by
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (RingOfIntegers.isIntegral_coe c)
  exact ⟨z, by simpa using hz.symm⟩

theorem algebraMap_ringOfIntegers_rat_mem (Λ : Subring A) (c : 𝓞 ℚ) :
    algebraMap ℚ A (c : ℚ) ∈ Λ := by
  obtain ⟨z, hz⟩ := ringOfIntegers_rat_eq_int c
  rw [hz, map_intCast]
  exact intCast_mem Λ z

theorem span_eq_top_iff_adjoin_eq_top (Λ : Subring A) :
    Submodule.span ℚ (Λ : Set A) = ⊤ ↔ Algebra.adjoin ℚ (Λ : Set A) = ⊤ := by
  rw [← Algebra.toSubmodule_eq_top, Algebra.adjoin_eq_span]
  have : (Submonoid.closure (Λ : Set A) : Set A) = Λ :=
    congrArg SetLike.coe (Submonoid.closure_eq Λ.toSubmonoid)
  rw [this]

/-- Over `ℚ`, an `𝓞_ℚ`-order is the same thing as an order in the sense of `Orders.IsOrder`. -/
theorem isOFOrder_rat_iff (Λ : Subring A) : IsOFOrder ℚ Λ ↔ IsOrder Λ := by
  constructor
  · rintro ⟨⟨hfg, -, hspan⟩, -⟩
    exact ⟨hfg, (span_eq_top_iff_adjoin_eq_top Λ).1 hspan⟩
  · rintro ⟨hfg, had⟩
    exact ⟨⟨hfg, fun c x hx => Λ.mul_mem (algebraMap_ringOfIntegers_rat_mem Λ c) hx,
      (span_eq_top_iff_adjoin_eq_top Λ).2 had⟩, algebraMap_ringOfIntegers_rat_mem Λ⟩

theorem isMaximalOFOrder_rat_iff (Λ : Subring A) : IsMaximalOFOrder ℚ Λ ↔ IsMaximalOrder Λ := by
  simp only [IsMaximalOFOrder, IsMaximalOrder, isOFOrder_rat_iff]

/-- The ray class group of `ℚ` (for any set of real places) is trivial: every fractional ideal
of `𝓞_ℚ` has a positive generator (manuscript, proof of (1)). -/
theorem rayClassGroup_rat_eq_one (T : Set (InfinitePlace ℚ)) (g : RayClassGroup ℚ T) :
    g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H I =>
  rw [QuotientGroup.eq_one_iff]
  have : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)).1
    inferInstance
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact I.ne_zero (by rw [hx]; simp)
  refine ⟨Units.mk0 |x| (abs_ne_zero.2 hx0), ?_, ?_⟩
  · intro w _ hw
    have : InfinitePlace.embedding_of_isReal hw = Rat.castHom ℝ := RingHom.ext_rat _ _
    simp [this, hx0]
  · rw [toPrincipalIdeal_eq_iff, Units.val_mk0, hx]
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, FractionalIdeal.spanSingleton_eq_spanSingleton]
      exact ⟨-1, by simp⟩

theorem eichlerGroup_rat_eq_one (n : ℕ) (g : EichlerGroup ℚ A n) : g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H x => rw [rayClassGroup_rat_eq_one _ x]; rfl

/-- **Part (1) for a central simple `ℚ`-algebra** (proof of `prop:maximal-orders-unique` (1),
L2670-2673): if `A` is central simple over `ℚ` of dimension `≠ 4`, all maximal orders of `A` are
conjugate. From the black boxes `ReducedNormExists`, `ConnectingLatticeExists`,
`EichlerConjugacy`. -/
theorem maxOrdersConj_of_reiner_rat (hRN : ReducedNormExists.{0, v})
    (hCE : ConnectingLatticeExists.{0, v}) (hE : EichlerConjugacy.{0, v})
    (A : Type v) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [Algebra.IsCentral ℚ A]
    [IsSimpleRing A] (h4 : finrank ℚ A ≠ 4) : MaxOrdersConj A := by
  intro Λ₁ Λ₂ h₁ h₂
  obtain ⟨n, nrd, hn, hnrd⟩ := hRN ℚ A
  rw [← isMaximalOFOrder_rat_iff] at h₁ h₂
  obtain ⟨g, hg⟩ := hCE ℚ A n nrd hn hnrd Λ₁ Λ₂ h₁ h₂
  rw [eichlerGroup_rat_eq_one n g] at hg
  obtain ⟨w, hw⟩ := (hE ℚ A (eichlerCondition_of_finrank_ne_four h4) n nrd hn hnrd Λ₁ Λ₂ h₁
    h₂).1 hg
  exact ⟨w, (isConjBy_iff w Λ₁ Λ₂).1 hw⟩

end Rat

/-! ### Part (1) for the Clifford algebra -/

section CliffordOne

variable {W : Type v} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

theorem two_pow_ne_four {k : ℕ} (hk : 2 < k) : 2 ^ k ≠ 4 := by
  have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem maxOrdersConj_clf_even (hRN : ReducedNormExists.{0, v})
    (hCE : ConnectingLatticeExists.{0, v}) (hE : EichlerConjugacy.{0, v})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Even r) (hr3 : 3 < r) :
    MaxOrdersConj (Clf q) := by
  have := finiteDimensional_clf (q := q) b
  have := isCentral_of_even two_ne_zero hb hnd hr
  have := isSimpleRing_of_even two_ne_zero hb hnd hr
  refine maxOrdersConj_of_reiner_rat hRN hCE hE _ ?_
  rw [finrank_clf q b, Fintype.card_fin]
  exact two_pow_ne_four (by omega)

theorem maxOrdersConj_clf_odd_square (hRN : ReducedNormExists.{0, v})
    (hCE : ConnectingLatticeExists.{0, v}) (hE : EichlerConjugacy.{0, v})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r) {s : ℚ}
    (hs : Jscalar q b = s ^ 2) : MaxOrdersConj (Clf q) := by
  obtain ⟨k, rfl⟩ := hr
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  have := isCentral_even_of_odd two_ne_zero hb hnd (odd_two_mul_add_one k)
  have := isSimpleRing_even_of_odd two_ne_zero hb hnd (even_two_mul k)
  have hplus : MaxOrdersConj (CliffordAlgebra.even (-q)) := by
    refine maxOrdersConj_of_reiner_rat hRN hCE hE _ ?_
    rw [finrank_even hb hnd]
    exact two_pow_ne_four (by omega)
  obtain ⟨φ⟩ := nonempty_equiv_prod two_ne_zero hb hnd (even_two_mul k) hs
  exact maxOrdersConj_of_algEquiv φ (maxOrdersConj_prod hplus hplus)

/-- **`prop:maximal-orders-unique` (1)** (tex L2617): if `r > 3` is even, or `r` is odd and
`δ` is a square in `ℚ`, then all maximal orders of `C = Clf(q)` are conjugate. Derived from the
black boxes `ReducedNormExists`, `ConnectingLatticeExists`, `EichlerConjugacy` of
`CliffAuto.BlackBox.Reiner`. -/
theorem maximal_orders_unique_part1 (hRN : ReducedNormExists.{0, v})
    (hCE : ConnectingLatticeExists.{0, v}) (hE : EichlerConjugacy.{0, v})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr3 : 3 < r)
    (hcase : Even r ∨ (Odd r ∧ ∃ s : ℚ, Jscalar q b = s ^ 2))
    {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ := by
  have hC : MaxOrdersConj (Clf q) := by
    rcases hcase with hr | ⟨hr, s, hs⟩
    · exact maxOrdersConj_clf_even hRN hCE hE hb hnd hr hr3
    · exact maxOrdersConj_clf_odd_square hRN hCE hE hb hnd hr hr3 hs
  obtain ⟨u, hu⟩ := hC Λ₁ Λ₂ h₁ h₂
  exact ⟨u, by rw [hu, Subring.coe_map]; rfl⟩

end CliffordOne

/-! ### Part (2): the abstract bijection -/

section General

/-- **Proof of `prop:maximal-orders-unique`, "The invariant", "Injectivity", "Surjectivity"
(L2641-2668), assembled from the black boxes.** For a central simple algebra `A` over a number
field `F` satisfying the Eichler condition, and a fixed maximal order `Λ` (in the sense of
`Orders.IsMaximalOrder`, i.e. a maximal `ℤ`-order), there is a reduced norm `nrd` of degree `n` and
a map `d` from maximal orders to `Cl_A(𝓞_F) / H_A` such that `d Λ'` is the class of `Nrd(M)` for
every lattice `M` with left order `Λ` and right order `Λ'`, `d Λ₁ = d Λ₂` iff `Λ₂` is conjugate to
`Λ₁`, and `d` is onto. That is: `d` induces a bijection from conjugacy classes of maximal orders
onto `Cl_A(𝓞_F) / H_A`. -/
theorem conjClasses_bijection_of_reiner (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v}) (hZ : MaximalOrdersOverCentre.{u, v})
    (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : A → F), finrank F A = n ^ 2 ∧ IsReducedNorm F n nrd ∧
      ∃ d : {Λ' : Subring A // IsMaximalOrder Λ'} → EichlerGroup F A n,
        (∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'}, ∀ g : EichlerGroup F A n,
          NrdClass F n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring A // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : Aˣ, Λ₂.1 = Λ₁.1.map (innerAut w : A →+* A)) ∧
        Function.Surjective d := by
  obtain ⟨n, nrd, hn, hnrd⟩ := hRN F A
  have hmax : ∀ Λ' : Subring A, IsMaximalOrder Λ' → IsMaximalOFOrder F Λ' :=
    fun Λ' h => (hZ F A Λ').1 h
  have hΛF := hmax Λ hΛ
  have hex : ∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'},
      ∃ g : EichlerGroup F A n, NrdClass F n nrd Λ Λ'.1 g :=
    fun Λ' => hCE F A n nrd hn hnrd Λ Λ'.1 hΛF (hmax _ Λ'.2)
  choose d hd using hex
  refine ⟨n, nrd, hn, hnrd, d, ?_, ?_, ?_⟩
  · intro Λ' g
    constructor
    · intro hg
      exact hWD F A n nrd hn hnrd Λ Λ'.1 hΛF (hmax _ Λ'.2) g (d Λ') hg (hd Λ')
    · rintro rfl
      exact hd Λ'
  · intro Λ₁ Λ₂
    have h₁ := hmax _ Λ₁.2
    have h₂ := hmax _ Λ₂.2
    obtain ⟨h, hh⟩ := hCE F A n nrd hn hnrd Λ₁.1 Λ₂.1 h₁ h₂
    have hcomp := hMul F A n nrd hn hnrd Λ Λ₁.1 Λ₂.1 hΛF h₁ h₂ (d Λ₁) h (hd Λ₁) hh
    have hd2 : d Λ₁ * h = d Λ₂ :=
      hWD F A n nrd hn hnrd Λ Λ₂.1 hΛF h₂ _ _ hcomp (hd Λ₂)
    have key := hE F A hEc n nrd hn hnrd Λ₁.1 Λ₂.1 h₁ h₂
    have key' : (∃ w : Aˣ, Λ₂.1 = Λ₁.1.map (innerAut w : A →+* A)) ↔
        NrdClass F n nrd Λ₁.1 Λ₂.1 1 := by
      rw [key]
      exact exists_congr fun w => (isConjBy_iff w _ _).symm
    rw [key']
    constructor
    · intro heq
      have h1 : h = 1 := by
        rw [← heq] at hd2
        exact mul_eq_left.mp hd2
      rwa [h1] at hh
    · intro h1
      have : h = 1 := hWD F A n nrd hn hnrd Λ₁.1 Λ₂.1 h₁ h₂ h 1 hh h1
      rw [← hd2, this, mul_one]
  · intro g
    obtain ⟨Λ', hΛ', hg⟩ := hS F A n nrd hn hnrd Λ hΛF g
    have hZ' : IsMaximalOrder Λ' := (hZ F A Λ').2 hΛ'
    exact ⟨⟨Λ', hZ'⟩, (hWD F A n nrd hn hnrd Λ Λ' hΛF hΛ' _ _ (hd ⟨Λ', hZ'⟩) hg)⟩

/-- **"In particular"** (abstract form): with a maximal order `Λ`, all maximal orders of `A` are
conjugate iff `Cl_A(𝓞_F) / H_A` is trivial. -/
theorem maxOrdersConj_iff_of_reiner (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v}) (hZ : MaximalOrdersOverCentre.{u, v})
    (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : A → F), finrank F A = n ^ 2 ∧ IsReducedNorm F n nrd ∧
      (MaxOrdersConj A ↔ ∀ g : EichlerGroup F A n, g = 1) := by
  obtain ⟨n, nrd, hn, hnrd, d, -, hconj, hsurj⟩ :=
    conjClasses_bijection_of_reiner hRN hCE hWD hMul hE hS hZ F A hEc Λ hΛ
  refine ⟨n, nrd, hn, hnrd, ?_⟩
  have hall : MaxOrdersConj A ↔ ∀ Λ₁ Λ₂ : {Λ' : Subring A // IsMaximalOrder Λ'}, d Λ₁ = d Λ₂ := by
    constructor
    · intro h Λ₁ Λ₂
      exact (hconj Λ₁ Λ₂).2 (h Λ₁.1 Λ₂.1 Λ₁.2 Λ₂.2)
    · intro h Λ₁ Λ₂ h₁ h₂
      exact (hconj ⟨Λ₁, h₁⟩ ⟨Λ₂, h₂⟩).1 (h _ _)
  rw [hall]
  constructor
  · intro h g
    obtain ⟨Λ₁, rfl⟩ := hsurj g
    obtain ⟨Λ₂, h1⟩ := hsurj 1
    rw [← h1]
    exact h _ _
  · intro h Λ₁ Λ₂
    rw [h (d Λ₁), h (d Λ₂)]

end General

/-! ### Part (2) for the Clifford algebra: `r` odd, `δ` not a square -/

section CliffordTwo

open Polynomial

variable {W : Type v} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W}

/-- A field `K` over which `C` is central has `[K : ℚ] ≤ 2` (it embeds in `Z(C) ≅ ℚ[t]/(t²-δ)`). -/
theorem finrank_rat_le_two (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) (K : Type u) [Field K] [NumberField K] [Algebra K (Clf q)] :
    finrank ℚ K ≤ 2 := by
  have := finiteDimensional_clf (q := q) b
  have := isSimpleRing_of_odd two_ne_zero hb hnd hr hδ
  let f : K →ₗ[ℚ] Subalgebra.center ℚ (Clf q) :=
    LinearMap.codRestrict (Subalgebra.center ℚ (Clf q)).toSubmodule
      (algebraMap K (Clf q)).toRatAlgHom.toLinearMap
      (fun k : K => (Subalgebra.mem_center_iff (R := ℚ)).2 fun y => (Algebra.commutes (R := K) (A := Clf q) k y).symm)
  have hf : Function.Injective f := fun x y hxy =>
    (algebraMap K (Clf q)).injective (congrArg Subtype.val hxy)
  have h2 : finrank ℚ (Subalgebra.center ℚ (Clf q)) = 2 := by
    rw [← (centerEquivAdjoinRoot two_ne_zero hb hnd hr).toLinearEquiv.finrank_eq,
      (AdjoinRoot.powerBasis' (monic_g (Jscalar q b))).finrank]
    simp
  rw [← h2]
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- **`prop:maximal-orders-unique` (2), abstract form** (tex L2618-2624; proof L2641-2668 and
L2675-2678 up to the identification `Cl_C(𝓞_K) / H_C = G_C`): for `r > 3` odd and `δ` not a
square, and any number field `K` over which `C` is central (e.g. `K = Z(C) = ℚ(ω)`), fixing a
maximal order `Λ`, the class of `Nrd(Λ-to-Λ' lattice)` in `Cl_C(𝓞_K) / H_C` induces a bijection
from conjugacy classes of maximal orders of `C` onto `Cl_C(𝓞_K) / H_C`
(`EichlerGroup K (Clf q) n`). -/
theorem maximal_orders_part2_abstract (hRN : ReducedNormExists.{u, v})
    (hCE : ConnectingLatticeExists.{u, v}) (hWD : NrdClassWellDefined.{u, v})
    (hMul : NrdClassMul.{u, v}) (hE : EichlerConjugacy.{u, v})
    (hS : NrdClassSurjective.{u, v}) (hZ : MaximalOrdersOverCentre.{u, v})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b)
    (K : Type u) [Field K] [NumberField K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → EichlerGroup K (Clf q) n,
        (∀ Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}, ∀ g : EichlerGroup K (Clf q) n,
          NrdClass K n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d := by
  have := finiteDimensional_clf (q := q) b
  have := isSimpleRing_of_odd two_ne_zero hb hnd hr hδ
  have : IsScalarTower ℚ K (Clf q) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K (Clf q) := Module.Finite.of_restrictScalars_finite ℚ K (Clf q)
  refine conjClasses_bijection_of_reiner hRN hCE hWD hMul hE hS hZ K (Clf q) ?_ Λ hΛ
  refine eichlerCondition_of_finrank_ne_four fun h4 => ?_
  have hK := finrank_rat_le_two hb hnd hr hδ K
  have hmul := Module.finrank_mul_finrank ℚ K (Clf q)
  rw [finrank_clf q b, Fintype.card_fin, h4] at hmul
  have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CliffordTwo

end CliffAuto.Orders.MaximalOrdersFromReiner
