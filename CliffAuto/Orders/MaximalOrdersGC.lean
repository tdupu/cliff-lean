import Mathlib
import CliffAuto.BlackBox.ReinerLocal
import CliffAuto.Orders.MaximalOrdersFromReiner
import CliffAuto.Orders.OrderIsoExtends
import TauCeti.Algebra.CentralSimple.TensorProduct

/-!
# `prop:maximal-orders-unique` (2) and (3) as printed, from Reiner black boxes (PARTIAL)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2704). NIGHT-QUEUE item 74.
Continues `MaximalOrdersFromReiner` (item 69), which gave part (1) and the abstract bijection
onto Reiner's group `Cl_C(𝓞_K) / H_C`. Every result takes the black boxes of
`CliffAuto.BlackBox.Reiner` and `CliffAuto.BlackBox.ReinerLocal` as explicit hypotheses; no axiom
is added (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `maximal_orders_unique_part2` (tex L2618-2623): for `r > 3` odd, `δ` not a square, `K` a number
  field over which `C` is central, and a fixed maximal order `Λ`: a map `d` from maximal orders
  onto the **printed** `G_C` (`GC q b K`), with `d Λ'` the class in `G_C` of `Nrd(M)` for every
  lattice `M` with left order `Λ` and right order `Λ'`, and `d Λ₁ = d Λ₂` iff `Λ₁, Λ₂` are
  conjugate.
* `maximal_orders_conj_iff_odd` (L2624): all maximal orders are conjugate iff `|Cl_C(K)|` is odd.
* `maximal_orders_unique_part3` (L2625): `2 · #(ring-isomorphism classes) = |G_C| + |G_C[2]|`.
* `iso_implies_conj_iff` (L2626): isomorphic maximal orders are always conjugate iff every
  element of `G_C` has order `≤ 2`.

## Proved here (no black box)

* `finite_rayClassGroup`: ray class groups `Cl_T(𝓞_F)` are finite (class group finite, and
  `Fˣ / Fˣ_{T-positive}` finite via sign vectors).
* `closure_primeClasses`: prime classes generate `Cl_T(𝓞_F)` (factorisation of ideals);
  `closure_gens_eq`: then `⟨[𝔭]^{n/m_𝔭}⟩ = ⟨Cl^m, [𝔭]^{m/2} : 𝔭 ∈ S⟩` when `m_𝔭 ∈ {1, 2}`.
* `finrank_rat_eq_two`, `finrank_K_clf`, `degree_eq_mC`: `[K : ℚ] = 2`, `[C : K] = m²`.
* `evenOpEquiv`: `C₊ ≅ C₊ᵒᵖ` (reversion); `tensorMap_bijective`: `K ⊗_ℚ C₊ ≅ C`.
* `localIndex_eq_one_iff`: `m_p(C₊) = 1` iff `C₊ ⊗ ℚ_p` is a matrix algebra over `ℚ_p`.
* `ratPrimeSplits_iff`: for quadratic `K`, `p` splits iff `e(𝔭|p) f(𝔭|p) = 1`
  (fundamental identity `Σ e f = 2`).
* `localIndex_clf`: `m_𝔭(C) = 2` for `𝔭 ∈ S` and `1` otherwise (from the two local black boxes);
  `reinerH_eq_HCsub`, `ramifiedRealPlaces_eq`, `eichlerGroup_equiv_GC`:
  `Cl_C(𝓞_K) / H_C ≅ G_C`, compatibly with classes of ideals.
* `GC_trivial_iff_odd` (with `MaximalOrdersUnique.closure_pow_eq_top_iff_odd`).
* `exists_sigma`: the parity involution `α` is semilinear for a nontrivial `σ ∈ Aut(K)`.
* `part3_setup`: with base point `Λ₀` (`d(Λ₀, αΛ₀) = 0`), `Λ₁ ≅ Λ₂` iff `d Λ₂ = ±d Λ₁`
  (via `OrderIsoExtends.nonempty_ringEquiv_iff_odd`); then the orbit count
  `MaximalOrdersUnique.two_mul_card_orbits_neg`.

## Black boxes used

`BlackBox.Reiner`: `ReducedNormExists`, `ConnectingLatticeExists`, `NrdClassWellDefined`,
`NrdClassMul`, `EichlerConjugacy`, `NrdClassSurjective`, `MaximalOrdersOverCentre`.
`BlackBox.ReinerLocal`: `LocalIndexDvdTwo` (Reiner 32.19), `LocalIndexBaseChange` (Reiner 31.9),
`CliffordRealPlaceRamification` (classification of real Clifford algebras); for part (3) also
`NrdClassSemilinear` (Reiner §9: `nrd ∘ α = σ ∘ nrd`, and `𝔞 σ(𝔞) = N(𝔞)`) and
`CliffordAlphaStableMaximalOrder` (the manuscript's local construction, L2696-2704).

## Divergences

* Conventions of `MaximalOrdersFromReiner`: `C = Clf q = CliffordAlgebra (-q)`, orthogonal basis
  `b`, `d_j = q (b j) ≠ 0`, `δ = Jscalar q b`, `α = CliffordAlgebra.involute`; `W` and `K` live in
  `Type` (universe 0), so the black boxes are used at `.{0, 0}`.
* The centre is an abstract number field `K` with `[Algebra K (Clf q)]`,
  `[Algebra.IsCentral K (Clf q)]` (`[K : ℚ] = 2` is proved).
* "`p` splits in `K`" is `RatPrimeSplits`: every prime of `𝓞_K` over `p` has `e = f = 1`.
  "`C₊ ⊗ ℚ_p` is not a matrix algebra over `ℚ_p`" is `¬ IsSplitAt` (no `M_k(ℚ_p)` for any `k`).
* `Cl_C(K)` is `RayClassGroup K (narrowSet q b K)`: fractional ideals modulo principal ideals
  with a generator positive at all real places if `s₊ - s₋ ≡ 3 mod 8`, at none otherwise.
* Part (2): "the class of `Nrd(ΛΛ')`" is stated for every connecting lattice `M` (that `ΛΛ'` is
  one is Reiner 22.21, inside `ConnectingLatticeExists`; the product lattice is not defined);
  `Nrd(M)` is `Reiner.latticeNrd`. "In particular" assumes a maximal order exists (`hΛ`).
* Part (3): `½(|G_C| + |G_C[2]|)` is stated as `2 · # = |G_C| + |{x | x² = 1}|`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-16, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersGC

open NumberField Module IsDedekindDomain nonZeroDivisors CliffAuto.BlackBox.Reiner
open scoped TensorProduct

universe u

/-! ### Ray class groups of a number field -/

section RayClass

variable (F : Type u) [Field F] [NumberField F]

/-- A nonzero integral ideal as an invertible fractional ideal. -/
noncomputable def idealUnit (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (J : FractionalIdeal (𝓞 F)⁰ F) (FractionalIdeal.coeIdeal_ne_zero.2 hJ)

/-- The subgroup of invertible fractional ideals generated by the nonzero primes. -/
noncomputable def primeSubgroup : Subgroup (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Subgroup.closure (Set.range (primeUnit F))

theorem idealUnit_mem (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) : idealUnit F J hJ ∈ primeSubgroup F := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJ
  | h₂ x hx =>
    have : x = ⊤ := Ideal.isUnit_iff.mp hx
    subst this
    have : idealUnit F ⊤ hJ = 1 := Units.ext (FractionalIdeal.coeIdeal_top _)
    rw [this]; exact one_mem _
  | h₃ a p ha hp ih =>
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hsplit : idealUnit F (p * a) hJ = primeUnit F ⟨p, Ideal.isPrime_of_prime hp, hp0⟩ *
        idealUnit F a ha := by
      apply Units.ext
      rw [Units.val_mul]
      change ((p * a : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = (p : FractionalIdeal (𝓞 F)⁰ F) * a
      exact FractionalIdeal.coeIdeal_mul p a
    rw [hsplit]
    exact mul_mem (Subgroup.subset_closure ⟨_, rfl⟩) (ih ha)

theorem primeSubgroup_eq_top : primeSubgroup F = ⊤ := by
  rw [eq_top_iff]
  intro I _
  obtain ⟨a, J, ha, hI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 F)⁰ F)
  have hJ : J ≠ ⊥ := by
    rintro rfl
    exact I.ne_zero (by rw [hI, FractionalIdeal.coeIdeal_bot, mul_zero])
  have ha' : Ideal.span {a} ≠ ⊥ := by simpa using ha
  have : I = (idealUnit F (Ideal.span {a}) ha')⁻¹ * idealUnit F J hJ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hI]
    change _ = ((Ideal.span {a} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * J
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
  rw [this]
  exact mul_mem (inv_mem (idealUnit_mem F _ _)) (idealUnit_mem F _ _)

/-- **The classes of the prime ideals generate the ray class group** ("the group of fractional
ideals is generated by the prime ideals", L2683). -/
theorem closure_primeClasses (T : Set (InfinitePlace F)) :
    Subgroup.closure (Set.range fun p => (QuotientGroup.mk (primeUnit F p) : RayClassGroup F T)) =
      ⊤ := by
  have h := congrArg (Subgroup.map (QuotientGroup.mk' (rayPrincipal F T))) (primeSubgroup_eq_top F)
  rw [primeSubgroup, MonoidHom.map_closure, ← Set.range_comp,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  exact h

/-- The real places as a type. -/
abbrev RealPlace : Type u := {w : InfinitePlace F // w.IsReal}

/-- The sign vector of `a ∈ Fˣ` at the real places. -/
noncomputable def signVec : Fˣ →* (RealPlace F → SignType) :=
  MonoidHom.pi fun w => (signHom : ℝ →*₀ SignType).toMonoidHom.comp
    ((InfinitePlace.embedding_of_isReal w.2 : F →+* ℝ).toMonoidHom.comp (Units.coeHom F))

omit [NumberField F] in
theorem ker_signVec_le (T : Set (InfinitePlace F)) :
    (signVec F).toHomUnits.ker ≤ positiveSubgroup F T := by
  intro a ha w _ hw
  rw [MonoidHom.mem_ker] at ha
  have h := congrFun (congrArg Units.val ha) ⟨w, hw⟩
  simp only [MonoidHom.coe_toHomUnits, Units.val_one, signVec, MonoidHom.pi_apply,
    Pi.one_apply] at h
  change SignType.sign _ = 1 at h
  exact sign_eq_one_iff.mp h

theorem finite_quotient_ker_signVec : Finite (Fˣ ⧸ (signVec F).toHomUnits.ker) :=
  Finite.of_injective _ (QuotientGroup.kerLift_injective (signVec F).toHomUnits)

/-- **The ray class groups `Cl_T(𝓞_F)` are finite** (for `T = ∅` this is the finiteness of the
class group, Mathlib's `instFintypeClassGroup`). -/
instance finite_rayClassGroup (T : Set (InfinitePlace F)) : Finite (RayClassGroup F T) := by
  set P := (toPrincipalIdeal (𝓞 F) F).range
  have hle : rayPrincipal F T ≤ P := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  set s := P.map (QuotientGroup.mk' (rayPrincipal F T))
  have h1 : Finite (RayClassGroup F T ⧸ s) := by
    have e := (QuotientGroup.quotientQuotientEquivQuotient (rayPrincipal F T) P hle).trans
      (ClassGroup.equiv (R := 𝓞 F) F).symm
    exact Finite.of_equiv _ e.symm.toEquiv
  have h2 : Finite s := by
    let f : Fˣ →* RayClassGroup F T :=
      (QuotientGroup.mk' (rayPrincipal F T)).comp (toPrincipalIdeal (𝓞 F) F)
    have hker : (signVec F).toHomUnits.ker ≤ f.ker := by
      intro a ha
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).2 ⟨a, ker_signVec_le F T ha, rfl⟩
    let g := QuotientGroup.lift _ f hker
    have hsg : s = g.range := by
      rw [show s = f.range from (MonoidHom.range_comp _ _).symm]
      ext x
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨QuotientGroup.mk a, rfl⟩
      · rintro ⟨a, rfl⟩
        induction a using QuotientGroup.induction_on with
        | H a => exact ⟨a, rfl⟩
    have := finite_quotient_ker_signVec F
    rw [hsg]
    exact Set.finite_range g |>.to_subtype
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := s)).symm

end RayClass

/-! ### Group theory: the generators of `H_C` -/

section Gens

variable {G : Type*} [CommGroup G] {ι : Type*}

/-- If the `P i` generate `G`, then the subgroup generated by the `P i ^ k i`, with `k i = m/2`
for `i ∈ S` and `k i = m` otherwise (`m` even), is `⟨G^m, P i ^ {m/2} : i ∈ S⟩` (L2683). -/
theorem closure_gens_eq (P : ι → G) (hP : Subgroup.closure (Set.range P) = ⊤) (S : Set ι)
    {m : ℕ} (hm : Even m) (k : ι → ℕ) (hkS : ∀ i ∈ S, k i = m / 2) (hkS' : ∀ i ∉ S, k i = m) :
    Subgroup.closure {g | ∃ i, g = P i ^ k i} =
      Subgroup.closure (Set.range (fun x : G => x ^ m) ∪ (fun i => P i ^ (m / 2)) '' S) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ S
    · rw [hkS i h]; exact Subgroup.subset_closure (Or.inr ⟨i, h, rfl⟩)
    · rw [hkS' i h]; exact Subgroup.subset_closure (Or.inl ⟨P i, rfl⟩)
  · rw [Subgroup.closure_le]
    set L := Subgroup.closure {g | ∃ i, g = P i ^ k i}
    have hgen : ∀ i, P i ^ k i ∈ L := fun i => Subgroup.subset_closure ⟨i, rfl⟩
    have hpow : ∀ x : G, x ^ m ∈ L := by
      intro x
      have hx : x ∈ Subgroup.closure (Set.range P) := hP ▸ Subgroup.mem_top x
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        by_cases h : i ∈ S
        · have : P i ^ m = (P i ^ k i) ^ 2 := by
            rw [hkS i h, ← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hm)]
          rw [this]
          exact pow_mem (hgen i) 2
        · rw [← hkS' i h]; exact hgen i
      | one => simp
      | mul y z _ _ hy hz => rw [mul_pow]; exact mul_mem hy hz
      | inv y _ hy => rw [inv_pow]; exact inv_mem hy
    rintro _ (⟨x, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hpow x
    · change P i ^ (m / 2) ∈ L
      rw [← hkS i hi]; exact hgen i

end Gens

/-! ### The printed group `G_C` -/

section GC

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.BlackBox.ReinerLocal

variable {W : Type} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) {r : ℕ}
  (b : Module.Basis (Fin r) ℚ W) (K : Type) [Field K] [NumberField K]

/-- The prime `p` of `𝓞_ℚ` below a prime `𝔭` of `𝓞_K`. -/
noncomputable def ratPrimeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := 𝔭.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
    exact Ideal.under_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)

/-- "The rational prime `p` below `𝔭` splits in `K`": every prime of `𝓞_K` over `p` has
ramification index and inertia degree `1` (for quadratic `K`: `p𝓞_K` is a product of two
distinct primes). -/
def RatPrimeSplits (𝔭 : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ Q ∈ (𝔭.asIdeal.under ℤ).primesOver (𝓞 K), Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1

/-- `A ⊗_ℚ ℚ_p` is a matrix algebra over `ℚ_p`. -/
def IsSplitAt (A : Type) [Ring A] [Algebra ℚ A] (p : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∃ k : ℕ, Nonempty (p.adicCompletion ℚ ⊗[ℚ] A ≃ₐ[p.adicCompletion ℚ]
    Matrix (Fin k) (Fin k) (p.adicCompletion ℚ))

/-- The set `S` of L2620: primes `𝔭` of `𝓞_K` over a rational prime `p` which splits in `K` and
at which `C₊ ⊗_ℚ ℚ_p` is not a matrix algebra over `ℚ_p`. -/
def setS : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | RatPrimeSplits K 𝔭 ∧ ¬ IsSplitAt (CliffordAlgebra.even (-q)) (ratPrimeBelow K 𝔭)}

/-- The real places at which positivity is imposed in `Cl_C(K)`: all of them (narrow class
group) if `s₊ - s₋ ≡ 3 mod 8`, none (class group) otherwise (L2619). -/
def narrowSet : Set (InfinitePlace K) :=
  {w | w.IsReal ∧ ((sPlus q b : ℤ) - sMinus q b) % 8 = 3}

/-- `m = 2^{(r-1)/2}`. -/
def mC (r : ℕ) : ℕ := 2 ^ ((r - 1) / 2)

/-- The subgroup `⟨Cl^m, [𝔭]^{m/2} : 𝔭 ∈ S⟩` of a ray class group. -/
noncomputable def HCsub (m : ℕ) (T : Set (InfinitePlace K)) : Subgroup (RayClassGroup K T) :=
  Subgroup.closure (Set.range (fun x : RayClassGroup K T => x ^ m) ∪
    (fun 𝔭 => (QuotientGroup.mk (primeUnit K 𝔭) : RayClassGroup K T) ^ (m / 2)) '' setS q K)

instance (m : ℕ) (T : Set (InfinitePlace K)) : (HCsub q K m T).Normal :=
  Subgroup.normal_of_isMulCommutative _

/-- `Cl_C(K)`: the narrow class group if `s₊ - s₋ ≡ 3 mod 8`, the class group otherwise. -/
abbrev ClC : Type := RayClassGroup K (narrowSet q b K)

/-- **The printed group** `G_C = Cl_C(K) / ⟨Cl_C(K)^m, [𝔭]^{m/2} : 𝔭 ∈ S⟩` (L2621). -/
abbrev GC : Type := ClC q b K ⧸ HCsub q K (mC r) (narrowSet q b K)

/-- The class in `G_C` of a fractional ideal. -/
noncomputable def gcMk : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* GC q b K :=
  (QuotientGroup.mk' _).comp (QuotientGroup.mk' (rayPrincipal K _))

/-- Transport of the quotient along an equality of sets of places. -/
noncomputable def transportEquiv (m : ℕ) {T T' : Set (InfinitePlace K)} (h : T = T') :
    (RayClassGroup K T ⧸ HCsub q K m T) ≃* (RayClassGroup K T' ⧸ HCsub q K m T') := by
  subst h; exact MulEquiv.refl _

theorem transportEquiv_mk (m : ℕ) {T T' : Set (InfinitePlace K)} (h : T = T')
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    transportEquiv q K m h (QuotientGroup.mk (QuotientGroup.mk I)) =
      QuotientGroup.mk (QuotientGroup.mk I) := by
  subst h; rfl

end GC

/-! ### Dimensions, `C₊ ≅ C₊ᵒᵖ`, and `C ≅ K ⊗_ℚ C₊` -/

section Structure

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2 CliffordAlgebra
open CliffAuto.Orders.MaximalOrdersInner (finiteDimensional_clf)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

theorem isScalarTower_clf [Algebra K (Clf q)] : IsScalarTower ℚ K (Clf q) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

/-- A field `K` over which `C` is central is `Z(C)`, so `[K : ℚ] = 2` (L2636-2637). -/
theorem finrank_rat_eq_two (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] : finrank ℚ K = 2 := by
  have := finiteDimensional_clf (q := q) b
  let f : K →ₗ[ℚ] Subalgebra.center ℚ (Clf q) :=
    LinearMap.codRestrict (Subalgebra.center ℚ (Clf q)).toSubmodule
      (algebraMap K (Clf q)).toRatAlgHom.toLinearMap
      (fun k : K => (Subalgebra.mem_center_iff (R := ℚ)).2 fun y =>
        (Algebra.commutes (R := K) (A := Clf q) k y).symm)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => (algebraMap K (Clf q)).injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨z, hz⟩
    have hz' : z ∈ Subalgebra.center K (Clf q) := by
      rw [Subalgebra.mem_center_iff] at hz ⊢; exact hz
    obtain ⟨k, hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hz')
    exact ⟨k, Subtype.ext hk⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq,
    ← (centerEquivAdjoinRoot two_ne_zero hb hnd hr).toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis' (monic_g (Jscalar q b))).finrank]
  simp

theorem finiteDimensional_K_clf (b' : Module.Basis (Fin r) ℚ W) [Algebra K (Clf q)] :
    FiniteDimensional K (Clf q) := by
  have := finiteDimensional_clf (q := q) b'
  have := isScalarTower_clf (q := q) (K := K)
  exact Module.Finite.of_restrictScalars_finite ℚ K (Clf q)

/-- `[C : K] = 2^{2k}` for `r = 2k + 1`. -/
theorem finrank_K_clf {k : ℕ} {b : Module.Basis (Fin (2 * k + 1)) ℚ W} (hb : IsOrthoBasis q b)
    (hnd : ∀ j, q (b j) ≠ 0) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    finrank K (Clf q) = 2 ^ (2 * k) := by
  have := finiteDimensional_clf (q := q) b
  have := isScalarTower_clf (q := q) (K := K)
  have := finiteDimensional_K_clf (q := q) (K := K) b
  have h := Module.finrank_mul_finrank ℚ K (Clf q)
  rw [finrank_rat_eq_two hb hnd (odd_two_mul_add_one k), finrank_clf q b, Fintype.card_fin,
    pow_succ] at h
  omega

/-- The degree `n` with `[C : K] = n²` is `m = 2^{(r-1)/2}`. -/
theorem degree_eq_mC {k : ℕ} {b : Module.Basis (Fin (2 * k + 1)) ℚ W} (hb : IsOrthoBasis q b)
    (hnd : ∀ j, q (b j) ≠ 0) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] {n : ℕ}
    (hn : finrank K (Clf q) = n ^ 2) : n = mC (2 * k + 1) := by
  rw [finrank_K_clf (K := K) hb hnd, pow_mul'] at hn
  have : n = 2 ^ k := Nat.pow_left_injective two_ne_zero hn.symm
  rw [this, mC]
  congr 1
  omega

theorem reverse_mem_even {x : Clf q} (hx : x ∈ CliffordAlgebra.even (-q)) :
    reverse x ∈ CliffordAlgebra.even (-q) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx ⊢
  exact (reverse_mem_evenOdd_iff (-q)).2 hx

variable (q) in
/-- **`C₊ ≅ C₊ᵒᵖ`** via the reversion, so the class of `C₊` in the Brauer group of `ℚ` has order
`≤ 2` (L2636, "tensor product of quaternion algebras"). -/
noncomputable def evenOpEquiv :
    CliffordAlgebra.even (-q) ≃ₐ[ℚ] (CliffordAlgebra.even (-q))ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨reverse (x : Clf q), reverse_mem_even x.2⟩
  invFun y := ⟨reverse (y.unop : Clf q), reverse_mem_even y.unop.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := MulOpposite.unop_injective (Subtype.ext (by simp))
  map_mul' x y := MulOpposite.unop_injective (Subtype.ext (by simp [reverse.map_mul]))
  map_add' x y := MulOpposite.unop_injective (Subtype.ext (by simp))
  commutes' c := MulOpposite.unop_injective (Subtype.ext (by simp [reverse.commutes]))

variable (q K) in
/-- The multiplication map `K ⊗_ℚ C₊ → C`. -/
noncomputable def tensorMap [Algebra K (Clf q)] [IsScalarTower ℚ K (Clf q)] :
    K ⊗[ℚ] CliffordAlgebra.even (-q) →ₐ[K] Clf q :=
  AlgHom.liftEquiv ℚ K (CliffordAlgebra.even (-q)) (Clf q) (CliffordAlgebra.even (-q)).val

/-- **`K ⊗_ℚ C₊ ≅ C`** (L2635: "multiplication is an isomorphism `C₊ ⊗_ℚ ℚ[ω] ≅ C`"), for any
number field `K` over which `C` is central. -/
theorem tensorMap_bijective {k : ℕ} {b : Module.Basis (Fin (2 * k + 1)) ℚ W}
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) [Algebra K (Clf q)]
    [Algebra.IsCentral K (Clf q)] :
    letI := isScalarTower_clf (q := q) (K := K)
    Function.Bijective (tensorMap q K) := by
  let _ := isScalarTower_clf (q := q) (K := K)
  have := finiteDimensional_clf (q := q) b
  have := finiteDimensional_K_clf (q := q) (K := K) b
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  have := isCentral_even_of_odd two_ne_zero hb hnd (odd_two_mul_add_one k)
  have := isSimpleRing_even_of_odd two_ne_zero hb hnd (even_two_mul k)
  have hinj : Function.Injective (tensorMap q K) := by
    refine (IsSimpleRing.injective_ringHom_or_subsingleton_codomain
      (tensorMap q K).toRingHom).resolve_right ?_
    intro h
    exact (one_ne_zero (α := Clf q)) (Subsingleton.elim _ _)
  have hfin : finrank K (K ⊗[ℚ] CliffordAlgebra.even (-q)) = finrank K (Clf q) := by
    rw [Module.finrank_baseChange, finrank_even hb hnd, finrank_K_clf (K := K) hb hnd]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (tensorMap q K).toLinearMap)).mp hinj⟩

end Structure

/-! ### Local indices -/

section Local

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2 CliffordAlgebra
open CliffAuto.BlackBox.ReinerLocal
open CliffAuto.Orders.MaximalOrdersInner (finiteDimensional_clf)

/-- `m_p(A) = 1` iff `A ⊗_ℚ ℚ_p` is a matrix algebra over `ℚ_p`. -/
theorem localIndex_eq_one_iff (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] {n : ℕ}
    (hn : finrank ℚ A = n ^ 2) (p : HeightOneSpectrum (𝓞 ℚ)) :
    localIndex ℚ A n p = 1 ↔ IsSplitAt A p := by
  set Qp := p.adicCompletion ℚ
  have hdef : localIndex ℚ A n p = sInf {m : ℕ | ∃ (D : Type) (_ : DivisionRing D)
      (_ : Algebra Qp D), FiniteDimensional Qp D ∧ finrank Qp D = m ^ 2 ∧
      Nonempty (Qp ⊗[ℚ] A ≃ₐ[Qp] Matrix (Fin (n / m)) (Fin (n / m)) D)} := rfl
  rw [hdef]
  set S := {m : ℕ | ∃ (D : Type) (_ : DivisionRing D)
      (_ : Algebra Qp D), FiniteDimensional Qp D ∧ finrank Qp D = m ^ 2 ∧
      Nonempty (Qp ⊗[ℚ] A ≃ₐ[Qp] Matrix (Fin (n / m)) (Fin (n / m)) D)}
  have h0 : (0 : ℕ) ∉ S := by
    rintro ⟨D, _, _, _, hD, -⟩
    have := Module.finrank_pos (R := Qp) (M := D)
    rw [hD] at this
    simp at this
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Nat.sInf_empty] at h
      exact zero_ne_one h
    have h1 := Nat.sInf_mem hne
    rw [h] at h1
    obtain ⟨D, _, _, _, hD, ⟨e⟩⟩ := h1
    have hbij : Function.Bijective (Algebra.ofId Qp D) := by
      have hinj : Function.Injective (Algebra.ofId Qp D) := (algebraMap Qp D).injective
      refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (Algebra.ofId Qp D).toLinearMap) ?_).mp hinj⟩
      rw [hD, Module.finrank_self]; norm_num
    exact ⟨n / 1, ⟨e.trans (AlgEquiv.mapMatrix (AlgEquiv.ofBijective _ hbij).symm)⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    have hk : k = n / 1 := by
      have h := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_baseChange, hn, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, ← sq] at h
      rw [Nat.div_one]
      exact (Nat.pow_left_injective two_ne_zero h).symm
    have h1 : (1 : ℕ) ∈ S := ⟨Qp, inferInstance, inferInstance, inferInstance,
      by rw [Module.finrank_self]; norm_num,
      ⟨e.trans (Matrix.reindexAlgEquiv Qp Qp (finCongr hk))⟩⟩
    have hle := Nat.sInf_le h1
    have hne : sInf S ≠ 0 := by
      rw [Ne, Nat.sInf_eq_zero]
      rintro (h | h)
      · exact h0 h
      · rw [h] at h1; exact h1
    omega

variable {K : Type} [Field K] [NumberField K]

noncomputable instance (𝔭 : HeightOneSpectrum (𝓞 K)) : Fintype ((𝔭.asIdeal.under ℤ).primesOver (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

/-- The fundamental identity `Σ_{𝔓 | p} e f = [K : ℚ]`. -/
theorem sum_ef (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∑ Q : (𝔭.asIdeal.under ℤ).primesOver (𝓞 K), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ =
      finrank ℚ K := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]

theorem ef_pos (Q : Ideal (𝓞 K)) [Q.IsPrime] : 0 < Q.ramificationIdx ℤ * Q.inertiaDeg ℤ :=
  Nat.mul_pos (Ideal.ramificationIdx_pos (q := Q) (R := ℤ)) (Ideal.inertiaDeg_pos (q := Q) (R := ℤ))

/-- The element `𝔭` of the primes over `𝔭 ∩ ℤ`. -/
def selfOver (𝔭 : HeightOneSpectrum (𝓞 K)) : (𝔭.asIdeal.under ℤ).primesOver (𝓞 K) :=
  ⟨𝔭.asIdeal, 𝔭.isPrime, ⟨rfl⟩⟩

theorem ef_le (𝔭 : HeightOneSpectrum (𝓞 K)) :
    𝔭.asIdeal.ramificationIdx ℤ * 𝔭.asIdeal.inertiaDeg ℤ ≤ finrank ℚ K := by
  rw [← sum_ef 𝔭]
  exact Finset.single_le_sum (f := fun Q : (𝔭.asIdeal.under ℤ).primesOver (𝓞 K) =>
    Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (selfOver 𝔭))

/-- For a quadratic field, `p` splits in `K` iff `K_𝔭 = ℚ_p` (`e(𝔭) f(𝔭) = 1`). -/
theorem ratPrimeSplits_iff (hK : finrank ℚ K = 2) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    RatPrimeSplits K 𝔭 ↔ 𝔭.asIdeal.ramificationIdx ℤ * 𝔭.asIdeal.inertiaDeg ℤ = 1 := by
  constructor
  · intro h
    obtain ⟨he, hf⟩ := h 𝔭.asIdeal (selfOver 𝔭).2
    rw [he, hf]
  · intro h1 Q hQ
    by_cases hQ𝔭 : Q = 𝔭.asIdeal
    · subst hQ𝔭; exact mul_eq_one.mp h1
    · let Q' : (𝔭.asIdeal.under ℤ).primesOver (𝓞 K) := ⟨Q, hQ⟩
      have hne : selfOver 𝔭 ≠ Q' := fun h => hQ𝔭 (congrArg Subtype.val h).symm
      have hsum := sum_ef 𝔭
      have hle := Finset.sum_le_sum_of_subset (f := fun Q : (𝔭.asIdeal.under ℤ).primesOver
        (𝓞 K) => Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ)
        (Finset.subset_univ {selfOver 𝔭, Q'})
      rw [Finset.sum_pair hne, hsum, hK] at hle
      have : Q.IsPrime := hQ.1
      have hpos := ef_pos Q
      change 𝔭.asIdeal.ramificationIdx ℤ * 𝔭.asIdeal.inertiaDeg ℤ +
        Q.ramificationIdx ℤ * Q.inertiaDeg ℤ ≤ 2 at hle
      exact mul_eq_one.mp (by omega)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

theorem local_arith {a c : ℕ} (ha : a ∣ 2) (hc1 : 0 < c) (hc2 : c ≤ 2) :
    (a / Nat.gcd a c = 2 ↔ (c = 1 ∧ a ≠ 1)) ∧ (a / Nat.gcd a c ≠ 2 → a / Nat.gcd a c = 1) := by
  have ha' : a = 1 ∨ a = 2 := (Nat.dvd_prime Nat.prime_two).mp ha
  have hc : c = 1 ∨ c = 2 := by omega
  rcases ha' with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

open Classical in
/-- **Local indices of `C`** (proof of (2), L2676-2677): `m_𝔭 = 2` if `𝔭 ∈ S`, and `m_𝔭 = 1`
otherwise. From the black boxes `LocalIndexDvdTwo` (Reiner 32.19) applied to `C₊ ≅ C₊ᵒᵖ`, and
`LocalIndexBaseChange` (Reiner 31.9) applied to `K ⊗_ℚ C₊ ≅ C`. -/
theorem localIndex_clf (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    {k : ℕ} {b : Module.Basis (Fin (2 * k + 1)) ℚ W} (hb : IsOrthoBasis q b)
    (hnd : ∀ j, q (b j) ≠ 0) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] {n : ℕ}
    (hn : finrank K (Clf q) = n ^ 2) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    localIndex K (Clf q) n 𝔭 = if 𝔭 ∈ setS q K then 2 else 1 := by
  let _ := isScalarTower_clf (q := q) (K := K)
  have := finiteDimensional_clf (q := q) b
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  have := isCentral_even_of_odd two_ne_zero hb hnd (odd_two_mul_add_one k)
  have := isSimpleRing_even_of_odd two_ne_zero hb hnd (even_two_mul k)
  have hK := finrank_rat_eq_two (K := K) hb hnd (odd_two_mul_add_one k)
  have hnp : finrank ℚ (CliffordAlgebra.even (-q)) = n ^ 2 := by
    rw [finrank_even hb hnd, ← finrank_K_clf (K := K) hb hnd, hn]
  set p := ratPrimeBelow K 𝔭
  have hform := hLB K (CliffordAlgebra.even (-q)) (Clf q)
    ⟨AlgEquiv.ofBijective _ (tensorMap_bijective (K := K) hb hnd)⟩ n hnp 𝔭 p rfl
  have hdvd := hLD ℚ (CliffordAlgebra.even (-q)) ⟨evenOpEquiv q⟩ n hnp p
  have hpos := ef_pos (K := K) 𝔭.asIdeal
  have hle := ef_le 𝔭
  rw [hK] at hle
  obtain ⟨h2, h1⟩ := local_arith hdvd hpos hle
  rw [hform]
  have hS : 𝔭 ∈ setS q K ↔ (𝔭.asIdeal.ramificationIdx ℤ * 𝔭.asIdeal.inertiaDeg ℤ = 1 ∧
      localIndex ℚ (CliffordAlgebra.even (-q)) n p ≠ 1) := by
    change RatPrimeSplits K 𝔭 ∧ ¬ IsSplitAt _ p ↔ _
    rw [ratPrimeSplits_iff hK, ← localIndex_eq_one_iff _ hnp]
  split_ifs with h
  · exact h2.2 (hS.1 h)
  · exact h1 (fun h' => h (hS.2 (h2.1 h')))

end Local

/-! ### `Cl_C(𝓞_K) / H_C = G_C` and part (2) -/

section PartTwo

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2 CliffordAlgebra
open CliffAuto.BlackBox.ReinerLocal CliffAuto.Orders.MaximalOrdersFromReiner
open CliffAuto.Orders.MaximalOrdersInner (innerAut finiteDimensional_clf)
open CliffAuto.Orders.MaximalOrdersProduct (MaxOrdersConj)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **The ramified real places** (L2678-2683): `Cl_C(𝓞_K)` is `Cl_C(K)`, i.e. the real places
ramified in `C` are those of `narrowSet` (all if `s₊ - s₋ ≡ 3 mod 8`, none otherwise). From the
black box `CliffordRealPlaceRamification`. -/
theorem ramifiedRealPlaces_eq (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    ramifiedRealPlaces K (Clf q) = narrowSet q b K := by
  ext w
  constructor
  · intro hw
    obtain ⟨hreal, -⟩ := id hw
    exact ⟨hreal, (hR W q r b hb hnd hr hδ K w hreal).1 hw⟩
  · rintro ⟨hreal, h3⟩
    exact (hR W q r b hb hnd hr hδ K w hreal).2 h3

/-- **`H_C = ⟨Cl^m, [𝔭]^{m/2} : 𝔭 ∈ S⟩`** (L2683), from the local indices. -/
theorem reinerH_eq_HCsub (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    {k : ℕ} {b : Module.Basis (Fin (2 * k + 1)) ℚ W} (hb : IsOrthoBasis q b)
    (hnd : ∀ j, q (b j) ≠ 0) (hk : 1 ≤ k) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    {n : ℕ} (hn : finrank K (Clf q) = n ^ 2) :
    reinerH K (Clf q) n = HCsub q K (mC (2 * k + 1)) (ramifiedRealPlaces K (Clf q)) := by
  classical
  have hnm := degree_eq_mC (K := K) hb hnd hn
  have hev : Even (mC (2 * k + 1)) := by
    rw [mC, show (2 * k + 1 - 1) / 2 = k by omega]
    exact Nat.even_pow.2 ⟨even_two, by omega⟩
  have hloc := localIndex_clf (K := K) hLD hLB hb hnd hn
  unfold reinerH HCsub
  refine closure_gens_eq (fun 𝔭 => (QuotientGroup.mk (primeUnit K 𝔭) :
    RayClassGroup K (ramifiedRealPlaces K (Clf q)))) (closure_primeClasses K _) (setS q K) hev
    (fun 𝔭 => n / localIndex K (Clf q) n 𝔭) ?_ ?_
  · intro 𝔭 h𝔭
    show n / localIndex K (Clf q) n 𝔭 = _
    rw [hloc 𝔭]; simp only [h𝔭, ↓reduceIte]; rw [hnm]
  · intro 𝔭 h𝔭
    show n / localIndex K (Clf q) n 𝔭 = _
    rw [hloc 𝔭]; simp only [h𝔭, ↓reduceIte, Nat.div_one]; rw [hnm]

/-- **`Cl_C(𝓞_K) / H_C ≅ G_C`** (L2675-2683), compatibly with the classes of fractional
ideals. From the black boxes `LocalIndexDvdTwo`, `LocalIndexBaseChange`,
`CliffordRealPlaceRamification`. -/
theorem eichlerGroup_equiv_GC (hLD : LocalIndexDvdTwo.{0, 0})
    (hLB : LocalIndexBaseChange.{0, 0}) (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    {n : ℕ} (hn : finrank K (Clf q) = n ^ 2) :
    ∃ e : EichlerGroup K (Clf q) n ≃* GC q b K,
      ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, e (eichlerMk K (Clf q) n I) = gcMk q b K I := by
  have hT := ramifiedRealPlaces_eq (K := K) hR hb hnd hr hδ
  obtain ⟨k, rfl⟩ := hr
  have hH := reinerH_eq_HCsub (K := K) hLD hLB hb hnd (by omega) hn
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hH).trans (transportEquiv q K _ hT), fun I => ?_⟩
  change transportEquiv q K _ hT (QuotientGroup.quotientMulEquivOfEq hH
    (QuotientGroup.mk (QuotientGroup.mk I))) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk, transportEquiv_mk]
  rfl

/-- **`prop:maximal-orders-unique` (2), first assertion, as printed** (tex L2618-2623; proof
L2641-2683). Let `r > 3` be odd, `δ` not a square, and `K` a number field over which `C` is
central (e.g. `K = ℚ(ω)`). Fix a maximal order `Λ`. There is a map `d` from maximal orders to the
printed group `G_C` such that `d Λ'` is the class in `G_C` of `Nrd(M)` for every lattice `M`
with left order `Λ` and right order `Λ'` (for instance `M = ΛΛ'`, Reiner 22.21), `d Λ₁ = d Λ₂`
iff `Λ₁, Λ₂` are conjugate, and `d` is onto: a bijection from the conjugacy classes onto `G_C`.

Black boxes used: the seven of `BlackBox.Reiner` and `LocalIndexDvdTwo`, `LocalIndexBaseChange`,
`CliffordRealPlaceRamification` of `BlackBox.ReinerLocal`. -/
theorem maximal_orders_unique_part2 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
        (∀ (Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}) (M : AddSubgroup (Clf q))
          (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsConnecting K Λ Λ'.1 M →
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = latticeNrd nrd M →
          d Λ' = gcMk q b K I) ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d := by
  obtain ⟨n, nrd, hn, hnrd, d, hd, hconj, hsurj⟩ :=
    maximal_orders_part2_abstract hRN hCE hWD hMul hE hS hZ hb hnd hr hr3 hδ K Λ hΛ
  obtain ⟨e, he⟩ := eichlerGroup_equiv_GC (K := K) hLD hLB hR hb hnd hr hr3 hδ hn
  refine ⟨n, nrd, hn, hnrd, fun Λ' => e (d Λ'), ?_, ?_, ?_⟩
  · intro Λ' M I hM hI
    have : NrdClass K n nrd Λ Λ'.1 (eichlerMk K (Clf q) n I) := ⟨M, hM, I, hI, rfl⟩
    show e (d Λ') = _
    rw [← (hd Λ' _).1 this, he]
  · intro Λ₁ Λ₂
    rw [e.injective.eq_iff]
    exact hconj Λ₁ Λ₂
  · exact e.surjective.comp hsurj

/-- `(∀ g : G ⧸ H, g = 1) ↔ H = ⊤`. -/
theorem forall_eq_one_iff {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    (∀ g : G ⧸ H, g = 1) ↔ H = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    exact (QuotientGroup.eq_one_iff x).1 (h x)
  · rintro rfl g
    induction g using QuotientGroup.induction_on with
    | H x => exact (QuotientGroup.eq_one_iff x).2 (Subgroup.mem_top x)

/-- `G_C` is trivial iff `Cl_C(K)` has odd order (L2684-2686, with
`MaximalOrdersUnique.closure_pow_eq_top_iff_odd`). -/
theorem GC_trivial_iff_odd (hr : Odd r) (hr3 : 3 < r) :
    (∀ g : GC q b K, g = 1) ↔ Odd (Nat.card (ClC q b K)) := by
  obtain ⟨k, rfl⟩ := hr
  rw [forall_eq_one_iff]
  have hm : mC (2 * k + 1) = 2 ^ k := by rw [mC]; congr 1; omega
  have hm2 : mC (2 * k + 1) / 2 = 2 ^ (k - 1) := by
    have h2 : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hm, h2, Nat.mul_div_cancel _ two_pos]
  have : HCsub q K (mC (2 * k + 1)) (narrowSet q b K) = Subgroup.closure
      (Set.range (fun x : ClC q b K => x ^ 2 ^ k) ∪ (fun s => s ^ 2 ^ (k - 1)) ''
        ((fun 𝔭 => (QuotientGroup.mk (primeUnit K 𝔭) : ClC q b K)) '' setS q K)) := by
    rw [HCsub, Set.image_image, hm2, hm]
  rw [this]
  exact CliffAuto.Orders.MaximalOrdersUnique.closure_pow_eq_top_iff_odd (by omega) _

/-- **`prop:maximal-orders-unique` (2), "In particular"** (tex L2624): all maximal orders of `C`
are conjugate iff `Cl_C(K)` has odd order. Same black boxes as `maximal_orders_unique_part2`.
The hypothesis that some maximal order exists is explicit (`hΛ`). -/
theorem maximal_orders_conj_iff_odd (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      Odd (Nat.card (ClC q b K)) := by
  obtain ⟨n, nrd, -, -, d, -, hconj, hsurj⟩ := maximal_orders_unique_part2 hRN hCE hWD hMul hE
    hS hZ hLD hLB hR hb hnd hr hr3 hδ (K := K) Λ hΛ
  rw [← GC_trivial_iff_odd hr hr3]
  have himg : ∀ (u : (Clf q)ˣ) (Λ₁ Λ₂ : Subring (Clf q)),
      innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ ↔ Λ₂ = Λ₁.map (innerAut u : Clf q →+* Clf q) := by
    intro u Λ₁ Λ₂
    constructor
    · intro h
      exact SetLike.coe_injective (by rw [Subring.coe_map]; exact h.symm)
    · intro h
      rw [h, Subring.coe_map]
      rfl
  constructor
  · intro h g
    obtain ⟨Λ₁, rfl⟩ := hsurj g
    obtain ⟨Λ₂, h1⟩ := hsurj 1
    rw [← h1]
    obtain ⟨u, hu⟩ := h Λ₁.1 Λ₂.1 Λ₁.2 Λ₂.2
    exact (hconj Λ₁ Λ₂).2 ⟨u, (himg u _ _).1 hu⟩
  · intro h Λ₁ Λ₂ h₁ h₂
    obtain ⟨u, hu⟩ := (hconj ⟨Λ₁, h₁⟩ ⟨Λ₂, h₂⟩).1 (by rw [h (d _), h (d _)])
    exact ⟨u, (himg u _ _).2 hu⟩

end PartTwo

/-! ### Part (3) -/

section PartThree

open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2 CliffordAlgebra
open CliffAuto.BlackBox.ReinerLocal CliffAuto.Orders.MaximalOrdersFromReiner
open CliffAuto.Orders.MaximalOrdersInner (innerAut finiteDimensional_clf alpha alpha_apply)

/-- Transport of orders along `ℚ`-algebra isomorphisms (copied from
`CliffAuto/Orders/ExCliffordOrder.lean`, `isOrder_map`, to avoid importing that example file). -/
theorem isOrder_map' {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B] (e : A ≃ₐ[ℚ] B)
    {O : Subring A} (hO : IsOrder O) : IsOrder (O.map (e : A →+* B)) := by
  refine ⟨?_, ?_⟩
  · have h1 := (Submodule.fg_iff_addSubgroup_fg O.toAddSubgroup.toIntSubmodule).2 hO.1
    have h2 := h1.map ((e.toLinearMap).restrictScalars ℤ)
    rw [Submodule.fg_iff_addSubgroup_fg] at h2
    convert h2 using 1
    ext x
    simp only [Subring.mem_toAddSubgroup, Subring.mem_map, Submodule.mem_toAddSubgroup,
      Submodule.mem_map, LinearMap.coe_restrictScalars, AlgEquiv.toLinearMap_apply]
    exact Iff.rfl
  · have h : Algebra.adjoin ℚ ((e : A →ₐ[ℚ] B) '' (O : Set A)) = ⊤ := by
      rw [← AlgHom.map_adjoin, hO.2]
      exact eq_top_iff.2 fun x _ => ⟨e.symm x, trivial, by simp⟩
    rw [Subring.coe_map]
    exact h

/-- Copied from `CliffAuto/Orders/ExCliffordOrder.lean` (`isMaximalOrder_map`). -/
theorem isMaximalOrder_map' {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) {O : Subring A} (hO : IsMaximalOrder O) :
    IsMaximalOrder (O.map (e : A →+* B)) := by
  refine ⟨isOrder_map' e hO.1, fun O' hO' hle => ?_⟩
  have hle' : O ≤ O'.map (e.symm : B →+* A) := fun x hx =>
    ⟨e x, hle ⟨x, hx, rfl⟩, by simp⟩
  have h := hO.2 _ (isOrder_map' e.symm hO') hle'
  have h2 : (O'.map (e.symm : B →+* A)).map (e : A →+* B) = O' := by
    ext x
    simp only [Subring.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
  rw [← h2, h]

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

theorem isMaximalOrder_alpha {Λ : Subring (Clf q)} (hΛ : IsMaximalOrder Λ) :
    IsMaximalOrder (Λ.map (alpha (q := q) : Clf q →+* Clf q)) :=
  isMaximalOrder_map' (involuteEquiv : Clf q ≃ₐ[ℚ] Clf q) hΛ

omit [NumberField K] in
/-- The nontrivial automorphism `σ` of `K = Z(C)` induced by the parity involution `α`
(L2691: `α` "is semilinear for the nontrivial automorphism of `K`"). -/
theorem exists_sigma (hb : IsOrthoBasis q b) (hr : Odd r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    ∃ σ : K ≃+* K, σ ≠ RingEquiv.refl K ∧
      ∀ x : K, alpha (algebraMap K (Clf q) x) = algebraMap K (Clf q) (σ x) := by
  set f := algebraMap K (Clf q)
  have hαα : ∀ y : Clf q, alpha (alpha y) = y := fun y => involute_involute y
  have hcen : ∀ x : K, ∃ y : K, f y = alpha (f x) := by
    intro x
    have hz : alpha (f x) ∈ Subalgebra.center K (Clf q) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      calc y * alpha (f x) = alpha (alpha y * f x) := by rw [map_mul, hαα]
        _ = alpha (f x * alpha y) := by rw [Algebra.commutes]
        _ = alpha (f x) * y := by rw [map_mul, hαα]
    obtain ⟨y, hy⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hz)
    exact ⟨y, hy⟩
  choose g hg using hcen
  have hinj := f.injective
  have hgg : ∀ x, g (g x) = x := fun x => hinj (by rw [hg, hg, hαα])
  let σ : K ≃+* K :=
    { toFun := g, invFun := g, left_inv := hgg, right_inv := hgg
      map_mul' := fun x y => hinj (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_add' := fun x y => hinj (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨σ, ?_, fun x => (hg x).symm⟩
  intro hσ
  have hω : Jelt q b ∈ Subalgebra.center ℚ (Clf q) := Jelt_mem_center hb b.span_eq hr
  have hω' : Jelt q b ∈ Subalgebra.center K (Clf q) := by
    rw [Subalgebra.mem_center_iff] at hω ⊢; exact hω
  obtain ⟨k, hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hω')
  have h1 : alpha (Jelt q b) = Jelt q b := by
    rw [← hk]
    change alpha (f k) = f k
    rw [← hg k]
    change f (σ k) = f k
    rw [hσ]; rfl
  have h2 : alpha (Jelt q b) = -Jelt q b := by
    rw [alpha_apply]; exact CliffAuto.Orders.MaximalOrdersUnique.involute_Jelt hr
  have h0 : Jelt q b = 0 := by
    have h3 : (2 : ℚ) • Jelt q b = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      rw [h2, neg_add_cancel]
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have h4 := Jelt_mul_Jelt (q := q) (γ := b) hb
  rw [h0, zero_mul, eq_comm, map_eq_zero_iff _ (algebraMap ℚ (Clf q)).injective] at h4
  exact hδ 0 (by rw [h4]; ring)

/-- The invariant `d(Λ, ·)` with a prescribed reduced norm (the proof of
`MaximalOrdersFromReiner.conjClasses_bijection_of_reiner`, with `n`, `nrd` as inputs). -/
theorem bijection_of_nrd (hCE : ConnectingLatticeExists.{0, 0})
    (hWD : NrdClassWellDefined.{0, 0}) (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (F : Type) [Field F] [NumberField F] (A : Type) [Ring A] [Algebra F A] [Algebra ℚ A]
    [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    (hEc : EichlerCondition F A) (n : ℕ) (nrd : A → F) (hn : finrank F A = n ^ 2)
    (hnrd : IsReducedNorm F n nrd) (Λ : Subring A) (hΛ : IsMaximalOrder Λ) :
    ∃ d : {Λ' : Subring A // IsMaximalOrder Λ'} → EichlerGroup F A n,
      (∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'}, ∀ g : EichlerGroup F A n,
        NrdClass F n nrd Λ Λ'.1 g ↔ g = d Λ') ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring A // IsMaximalOrder Λ'},
        d Λ₁ = d Λ₂ ↔ ∃ w : Aˣ, Λ₂.1 = Λ₁.1.map (innerAut w : A →+* A)) ∧
      Function.Surjective d := by
  have hmax : ∀ Λ' : Subring A, IsMaximalOrder Λ' → IsMaximalOFOrder F Λ' :=
    fun Λ' h => (hZ F A Λ').1 h
  have hΛF := hmax Λ hΛ
  have hex : ∀ Λ' : {Λ' : Subring A // IsMaximalOrder Λ'},
      ∃ g : EichlerGroup F A n, NrdClass F n nrd Λ Λ'.1 g :=
    fun Λ' => hCE F A n nrd hn hnrd Λ Λ'.1 hΛF (hmax _ Λ'.2)
  choose d hd using hex
  refine ⟨d, ?_, ?_, ?_⟩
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

theorem image_innerAut_iff (u : (Clf q)ˣ) (Λ₁ Λ₂ : Subring (Clf q)) :
    innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ ↔ Λ₂ = Λ₁.map (innerAut u : Clf q →+* Clf q) := by
  constructor
  · intro h
    exact SetLike.coe_injective (by rw [Subring.coe_map]; exact h.symm)
  · intro h
    rw [h, Subring.coe_map]
    rfl

/-- **Setup for part (3)** (proof L2687-2704): with the black boxes, there is a surjection `d`
from the maximal orders of `C` onto `G_C` such that `d Λ₁ = d Λ₂` iff `Λ₁, Λ₂` are conjugate,
and `Λ₁ ≅ Λ₂` as rings iff `d Λ₂ = ± d Λ₁` (written multiplicatively: `d Λ₂ = (d Λ₁)^{±1}`).
The base point is the maximal order `Λ` with `d(Λ, αΛ) = 0` of `CliffordAlphaStableMaximalOrder`,
and `d(Λ, αΛ₁) = -d(Λ, Λ₁)` by `NrdClassSemilinear` and `NrdClassMul`. -/
theorem part3_setup (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
      Function.Surjective d ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
        d Λ₁ = d Λ₂ ↔ ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁.1 : Set (Clf q)) = Λ₂.1) ∧
      (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
        Nonempty (Λ₁.1 ≃+* Λ₂.1) ↔ d Λ₂ = d Λ₁ ∨ d Λ₂ = (d Λ₁)⁻¹) := by
  have := finiteDimensional_clf (q := q) b
  have := isSimpleRing_of_odd two_ne_zero hb hnd hr hδ
  have := isScalarTower_clf (q := q) (K := K)
  have := finiteDimensional_K_clf (q := q) (K := K) b
  have hK := finrank_rat_eq_two (K := K) hb hnd hr
  have hEc : EichlerCondition K (Clf q) := by
    refine eichlerCondition_of_finrank_ne_four fun h4 => ?_
    have hmul := Module.finrank_mul_finrank ℚ K (Clf q)
    rw [finrank_clf q b, Fintype.card_fin, h4, hK] at hmul
    have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨n, nrd, hn, hnrd⟩ := hRN K (Clf q)
  obtain ⟨σ, hσne, hσ⟩ := exists_sigma (K := K) hb hr hδ
  obtain ⟨Λ₀, hΛ₀F, hc⟩ := hAS W q r b hb hnd hr hr3 hδ K n nrd hn hnrd
  have hΛ₀ : IsMaximalOrder Λ₀ := (hZ K (Clf q) Λ₀).2 hΛ₀F
  obtain ⟨d, hd, hconj, hsurj⟩ :=
    bijection_of_nrd hCE hWD hMul hE hS hZ K (Clf q) hEc n nrd hn hnrd Λ₀ hΛ₀
  obtain ⟨e, -⟩ := eichlerGroup_equiv_GC (K := K) hLD hLB hR hb hnd hr hr3 hδ hn
  have hmax : ∀ Λ' : Subring (Clf q), IsMaximalOrder Λ' → IsMaximalOFOrder K Λ' :=
    fun Λ' h => (hZ K (Clf q) Λ').1 h
  let αΛ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} :=
    fun Λ₁ => ⟨Λ₁.1.map (alpha (q := q) : Clf q →+* Clf q), isMaximalOrder_alpha Λ₁.2⟩
  -- `d(Λ₀, αΛ₁) = d(Λ₀, αΛ₀) + d(αΛ₀, αΛ₁) = 0 - d(Λ₀, Λ₁)`
  have key : ∀ Λ₁, d (αΛ Λ₁) = (d Λ₁)⁻¹ := by
    intro Λ₁
    have h1 : NrdClass K n nrd Λ₀ Λ₁.1 (d Λ₁) := (hd Λ₁ _).2 rfl
    have h2 := hSL K (Clf q) hK σ alpha hσne hσ n nrd hn hnrd Λ₀ Λ₁.1 hΛ₀F (hmax _ Λ₁.2)
      (d Λ₁) h1
    have h3 := hMul K (Clf q) n nrd hn hnrd Λ₀ _ _ hΛ₀F (hmax _ (isMaximalOrder_alpha hΛ₀))
      (hmax _ (αΛ Λ₁).2) 1 (d Λ₁)⁻¹ hc h2
    rw [one_mul] at h3
    exact ((hd (αΛ Λ₁) _).1 h3).symm
  have hconj' : ∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
      d Λ₁ = d Λ₂ ↔ ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁.1 : Set (Clf q)) = Λ₂.1 := by
    intro Λ₁ Λ₂
    rw [hconj]
    exact exists_congr fun u => (image_innerAut_iff u _ _).symm
  refine ⟨fun Λ' => e (d Λ'), e.surjective.comp hsurj, ?_, ?_⟩
  · intro Λ₁ Λ₂
    rw [e.injective.eq_iff]
    exact hconj' Λ₁ Λ₂
  · intro Λ₁ Λ₂
    change _ ↔ e (d Λ₂) = e (d Λ₁) ∨ e (d Λ₂) = (e (d Λ₁))⁻¹
    rw [← map_inv, e.injective.eq_iff, e.injective.eq_iff,
      CliffAuto.Orders.OrderIsoExtends.nonempty_ringEquiv_iff_odd hb hnd hr hδ Λ₁.2.1 Λ₂.2.1,
      exists_or, ← key, eq_comm, hconj' Λ₁ Λ₂, eq_comm, hconj' (αΛ Λ₁) Λ₂]
    rfl

/-- Isomorphism of rings, as a setoid on the maximal orders of `A`. -/
def ringIsoSetoid (A : Type) [Ring A] [Algebra ℚ A] : Setoid {Λ : Subring A // IsMaximalOrder Λ} where
  r Λ₁ Λ₂ := Nonempty (Λ₁.1 ≃+* Λ₂.1)
  iseqv := ⟨fun _ => ⟨RingEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem orbitRel_units_int {G : Type*} [AddCommGroup G] (x y : G) :
    MulAction.orbitRel ℤˣ G x y ↔ y = x ∨ y = -x := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · left; simp
    · right; simp [Units.smul_def]
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by simp [Units.smul_def]⟩

/-- **`prop:maximal-orders-unique` (3), as printed** (tex L2625-2626; proof L2687-2704): in the
situation of (2), the number of ring-isomorphism classes of maximal orders of `C` is
`½(|G_C| + |G_C[2]|)`, stated as `2 · #classes = |G_C| + |G_C[2]|`. Black boxes: those of
`maximal_orders_unique_part2` plus `NrdClassSemilinear` and `CliffordAlphaStableMaximalOrder`. -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} := by
  obtain ⟨d, hsurj, -, hiso⟩ := part3_setup (K := K) hRN hCE hWD hMul hE hS hZ hLD hLB hR hSL hAS
    hb hnd hr hr3 hδ
  set G := Additive (GC q b K)
  have hrel : ∀ Λ₁ Λ₂, (ringIsoSetoid (Clf q)) Λ₁ Λ₂ ↔
      MulAction.orbitRel ℤˣ G (Additive.ofMul (d Λ₁)) (Additive.ofMul (d Λ₂)) := by
    intro Λ₁ Λ₂
    rw [orbitRel_units_int, ← ofMul_inv]
    change Nonempty _ ↔ _
    rw [hiso]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  let φ : Quotient (ringIsoSetoid (Clf q)) → MulAction.orbitRel.Quotient ℤˣ G :=
    Quotient.lift (fun Λ => Quotient.mk (MulAction.orbitRel ℤˣ G) (Additive.ofMul (d Λ)))
      (fun Λ₁ Λ₂ h => Quotient.sound ((hrel Λ₁ Λ₂).1 h))
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | h Λ₁ =>
      induction y using Quotient.inductionOn with
      | h Λ₂ =>
      exact Quotient.sound ((hrel Λ₁ Λ₂).2 (Quotient.exact hxy))
    · intro y
      induction y using Quotient.inductionOn with
      | h x =>
      obtain ⟨Λ, hΛ⟩ := hsurj (Additive.toMul x)
      exact ⟨Quotient.mk _ Λ, by simp [φ, hΛ]⟩
  rw [Nat.card_eq_of_bijective φ hφ, CliffAuto.Orders.MaximalOrdersUnique.two_mul_card_orbits_neg]
  congr 1

/-- **`prop:maximal-orders-unique` (3), "In particular"** (tex L2626): isomorphic maximal orders
of `C` are always conjugate iff every element of `G_C` has order at most `2`. Same black boxes as
`maximal_orders_unique_part3`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0}) (hZ : MaximalOrdersOverCentre.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hAS : CliffordAlphaStableMaximalOrder.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 := by
  obtain ⟨d, hsurj, hconj, hiso⟩ := part3_setup (K := K) hRN hCE hWD hMul hE hS hZ hLD hLB hR
    hSL hAS hb hnd hr hr3 hδ
  constructor
  · intro h x
    obtain ⟨Λ₁, rfl⟩ := hsurj x
    obtain ⟨Λ₂, hΛ₂⟩ := hsurj (d Λ₁)⁻¹
    have hc := (hconj Λ₁ Λ₂).2 (h Λ₁.1 Λ₂.1 Λ₁.2 Λ₂.2 ((hiso Λ₁ Λ₂).2 (Or.inr hΛ₂)))
    rw [hΛ₂, eq_inv_iff_mul_eq_one, ← sq] at hc
    exact hc
  · intro h Λ₁ Λ₂ h₁ h₂ hne
    refine (hconj ⟨Λ₁, h₁⟩ ⟨Λ₂, h₂⟩).1 ?_
    rcases (hiso ⟨Λ₁, h₁⟩ ⟨Λ₂, h₂⟩).1 hne with h' | h'
    · exact h'.symm
    · rw [h', eq_inv_iff_mul_eq_one, ← sq]; exact h _

end PartThree

end CliffAuto.Orders.MaximalOrdersGC
