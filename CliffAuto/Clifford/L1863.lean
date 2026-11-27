import CliffAuto.Clifford.CharPolyVec
import CliffAuto.Orders.NoZeroDivisors

/-!
# The Clifford monoid is closed under transposition (unlabelled lemma, L1863)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
lemma at lines 1863-1865 (inventory ID `L1863-lemma`). Main declaration:
`CliffAuto.Clifford.transpose_mem_cliffordMonoid`.

## Method

The proof does not pass to the fraction field `K` and does not use
`lem:generated-by-clifford-vectors`. It stays over `R`:

* for `x ∈ C^mon`, `x ≠ 0`, write `x x̄ = r`. Strong anisotropy gives `r ≠ 0`, and
  `cor:no-zero-divisors` (`CliffAuto.Orders.no_zero_divisors`) applied to
  `x (x̄ x - r) = 0` gives `x̄ x = r`. Hence `nrd(x^*) = x^* x' = (x̄ x)' = r`;
* `T(v) = x v x^*` is an endomorphism of the finitely generated module `Vec(q)`, injective since
  `x̄ T(v) x' = r² v` and `Clf(q)` is torsion-free. By Cayley–Hamilton `g(T) = 0` for some
  `g` with `g(0) = c ≠ 0`, so `c v = -T(u)` with `u ∈ Vec(q)`, and
  `c · x̄ v x' = -r² u ∈ Vec(q)`;
* `Vec(q)` is saturated in `Clf(q)` (`c y ∈ Vec(q)`, `c ≠ 0` implies `y ∈ Vec(q)`), read off
  from the basis `clfBasis` of `Clf(q)` transported from the exterior algebra. This is the
  manuscript's "`Vec(q)` is a direct summand of `Clf(q)`". So `x̄ v x' ∈ Vec(q)`, and applying
  the parity involution, `x^* v x ∈ Vec(q)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra Polynomial

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-! ### `Vec(q)` is saturated -/

section Saturated

variable {I : Type*} [LinearOrder I] (b : Module.Basis I R W)

theorem clfBasis_repr_eq (y : Clf q) (s : Finset I) :
    (clfBasis q b).repr y s =
      b.ExteriorAlgebra.repr (changeFormEquiv (toBilin_proof q b) y) s := by
  rw [clfBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]

theorem repr_eq_zero_of_mem_Vec {y : Clf q} (hy : y ∈ Vec q) {s : Finset I}
    (hs : 2 ≤ s.card) : (clfBasis q b).repr y s = 0 := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q y).1 hy
  rw [clfBasis_repr_eq, map_add, changeFormEquiv_apply, changeFormEquiv_apply,
    changeForm_algebraMap, clfι, changeForm_ι, map_add, Finsupp.add_apply]
  have h0 : algebraMap R (ExteriorAlgebra R W) r ∈ ExteriorAlgebra.exteriorPower R 0 W := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem r
  have h1 : CliffordAlgebra.ι (0 : QuadraticForm R W) w ∈
      ExteriorAlgebra.exteriorPower R 1 W := by
    rw [ExteriorAlgebra.exteriorPower, pow_one]
    exact LinearMap.mem_range_self _ w
  rw [extBasis_repr_of_mem_exteriorPower b h0 (by omega),
    extBasis_repr_of_mem_exteriorPower b h1 (by omega), add_zero]

theorem clfBasis_mem_Vec {s : Finset I} (hs : s.card < 2) : clfBasis q b s ∈ Vec q := by
  have hmem := extBasis_mem b s
  rw [clfBasis, Module.Basis.map_apply, changeFormEquiv_symm, changeFormEquiv_apply]
  interval_cases h : s.card
  · rw [ExteriorAlgebra.exteriorPower, pow_zero] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 hmem
    rw [← hr, changeForm_algebraMap]
    exact algebraMap_mem_Vec q r
  · rw [ExteriorAlgebra.exteriorPower, pow_one] at hmem
    obtain ⟨w, hw⟩ := hmem
    rw [← hw, changeForm_ι]
    exact clfι_mem_Vec q w

theorem mem_Vec_of_repr [Fintype I] {y : Clf q}
    (hy : ∀ s : Finset I, 2 ≤ s.card → (clfBasis q b).repr y s = 0) : y ∈ Vec q := by
  rw [← (clfBasis q b).sum_repr y]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : 2 ≤ s.card
  · rw [hy s hs, zero_smul]; exact (Vec q).zero_mem
  · exact (Vec q).smul_mem _ (clfBasis_mem_Vec q b (by omega))

end Saturated

/-- `Vec(q)` is saturated in `Clf(q)` when `W` is free of finite rank over a domain: this is the
consequence of "`Vec(q)` is a direct summand of `Clf(q)`" used at L1873-1874. -/
theorem mem_Vec_of_smul_mem [IsDomain R] [Module.Free R W] [Module.Finite R W] {c : R}
    (hc : c ≠ 0) {y : Clf q} (h : c • y ∈ Vec q) : y ∈ Vec q := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R W) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R W
  refine mem_Vec_of_repr q b fun s hs => ?_
  have := repr_eq_zero_of_mem_Vec q b h hs
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hc

/-- `Vec(q)` is the image of `R × W`; so it is finitely generated when `W` is. -/
theorem Vec_eq_range :
    Vec q = LinearMap.range ((Algebra.linearMap R (Clf q)).coprod (clfι q)) := by
  ext y
  rw [mem_Vec_iff]
  constructor
  · rintro ⟨r, w, rfl⟩; exact ⟨(r, w), rfl⟩
  · rintro ⟨⟨r, w⟩, rfl⟩; exact ⟨r, w, rfl⟩

instance [Module.Finite R W] : Module.Finite R (Vec q) := by
  rw [Vec_eq_range]; infer_instance

/-! ### The main lemma -/

/-- The unlabelled lemma at L1863-1865 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex` (inventory `L1863-lemma`):

> Let `R` be an integral domain of characteristic `≠ 2`, `W` be a free `R`-module, and `(W,q)` a
> strongly anisotropic quadratic space. Then the Clifford monoid `C^mon` is closed under
> transposition.

`C^mon` is `cliffordMonoid q` (`defn:CliffordGroup`) and transposition is `transpose q`
(Mathlib's `reverse`). Paper convention: `Clf(W,q)` is `CliffordAlgebra (-q)`.

Divergences:
* Strong anisotropy (`def:strongly-anisotropic`, L1551-1554) is
  `CliffAuto.Orders.IsStronglyAnisotropic q ρ` for an arbitrary `R`-linear `ρ : Clf(q) → R` with
  `ρ 1 = 1`, in place of the `γ_∅`-coordinate (as in `CliffAuto.Orders.NoZeroDivisors`). The
  `γ_∅`-coordinate is such a `ρ`, so this is a generalization.
* `W` is assumed free of finite rank (`[Module.Finite R W]`); the big form `q̂` of the paper is
  defined from a finite basis `γ_1, …, γ_n` of `W`, so this is the paper's setting.
* The hypothesis `(2 : R) ≠ 0` (characteristic `≠ 2`) is kept for fidelity but not used.
* The proof differs from the manuscript's (see the module docstring); in particular it does not
  use `lem:generated-by-clifford-vectors`. -/
theorem transpose_mem_cliffordMonoid [IsDomain R] (_h2 : (2 : R) ≠ 0) [Module.Free R W]
    [Module.Finite R W] (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1)
    (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) {x : Clf q}
    (hx : x ∈ cliffordMonoid q) : transpose q x ∈ cliffordMonoid q := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    refine ⟨⟨0, by simp [nrd]⟩, fun v _ => ?_⟩
    simp
  have hxm := hx
  obtain ⟨⟨r, hr⟩, hvec⟩ := hx
  -- `r ≠ 0`
  have hr0 : r ≠ 0 := by
    intro h0
    apply hx0
    apply hq
    rw [CliffAuto.Orders.bigForm_apply]
    change ρ (nrd q x) = 0
    rw [hr, h0, map_zero, map_zero]
  -- `x̄ x = r`
  have hbx : bar q x * x = algebraMap R (Clf q) r := by
    have hz : x * (bar q x * x - algebraMap R (Clf q) r) = 0 := by
      rw [mul_sub, ← mul_assoc]
      change nrd q x * x - _ = 0
      rw [hr, Algebra.commutes, sub_self]
    have := (CliffAuto.Orders.no_zero_divisors q ρ hρ hq hxm hx0).2 _ hz
    exact sub_eq_zero.1 this
  -- `x^* x' = r`
  have hpx : transpose q x * parity q x = algebraMap R (Clf q) r := by
    rw [← parity_bar, ← map_mul, hbx, AlgHom.commutes]
  refine ⟨⟨r, ?_⟩, fun v hv => ?_⟩
  · rw [nrd, bar_transpose, hpx]
  rw [transpose_transpose]
  -- reduce to `x̄ v x' ∈ Vec`
  have hred : transpose q x * v * x = parity q (bar q x * parity q v * parity q x) := by
    rw [map_mul, map_mul, parity_bar, parity_parity, parity_parity]
  rw [hred, parity_mem_Vec_iff]
  set v' := parity q v with hv'def
  have hv' : v' ∈ Vec q := parity_mem_Vec q hv
  clear_value v'
  clear hred hv'def hv v
  -- the endomorphism `T(v) = x v x^*` of `Vec(q)`
  let f : Clf q →ₗ[R] Clf q :=
    LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (transpose q x)
  have hf : ∀ y : Clf q, f y = x * y * transpose q x := fun y => (mul_assoc _ _ _).symm
  let T : Module.End R (Vec q) := f.restrict (fun y hy => by rw [hf]; exact hvec y hy)
  have hT : ∀ y : Vec q, ((T y : Vec q) : Clf q) = x * y * transpose q x := fun y => hf y
  have key : ∀ y : Clf q, bar q x * (x * y * transpose q x) * parity q x = (r * r) • y := by
    intro y
    calc bar q x * (x * y * transpose q x) * parity q x
        = (bar q x * x) * y * (transpose q x * parity q x) := by simp only [mul_assoc]
      _ = _ := by
        rw [hbx, hpx, ← Algebra.commutes, ← mul_assoc, ← map_mul,
          ← Algebra.smul_def]
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 := congrArg (fun z : Vec q => bar q x * (z : Clf q) * parity q x) hy
    simp only [hT, key, ZeroMemClass.coe_zero, mul_zero, zero_mul] at h1
    have := (smul_eq_zero.1 h1).resolve_left (mul_ne_zero hr0 hr0)
    exact Subtype.ext this
  -- Cayley–Hamilton, with the factors of `X` removed
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero R T
  obtain ⟨g, hpg, hg0⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hpm.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hg0
  rw [map_zero, sub_zero] at hpg
  have hgT : aeval T g = 0 := by
    rw [hpg, map_mul, map_pow, aeval_X] at hp
    ext y
    have h := LinearMap.congr_fun hp y
    rw [Module.End.mul_apply, LinearMap.zero_apply] at h
    have hinj := hTinj.iterate (rootMultiplicity 0 p)
    rw [← Module.End.coe_pow] at hinj
    exact congrArg Subtype.val (hinj (h.trans (map_zero _).symm))
  have hdecomp := Polynomial.X_mul_divX_add g
  rw [← hdecomp, map_add, map_mul, aeval_X, aeval_C] at hgT
  have hy := LinearMap.congr_fun hgT ⟨v', hv'⟩
  rw [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
    Module.algebraMap_end_apply] at hy
  set u := aeval T g.divX ⟨v', hv'⟩
  have hy' := congrArg Subtype.val hy
  simp only [Submodule.coe_add, hT, Submodule.coe_smul, ZeroMemClass.coe_zero] at hy'
  -- `c v' = -T(u)`, so `c · x̄ v' x' = -r² u`
  have e : g.coeff 0 • v' = -(x * (u : Clf q) * transpose q x) :=
    eq_neg_of_add_eq_zero_right hy'
  have hc : g.coeff 0 • (bar q x * v' * parity q x) = -((r * r) • (u : Clf q)) := by
    calc g.coeff 0 • (bar q x * v' * parity q x)
        = bar q x * (g.coeff 0 • v') * parity q x := by rw [mul_smul_comm, smul_mul_assoc]
      _ = -(bar q x * (x * (u : Clf q) * transpose q x) * parity q x) := by
        rw [e, mul_neg, neg_mul]
      _ = _ := by rw [key]
  refine mem_Vec_of_smul_mem q hg0 ?_
  rw [hc]
  exact (Vec q).neg_mem ((Vec q).smul_mem _ u.2)

end CliffAuto.Clifford
