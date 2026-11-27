import CliffAuto.Representability.OrderUnits

/-!
# `thm:group-schemes`, orders clause: `(𝒪⊗R)^mon`, `(𝒪⊗R)^×`, `GL_2`, `SL_2`, `Spin`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:group-schemes` (line 3562), last sentence

> A similar statement holds for `Clf_q` replaced by `\underline{𝒪}` if `𝒪 ⊂ Clf(q_ℚ)` is a
> Clifford-stable order (Definition `def:clifford-stable`),

with the functors of lines 3549-3554 ("For `GL_2` and `SL_2` we apply Definition `def:gl2` to
`C = 𝒪 ⊗_ℤ R`, reading '`∈ R`' as '`∈ ℤ·1 ⊗ R`' and `Vec(C)` as `(𝒪 ∩ Vec(q_ℚ)) ⊗ R`"), and
the proof's remark that `lem:gl-is-group` applies verbatim to `C = 𝒪 ⊗ R`.
NIGHT-QUEUE item 48. Main declaration: `thm_group_schemes_order_clause`
(and `thm_group_schemes_order_clause_of_free`, `OrderGroupSchemesClaim`).

Structure:

* Part A, `InvAlg`: an `R`-algebra `C` with two anti-involutions `x^*`, `x̄` fixing `R`,
  submodules `Vec`, `W`, `C_+` and an `R`-linear retraction `C → R`. For it: the Clifford
  monoid (`InvAlg.mon`), the Clifford units (`unitSub`, a group: the Nakayama step of
  `defn:CliffordGroup` via the Orzech property, `conj_inv_mem`, `mon_inv`), `Spin`
  (`spinSub`), and `GL_2`, `SL_2` (`GL2`, `SL2`, `GL2Sub.group`, `detHom`, `SL2Sub.group`):
  `lem:gl-is-group` re-proved for such a general `C` (route D of `GLGroup.lean`: `g ∈ GL_2` iff
  `g Adj(g) = u 1_2` and `g X g^τ ⊆ X`). Only `C` finite over `R` is used.
* Part B, `OrdData`: the data of a Clifford-stable order over `ℤ`, and its base change to
  `C = 𝒪 ⊗ R` (`OrdData.alg`). Membership in `P ⊗ R` is linear in coordinates when `𝒪/P` is
  free (`mem_Pb_iff`, right exactness of `⊗`), and `P ⊗ R` is spanned by `1 ⊗ e_j`.
* Part C, `repFunctor`, `repGrpFunctor`, `repIso`, `repGrpIso`: a family of submonoids cut out,
  in coordinates, by natural polynomial equations is a representable monoid (group) functor.
* Parts D-E: the equations (`monPolys`, `unitPolys`, `spinPolys`, `gl2Polys`, `sl2Polys`) and
  the functors `monFunctor`, `unitFunctor`, `gl2Functor`, `sl2Functor`, `spinFunctor` with
  their representing isomorphisms.
* Part F, `cliffOrdData`: the data for a Clifford-stable order `𝒪 ⊂ Clf(q_ℚ)`. The quotients
  `𝒪/(𝒪 ∩ U)` are torsion-free for `ℚ`-subspaces `U`, and `ℤ·1` is saturated in `𝒪`
  (`span_one_saturated`: `𝒪 ∩ ℚ·1 = ℤ·1`, since elements of `𝒪` are integral over `ℤ`), which
  gives the retraction `ret : 𝒪 → ℤ` (`exists_ret`).

Conventions: the paper's `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)`; `x^* = reverse x`,
`x̄ = bar q x`, `W = ImVec q = ι(W)`, `Clf_+ = evenOdd (-q) 0`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 48) on 2026-11-15, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of the statements to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

open CategoryTheory Opposite TensorProduct

set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section

namespace CliffAuto.Representability.OrderGroupSchemes

universe u

open CliffAuto.Representability CliffAuto.Representability.OrderUnits

/-! ## Part A. Algebras with two anti-involutions -/

/-- An `R`-algebra `C` with the data used by `defn:CliffordGroup`, `defn:spin` and `def:gl2`:
two `R`-linear anti-involutions `x ↦ x^*` (`st`) and `x ↦ x̄` (`br`) fixing the scalars,
submodules `Vec(C)` (`vec`), `W` (`wv`) and `C_+` (`ev`), and an `R`-linear retraction
`ret : C → R` of `R → C`. -/
structure InvAlg (R : Type*) (C : Type*) [CommRing R] [Ring C] [Algebra R C] where
  st : C →ₗ[R] C
  br : C →ₗ[R] C
  st_mul : ∀ x y, st (x * y) = st y * st x
  br_mul : ∀ x y, br (x * y) = br y * br x
  st_st : ∀ x, st (st x) = x
  br_br : ∀ x, br (br x) = x
  st_alg : ∀ r, st (algebraMap R C r) = algebraMap R C r
  br_alg : ∀ r, br (algebraMap R C r) = algebraMap R C r
  vec : Submodule R C
  wv : Submodule R C
  ev : Submodule R C
  ret : C →ₗ[R] R
  ret_alg : ∀ r, ret (algebraMap R C r) = r
  one_ev : (1 : C) ∈ ev
  ev_mul : ∀ x ∈ ev, ∀ y ∈ ev, x * y ∈ ev
  st_ev : ∀ x ∈ ev, st x ∈ ev
  brst_ev : ∀ x ∈ ev, br (st x) = x

namespace InvAlg

variable {R C : Type*} [CommRing R] [Ring C] [Algebra R C] (A : InvAlg R C)

theorem st_one : A.st 1 = 1 := by simpa using A.st_alg 1

theorem br_one : A.br 1 = 1 := by simpa using A.br_alg 1

include A in
theorem algebraMap_injective : Function.Injective (algebraMap R C) :=
  fun r s h => by rw [← A.ret_alg r, h, A.ret_alg]

/-! ### The Clifford monoid and the Clifford units (`defn:CliffordGroup`) -/

/-- `defn:CliffordGroup`, `eqn:clifford-monoid`: `C^mon = {x : x x̄ ∈ R, x Vec x^* ⊆ Vec}`. -/
def mon : Set C :=
  {x | x * A.br x ∈ (1 : Submodule R C) ∧ ∀ v ∈ A.vec, x * v * A.st x ∈ A.vec}

theorem mon_one : (1 : C) ∈ A.mon :=
  ⟨Submodule.mem_one.2 ⟨1, by simp [A.br_one]⟩, fun v hv => by simpa [A.st_one] using hv⟩

theorem mon_mul {x y : C} (hx : x ∈ A.mon) (hy : y ∈ A.mon) : x * y ∈ A.mon := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hx1
  obtain ⟨s, hs⟩ := Submodule.mem_one.1 hy1
  refine ⟨Submodule.mem_one.2 ⟨s * r, ?_⟩, fun v hv => ?_⟩
  · calc algebraMap R C (s * r) = algebraMap R C s * (x * A.br x) := by rw [map_mul, hr]
      _ = x * (y * A.br y) * A.br x := by rw [← mul_assoc, Algebra.commutes, hs]
      _ = _ := by rw [A.br_mul]; simp only [mul_assoc]
  · rw [A.st_mul]
    have := hx2 _ (hy2 v hv)
    simpa only [mul_assoc] using this

/-- The Clifford monoid as a submonoid. -/
def monSub : Submonoid C where
  carrier := A.mon
  one_mem' := A.mon_one
  mul_mem' := A.mon_mul

/-- `v ↦ x v x^*`. -/
def conjL (x : C) : C →ₗ[R] C := LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (A.st x)

theorem conjL_apply (x v : C) : A.conjL x v = x * v * A.st x := by simp [conjL, mul_assoc]

/-- The Nakayama step after `defn:CliffordGroup`, via the Orzech property of `C/P`: if
`x y = 1` and `x P x^* ⊆ P`, then `y P y^* ⊆ P`. -/
theorem conj_inv_mem [Module.Finite R C] (P : Submodule R C) {x y : C} (hxy : x * y = 1)
    (hP : ∀ v ∈ P, x * v * A.st x ∈ P) : ∀ v ∈ P, y * v * A.st y ∈ P := by
  have hτ : A.st y * A.st x = 1 := by rw [← A.st_mul, hxy, A.st_one]
  have hLP : P ≤ P.comap (A.conjL x) := fun v hv => by
    rw [Submodule.mem_comap, conjL_apply]; exact hP v hv
  let F := P.mapQ P (A.conjL x) hLP
  have hback : ∀ N, A.conjL x (y * N * A.st y) = N := fun N => by
    rw [conjL_apply]
    calc x * (y * N * A.st y) * A.st x = (x * y) * N * (A.st y * A.st x) := by
          simp only [mul_assoc]
      _ = N := by rw [hxy, hτ, one_mul, mul_one]
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨N, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk (y * N * A.st y), by rw [Submodule.mapQ_apply, hback]⟩
  have hFi := OrzechProperty.injective_of_surjective_endomorphism F hF
  intro v hv
  have h0 : F (Submodule.Quotient.mk (y * v * A.st y)) = F 0 := by
    rw [Submodule.mapQ_apply, hback, map_zero, Submodule.Quotient.mk_eq_zero]
    exact hv
  exact (Submodule.Quotient.mk_eq_zero _).1 (hFi h0)

/-- After `defn:CliffordGroup`: the inverse of an invertible element of `C^mon` is in `C^mon`. -/
theorem mon_inv [Module.Finite R C] {x y : C} (hx : x ∈ A.mon) (hxy : x * y = 1)
    (hyx : y * x = 1) : y ∈ A.mon := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hx1
  refine ⟨?_, A.conj_inv_mem A.vec hxy hx2⟩
  have h1 : A.br x * A.br y = 1 := by rw [← A.br_mul, hyx, A.br_one]
  have h2 : A.br x * x = algebraMap R C r := by
    calc A.br x * x = y * (x * A.br x) * x := by rw [← mul_assoc y, hyx, one_mul]
      _ = algebraMap R C r := by rw [← hr, ← Algebra.commutes, mul_assoc, hyx, mul_one]
  have h3 : algebraMap R C r * (y * A.br y) = 1 := by
    rw [← h2, mul_assoc, ← mul_assoc x, hxy, one_mul, h1]
  have ht : r * A.ret (y * A.br y) = 1 := by
    have := congrArg A.ret h3
    rwa [← Algebra.smul_def, map_smul, smul_eq_mul, ← map_one (algebraMap R C), A.ret_alg] at this
  refine Submodule.mem_one.2 ⟨A.ret (y * A.br y), ?_⟩
  calc algebraMap R C (A.ret (y * A.br y))
      = algebraMap R C (A.ret (y * A.br y)) * (algebraMap R C r * (y * A.br y)) := by
        rw [h3, mul_one]
    _ = y * A.br y := by rw [← mul_assoc, ← map_mul, mul_comm, ht, map_one, one_mul]

/-- `defn:CliffordGroup`: the Clifford units, the invertible elements of `C^mon`. -/
def unitSub : Submonoid C where
  carrier := {x | x ∈ A.mon ∧ IsUnit x}
  one_mem' := ⟨A.mon_one, isUnit_one⟩
  mul_mem' hx hy := ⟨A.mon_mul hx.1 hy.1, hx.2.mul hy.2⟩

theorem ringInverse_mem_unitSub [Module.Finite R C] {x : C} (hx : x ∈ A.unitSub) :
    Ring.inverse x ∈ A.unitSub :=
  ⟨A.mon_inv hx.1 (Ring.mul_inverse_cancel x hx.2) (Ring.inverse_mul_cancel x hx.2),
    (Ring.isUnit_iff_mul_inverse_cancel.2 (Ring.mul_inverse_cancel x hx.2)).ringInverse⟩

/-- `defn:CliffordGroup`: the Clifford units form a group. -/
instance unitSub.group [Module.Finite R C] : Group A.unitSub :=
  { A.unitSub.toMonoid with
    inv := fun x => ⟨Ring.inverse x, A.ringInverse_mem_unitSub x.2⟩
    inv_mul_cancel := fun x => Subtype.ext (Ring.inverse_mul_cancel (x : C) x.2.2) }

/-! ### `Spin` (`defn:spin`) -/

/-- `defn:spin`: `Spin = {a ∈ C_+^mon : a a^* = 1, a W a^* ⊆ W}`. -/
def spin : Set C :=
  {a | a ∈ A.ev ∧ a ∈ A.mon ∧ a * A.st a = 1 ∧ ∀ w ∈ A.wv, a * w * A.st a ∈ A.wv}

theorem spin_one : (1 : C) ∈ A.spin :=
  ⟨A.one_ev, A.mon_one, by simp [A.st_one], fun w hw => by simpa [A.st_one] using hw⟩

theorem spin_mul {x y : C} (hx : x ∈ A.spin) (hy : y ∈ A.spin) : x * y ∈ A.spin := by
  obtain ⟨hx0, hxm, hxn, hxw⟩ := hx
  obtain ⟨hy0, hym, hyn, hyw⟩ := hy
  refine ⟨A.ev_mul _ hx0 _ hy0, A.mon_mul hxm hym, ?_, fun w hw => ?_⟩
  · rw [A.st_mul, show x * y * (A.st y * A.st x) = x * (y * A.st y) * A.st x by
      simp only [mul_assoc], hyn, mul_one, hxn]
  · rw [A.st_mul]
    have := hxw _ (hyw w hw)
    simpa only [mul_assoc] using this

theorem spin_st [Module.Finite R C] {x : C} (hx : x ∈ A.spin) :
    A.st x ∈ A.spin ∧ A.st x * x = 1 := by
  obtain ⟨hx0, hxm, hxn, hxw⟩ := hx
  have hl : A.st x * x = 1 := CliffAuto.Clifford.mul_eq_one_symm_of_finite (R := R) hxn
  refine ⟨⟨A.st_ev x hx0, ⟨?_, ?_⟩, ?_, ?_⟩, hl⟩
  · rw [A.brst_ev x hx0, hl]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  · have := A.conj_inv_mem A.vec hxn hxm.2
    simpa only [A.st_st] using this
  · rw [A.st_st, hl]
  · have := A.conj_inv_mem A.wv hxn hxw
    simpa only [A.st_st] using this

/-- `Spin` as a submonoid. -/
def spinSub : Submonoid C where
  carrier := A.spin
  one_mem' := A.spin_one
  mul_mem' := A.spin_mul

/-- `defn:spin`: `Spin` is a group, with `a^{-1} = a^*`. -/
instance spinSub.group [Module.Finite R C] : Group A.spinSub :=
  { A.spinSub.toMonoid with
    inv := fun x => ⟨A.st (x : C), (A.spin_st x.2).1⟩
    inv_mul_cancel := fun x => Subtype.ext (A.spin_st x.2).2 }

/-! ### `GL_2` and `SL_2` (`def:gl2`, `lem:gl-is-group`) -/

section GL2

local notation "M₂" => Matrix (Fin 2) (Fin 2) C

/-- `nrd(x) = x x̄`. -/
def nrd (x : C) : C := x * A.br x

/-- The pseudodeterminant `Δ(g) = a d^* - b c^*`. -/
def pd (g : M₂) : C := g 0 0 * A.st (g 1 1) - g 0 1 * A.st (g 1 0)

/-- `Adj(g) = (d^*, -b^*; -c^*, a^*)`. -/
def adj (g : M₂) : M₂ := !![A.st (g 1 1), -A.st (g 0 1); -A.st (g 1 0), A.st (g 0 0)]

/-- `g^τ = (d̄, b̄; c̄, ā)`. -/
def tau (g : M₂) : M₂ := !![A.br (g 1 1), A.br (g 0 1); A.br (g 1 0), A.br (g 0 0)]

/-- `def:gl2`: `GL_2(C)`, the matrices `(a b; c d)` with
1. `ad^* - bc^* ∈ R^×`; 2. `ab^* = ba^*`, `cd^* = dc^*`; 3. `aā, bb̄, cc̄, dd̄ ∈ R`;
4. `ac̄, bd̄ ∈ Vec(C)`; 5. for `x ∈ Vec(C)`: `a x b̄ + b x̄ ā ∈ R`, `c x d̄ + d x̄ c̄ ∈ R`;
6. for `x ∈ Vec(C)`: `a x d̄ + b x̄ c̄ ∈ Vec(C)`. -/
def GL2 : Set M₂ := {g |
  (∃ u : Rˣ, A.pd g = algebraMap R C (u : R)) ∧
  (g 0 0 * A.st (g 0 1) = g 0 1 * A.st (g 0 0) ∧ g 1 0 * A.st (g 1 1) = g 1 1 * A.st (g 1 0)) ∧
  (A.nrd (g 0 0) ∈ (1 : Submodule R C) ∧ A.nrd (g 0 1) ∈ (1 : Submodule R C) ∧
    A.nrd (g 1 0) ∈ (1 : Submodule R C) ∧ A.nrd (g 1 1) ∈ (1 : Submodule R C)) ∧
  (g 0 0 * A.br (g 1 0) ∈ A.vec ∧ g 0 1 * A.br (g 1 1) ∈ A.vec) ∧
  (∀ x ∈ A.vec, g 0 0 * x * A.br (g 0 1) + g 0 1 * A.br x * A.br (g 0 0) ∈
      (1 : Submodule R C) ∧
    g 1 0 * x * A.br (g 1 1) + g 1 1 * A.br x * A.br (g 1 0) ∈ (1 : Submodule R C)) ∧
  (∀ x ∈ A.vec, g 0 0 * x * A.br (g 1 1) + g 0 1 * A.br x * A.br (g 1 0) ∈ A.vec)}

/-- `def:gl2`: `SL_2(C) = {g ∈ GL_2(C) : Δ(g) = 1}`. -/
def SL2 : Set M₂ := {g | g ∈ A.GL2 ∧ A.pd g = 1}

/-- `X = {(p v; s p̄) : p ∈ Vec(C), v, s ∈ R}` (proof of `lem:gl-is-group`). -/
def X : Submodule R M₂ where
  carrier := {M | M 0 0 ∈ A.vec ∧ M 1 1 = A.br (M 0 0) ∧ M 0 1 ∈ (1 : Submodule R C) ∧
    M 1 0 ∈ (1 : Submodule R C)}
  add_mem' := by
    rintro P Q ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨Submodule.add_mem _ h1 k1, ?_, Submodule.add_mem _ h3 k3, Submodule.add_mem _ h4 k4⟩
    simp [h2, k2]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_, Submodule.zero_mem _, Submodule.zero_mem _⟩
    simp
  smul_mem' := by
    rintro r P ⟨h1, h2, h3, h4⟩
    refine ⟨Submodule.smul_mem _ r h1, ?_, Submodule.smul_mem _ r h3, Submodule.smul_mem _ r h4⟩
    simp [h2]

theorem algebraMap_fin_two (r : R) :
    algebraMap R M₂ r = !![algebraMap R C r, 0; 0, algebraMap R C r] := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_fin_two]; rfl

omit [Ring C] [Algebra R C] in
theorem fin_two_eq_iff {a b c d a' b' c' d' : C} :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0,
      congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem X_mem_iff (M : M₂) : M ∈ A.X ↔
    ∃ p ∈ A.vec, ∃ v s : R, M = !![p, algebraMap R C v; algebraMap R C s, A.br p] := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v, hv⟩ := Submodule.mem_one.1 h3
    obtain ⟨s, hs⟩ := Submodule.mem_one.1 h4
    refine ⟨M 0 0, h1, v, s, ?_⟩
    rw [hv, hs, ← h2]
    exact Matrix.eta_fin_two M
  · rintro ⟨p, hp, v, s, rfl⟩
    exact ⟨hp, rfl, Submodule.mem_one.2 ⟨v, rfl⟩, Submodule.mem_one.2 ⟨s, rfl⟩⟩

theorem mul_adj (g : M₂) : g * A.adj g =
    !![A.pd g, g 0 1 * A.st (g 0 0) - g 0 0 * A.st (g 0 1);
      g 1 0 * A.st (g 1 1) - g 1 1 * A.st (g 1 0), A.st (A.pd g)] := by
  rw [Matrix.eta_fin_two g]
  simp only [adj, pd, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    map_sub, A.st_mul, A.st_st, mul_neg]
  rw [fin_two_eq_iff]
  refine ⟨by abel, by abel, by abel, by abel⟩

/-- Condition (a): `g Adj(g) = u 1_2` iff items (1), (2) of `def:gl2` hold with `Δ(g) = u`. -/
theorem cond_i (g : M₂) (u : R) :
    g * A.adj g = algebraMap R M₂ u ↔
      A.pd g = algebraMap R C u ∧
      (g 0 0 * A.st (g 0 1) = g 0 1 * A.st (g 0 0) ∧
        g 1 0 * A.st (g 1 1) = g 1 1 * A.st (g 1 0)) := by
  rw [mul_adj, algebraMap_fin_two, fin_two_eq_iff, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2.symm, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.symm, h3, by rw [h1, A.st_alg]⟩

theorem pd_eq (g : M₂) : A.pd g = (g * A.adj g) 0 0 := by
  rw [mul_adj]; rfl

theorem tconj (g : M₂) (p : C) (v s : R) :
    g * !![p, algebraMap R C v; algebraMap R C s, A.br p] * A.tau g =
      !![g 0 0 * p * A.br (g 1 1) + g 0 1 * A.br p * A.br (g 1 0) +
          v • (g 0 0 * A.br (g 1 0)) + s • (g 0 1 * A.br (g 1 1)),
        g 0 0 * p * A.br (g 0 1) + g 0 1 * A.br p * A.br (g 0 0) +
          v • (g 0 0 * A.br (g 0 0)) + s • (g 0 1 * A.br (g 0 1));
        g 1 0 * p * A.br (g 1 1) + g 1 1 * A.br p * A.br (g 1 0) +
          v • (g 1 0 * A.br (g 1 0)) + s • (g 1 1 * A.br (g 1 1)),
        A.br (g 0 0 * p * A.br (g 1 1) + g 0 1 * A.br p * A.br (g 1 0) +
          v • (g 0 0 * A.br (g 1 0)) + s • (g 0 1 * A.br (g 1 1)))] := by
  conv_lhs => rw [Matrix.eta_fin_two g]
  simp only [tau, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [fin_two_eq_iff]
  simp only [map_add, map_smul, A.br_mul, A.br_br, add_mul, mul_assoc, ← Algebra.smul_def,
    ← Algebra.commutes, smul_mul_assoc]
  refine ⟨by abel, by abel, by abel, by abel⟩

/-- Condition (b): `g X g^τ ⊆ X` iff items (3)-(6) of `def:gl2` hold. -/
theorem cond_ii (g : M₂) :
    (∀ M ∈ A.X, g * M * A.tau g ∈ A.X) ↔
      ((A.nrd (g 0 0) ∈ (1 : Submodule R C) ∧ A.nrd (g 0 1) ∈ (1 : Submodule R C) ∧
        A.nrd (g 1 0) ∈ (1 : Submodule R C) ∧ A.nrd (g 1 1) ∈ (1 : Submodule R C)) ∧
      (g 0 0 * A.br (g 1 0) ∈ A.vec ∧ g 0 1 * A.br (g 1 1) ∈ A.vec) ∧
      (∀ x ∈ A.vec, g 0 0 * x * A.br (g 0 1) + g 0 1 * A.br x * A.br (g 0 0) ∈
          (1 : Submodule R C) ∧
        g 1 0 * x * A.br (g 1 1) + g 1 1 * A.br x * A.br (g 1 0) ∈ (1 : Submodule R C)) ∧
      (∀ x ∈ A.vec, g 0 0 * x * A.br (g 1 1) + g 0 1 * A.br x * A.br (g 1 0) ∈ A.vec)) := by
  have key : ∀ (p : C) (v s : R), g * !![p, algebraMap R C v;
      algebraMap R C s, A.br p] * A.tau g ∈ A.X ↔
      (g 0 0 * p * A.br (g 1 1) + g 0 1 * A.br p * A.br (g 1 0) +
          v • (g 0 0 * A.br (g 1 0)) + s • (g 0 1 * A.br (g 1 1)) ∈ A.vec ∧
        g 0 0 * p * A.br (g 0 1) + g 0 1 * A.br p * A.br (g 0 0) +
          v • (g 0 0 * A.br (g 0 0)) + s • (g 0 1 * A.br (g 0 1)) ∈ (1 : Submodule R C) ∧
        g 1 0 * p * A.br (g 1 1) + g 1 1 * A.br p * A.br (g 1 0) +
          v • (g 1 0 * A.br (g 1 0)) + s • (g 1 1 * A.br (g 1 1)) ∈
            (1 : Submodule R C)) := by
    intro p v s
    rw [tconj]
    change (_ ∈ A.vec ∧ _ = _ ∧ _ ∈ (1 : Submodule R C) ∧ _ ∈ (1 : Submodule R C)) ↔ _
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, true_and]
  have h0 : A.br (0 : C) = 0 := map_zero _
  constructor
  · intro h
    have e1 := (key 0 1 0).1 (h _ ((X_mem_iff A _).2 ⟨0, Submodule.zero_mem _, 1, 0, rfl⟩))
    have e2 := (key 0 0 1).1 (h _ ((X_mem_iff A _).2 ⟨0, Submodule.zero_mem _, 0, 1, rfl⟩))
    simp only [h0, mul_zero, zero_mul, zero_add, one_smul, zero_smul, add_zero] at e1 e2
    refine ⟨⟨e1.2.1, e2.2.1, e1.2.2, e2.2.2⟩, ⟨e1.1, e2.1⟩, fun x hx => ?_, fun x hx => ?_⟩
    · have e3 := (key x 0 0).1 (h _ ((X_mem_iff A _).2 ⟨x, hx, 0, 0, rfl⟩))
      simp only [zero_smul, add_zero] at e3
      exact e3.2
    · have e3 := (key x 0 0).1 (h _ ((X_mem_iff A _).2 ⟨x, hx, 0, 0, rfl⟩))
      simp only [zero_smul, add_zero] at e3
      exact e3.1
  · rintro ⟨⟨n1, n2, n3, n4⟩, ⟨v1, v2⟩, h5, h6⟩ M hM
    obtain ⟨p, hp, v, s, rfl⟩ := (X_mem_iff A M).1 hM
    rw [key]
    refine ⟨?_, ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h6 p hp) (Submodule.smul_mem _ _ v1))
        (Submodule.smul_mem _ _ v2)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h5 p hp).1 (Submodule.smul_mem _ _ n1))
        (Submodule.smul_mem _ _ n2)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h5 p hp).2 (Submodule.smul_mem _ _ n3))
        (Submodule.smul_mem _ _ n4)

/-- Proof of `lem:gl-is-group`: `g ∈ GL_2(C)` iff (a) `g Adj(g) = u 1_2` with `u ∈ R^×` and
(b) `g X g^τ ⊆ X`. -/
theorem GL2_iff (g : M₂) : g ∈ A.GL2 ↔
    (∃ u : Rˣ, g * A.adj g = algebraMap R M₂ (u : R)) ∧
      (∀ M ∈ A.X, g * M * A.tau g ∈ A.X) := by
  rw [cond_ii]
  constructor
  · rintro ⟨⟨u, hu⟩, h2, h3⟩
    exact ⟨⟨u, (cond_i A g u).2 ⟨hu, h2⟩⟩, h3⟩
  · rintro ⟨⟨u, hu⟩, h3⟩
    obtain ⟨h1, h2⟩ := (cond_i A g u).1 hu
    exact ⟨⟨u, h1⟩, h2, h3⟩

/-- `A ↦ A^τ` is an anti-automorphism of `M_2(C)`. -/
theorem tau_mul (P Q : M₂) : A.tau (P * Q) = A.tau Q * A.tau P := by
  rw [Matrix.eta_fin_two P, Matrix.eta_fin_two Q]
  simp only [tau, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_add, A.br_mul]
  rw [fin_two_eq_iff]
  refine ⟨by abel, by abel, by abel, by abel⟩

/-- `A ↦ Adj(A)` is an anti-automorphism of `M_2(C)`. -/
theorem adj_mul (P Q : M₂) : A.adj (P * Q) = A.adj Q * A.adj P := by
  rw [Matrix.eta_fin_two P, Matrix.eta_fin_two Q]
  simp only [adj, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_add, A.st_mul,
    neg_mul, mul_neg, neg_neg, neg_add]
  rw [fin_two_eq_iff]
  refine ⟨by abel, by abel, by abel, by abel⟩

theorem adj_adj (P : M₂) : A.adj (A.adj P) = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj, A.st_st]

theorem adj_smul (r : R) (P : M₂) : A.adj (r • P) = r • A.adj P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj]

theorem tau_one : A.tau (1 : M₂) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tau, A.br_one]

theorem adj_one : A.adj (1 : M₂) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj, A.st_one]

theorem GL2_one : (1 : M₂) ∈ A.GL2 := by
  rw [GL2_iff]
  refine ⟨⟨1, by rw [adj_one, mul_one, Units.val_one, map_one]⟩, fun M hM => ?_⟩
  rwa [tau_one, one_mul, mul_one]

theorem GL2_mul {g h : M₂} (hg : g ∈ A.GL2) (hh : h ∈ A.GL2) : g * h ∈ A.GL2 := by
  rw [GL2_iff] at hg hh ⊢
  obtain ⟨⟨ug, hug⟩, hXg⟩ := hg
  obtain ⟨⟨uh, huh⟩, hXh⟩ := hh
  refine ⟨⟨uh * ug, ?_⟩, fun M hM => ?_⟩
  · rw [adj_mul, show g * h * (A.adj h * A.adj g) = g * (h * A.adj h) * A.adj g by
        simp only [mul_assoc], huh, ← Algebra.commutes, mul_assoc, hug, ← map_mul, Units.val_mul]
  · rw [tau_mul, show g * h * M * (A.tau h * A.tau g) = g * (h * M * A.tau h) * A.tau g by
        simp only [mul_assoc]]
    exact hXg _ (hXh M hM)

theorem smul_one_eq (u : Rˣ) : (↑u⁻¹ : R) • algebraMap R M₂ (u : R) = 1 := by
  rw [Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

/-- `lem:gl-is-group` (1), the inverse: if `g ∈ GL_2(C)` and `g Adj(g) = u 1_2`, then
`u^{-1} Adj(g)` is a two-sided inverse of `g` in `GL_2(C)`. This uses only that `C` is a
finitely generated `R`-module (Orzech property of `M_2(C)` and `M_2(C)/X`). -/
theorem GL2_inv_spec [Module.Finite R C] {g : M₂} (hg : g ∈ A.GL2) {u : Rˣ}
    (hu : g * A.adj g = algebraMap R M₂ (u : R)) :
    g * ((↑u⁻¹ : R) • A.adj g) = 1 ∧ ((↑u⁻¹ : R) • A.adj g) * g = 1 ∧
      (↑u⁻¹ : R) • A.adj g ∈ A.GL2 := by
  have : Module.Finite R M₂ := inferInstanceAs (Module.Finite R (Fin 2 → Fin 2 → C))
  set gi := (↑u⁻¹ : R) • A.adj g with hgi
  have hr : g * gi = 1 := by rw [hgi, mul_smul_comm, hu, smul_one_eq]
  have hl : gi * g = 1 := CliffAuto.Clifford.mul_eq_one_symm_of_finite (R := R) hr
  refine ⟨hr, hl, ?_⟩
  have hXg := ((GL2_iff A g).1 hg).2
  rw [GL2_iff]
  refine ⟨⟨u⁻¹, ?_⟩, ?_⟩
  · have hag : A.adj g * g = algebraMap R M₂ (u : R) := by
      have := congrArg (fun P => (u : R) • P) hl
      simp only [hgi, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] at this
      rw [this, Algebra.algebraMap_eq_smul_one]
    rw [hgi, adj_smul, adj_adj, smul_mul_assoc, mul_smul_comm, hag, smul_smul,
      Algebra.smul_def, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  · let L : M₂ →ₗ[R] M₂ := LinearMap.mulLeft R g ∘ₗ LinearMap.mulRight R (A.tau g)
    have hL : ∀ M, L M = g * M * A.tau g := fun M => by simp [L, mul_assoc]
    have hτ : A.tau gi * A.tau g = 1 := by rw [← tau_mul, hr, tau_one]
    have hLX : A.X ≤ (A.X).comap L := fun M hM => by
      rw [Submodule.mem_comap, hL]; exact hXg M hM
    let f := (A.X).mapQ (A.X) L hLX
    have e : ∀ N, g * (gi * N * A.tau gi) * A.tau g = N := fun N => by
      calc g * (gi * N * A.tau gi) * A.tau g
          = (g * gi) * N * (A.tau gi * A.tau g) := by simp only [mul_assoc]
        _ = N := by rw [hr, hτ, one_mul, mul_one]
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨N, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨Submodule.Quotient.mk (gi * N * A.tau gi), ?_⟩
      rw [Submodule.mapQ_apply, hL, e]
    have hfi := OrzechProperty.injective_of_surjective_endomorphism f hf
    intro M hM
    have h0 : f (Submodule.Quotient.mk (gi * M * A.tau gi)) = f 0 := by
      rw [Submodule.mapQ_apply, hL, map_zero, Submodule.Quotient.mk_eq_zero, e]
      exact hM
    exact (Submodule.Quotient.mk_eq_zero _).1 (hfi h0)

/-- `GL_2(C)` as a submonoid of `M_2(C)`. -/
def GL2Sub : Submonoid M₂ where
  carrier := A.GL2
  one_mem' := A.GL2_one
  mul_mem' := A.GL2_mul

theorem mul_adj_unit (g : A.GL2Sub) :
    ∃ u : Rˣ, (g : M₂) * A.adj g = algebraMap R M₂ (u : R) :=
  ((GL2_iff A g).1 g.2).1

/-- The unit `Δ(g)` of `g ∈ GL_2(C)`. -/
def detUnit (g : A.GL2Sub) : Rˣ := Classical.choose (A.mul_adj_unit g)

theorem detUnit_spec (g : A.GL2Sub) :
    (g : M₂) * A.adj g = algebraMap R M₂ (A.detUnit g : R) :=
  Classical.choose_spec (A.mul_adj_unit g)

/-- `lem:gl-is-group` (1): `GL_2(C)` is a group, with `g^{-1} = Δ(g)^{-1} Adj(g)`. -/
instance GL2Sub.group [Module.Finite R C] : Group A.GL2Sub :=
  { A.GL2Sub.toMonoid with
    inv := fun g => ⟨(↑(A.detUnit g)⁻¹ : R) • A.adj g,
      (A.GL2_inv_spec g.2 (A.detUnit_spec g)).2.2⟩
    inv_mul_cancel := fun g => Subtype.ext (A.GL2_inv_spec g.2 (A.detUnit_spec g)).2.1 }

theorem detUnit_eq (g : A.GL2Sub) {u : Rˣ} (hu : A.pd g = algebraMap R C (u : R)) :
    A.detUnit g = u := by
  apply Units.ext
  apply A.algebraMap_injective
  rw [← hu, pd_eq, detUnit_spec, algebraMap_fin_two]
  rfl

/-- `lem:gl-is-group` (2): `Δ : GL_2(C) → R^×` is a homomorphism. -/
def detHom : A.GL2Sub →* Rˣ where
  toFun := A.detUnit
  map_one' := A.detUnit_eq 1 (by
    change A.pd 1 = _
    simp [pd, A.st_one, Units.val_one, map_one])
  map_mul' g h := by
    apply A.detUnit_eq
    change A.pd ((g : M₂) * h) = _
    rw [pd_eq, adj_mul, show (g : M₂) * h * (A.adj h * A.adj g) =
        g * (h * A.adj h) * A.adj g by simp only [mul_assoc],
      detUnit_spec A h, ← Algebra.commutes, mul_assoc, detUnit_spec A g, ← map_mul,
      algebraMap_fin_two, mul_comm]
    rfl

theorem mem_SL2_iff (g : A.GL2Sub) : (g : M₂) ∈ A.SL2 ↔ A.detUnit g = 1 := by
  constructor
  · intro h
    exact A.detUnit_eq g (by rw [h.2, Units.val_one, map_one])
  · intro h
    refine ⟨g.2, ?_⟩
    rw [pd_eq, detUnit_spec, h, Units.val_one, map_one]
    rfl

/-- `lem:gl-is-group`: `SL_2(C)` is the kernel of `Δ`, a subgroup of `GL_2(C)`. -/
def SL2Subgroup [Module.Finite R C] : Subgroup A.GL2Sub := A.detHom.ker

theorem mem_SL2Subgroup_iff [Module.Finite R C] (g : A.GL2Sub) :
    g ∈ A.SL2Subgroup ↔ (g : M₂) ∈ A.SL2 := by
  rw [SL2Subgroup, MonoidHom.mem_ker, mem_SL2_iff]
  rfl

theorem SL2_mul_adj {g : M₂} (hg : g ∈ A.SL2) : g * A.adj g = 1 := by
  have := (cond_i A g 1).2 ⟨by rw [hg.2, map_one], hg.1.2.1⟩
  rwa [map_one] at this

theorem SL2_one : (1 : M₂) ∈ A.SL2 :=
  ⟨A.GL2_one, by simp [pd, A.st_one]⟩

theorem SL2_mul {g h : M₂} (hg : g ∈ A.SL2) (hh : h ∈ A.SL2) : g * h ∈ A.SL2 := by
  refine ⟨A.GL2_mul hg.1 hh.1, ?_⟩
  rw [pd_eq, adj_mul, show g * h * (A.adj h * A.adj g) = g * (h * A.adj h) * A.adj g by
    simp only [mul_assoc], SL2_mul_adj A hh, mul_one, SL2_mul_adj A hg, Matrix.one_apply_eq]

theorem SL2_adj [Module.Finite R C] {g : M₂} (hg : g ∈ A.SL2) :
    A.adj g ∈ A.SL2 ∧ A.adj g * g = 1 := by
  have h := A.GL2_inv_spec hg.1 (u := 1) (by rw [SL2_mul_adj A hg, Units.val_one, map_one])
  simp only [inv_one, Units.val_one, one_smul] at h
  refine ⟨⟨h.2.2, ?_⟩, h.2.1⟩
  rw [pd_eq, adj_adj, h.2.1, Matrix.one_apply_eq]

/-- `SL_2(C)` as a submonoid of `M_2(C)`. -/
def SL2Sub : Submonoid M₂ where
  carrier := A.SL2
  one_mem' := A.SL2_one
  mul_mem' := A.SL2_mul

/-- `lem:gl-is-group`: `SL_2(C)` is a group, with `g^{-1} = Adj(g)`. -/
instance SL2Sub.group [Module.Finite R C] : Group A.SL2Sub :=
  { A.SL2Sub.toMonoid with
    inv := fun g => ⟨A.adj g, (A.SL2_adj g.2).1⟩
    inv_mul_cancel := fun g => Subtype.ext (A.SL2_adj g.2).2 }

end GL2

end InvAlg

/-! ## Part B. Orders and their base changes `R ⊗ 𝒪` -/

/-- The data of a Clifford-stable order needed for `sec:our-group-schemes`, over `ℤ`: the
restrictions of `x ↦ x^*` and `x ↦ x̄` to `𝒪`, the submodules `𝒪 ∩ Vec(q_ℚ)`, `𝒪 ∩ W_ℚ` and
`𝒪 ∩ Clf(q_ℚ)_+` (each with torsion-free, hence free, quotient), and a retraction
`ret : 𝒪 → ℤ` of `ℤ → 𝒪` (it exists because `ℤ·1` is a direct summand of `𝒪`). -/
structure OrdData (O : Type u) [Ring O] where
  st : O →ₗ[ℤ] O
  br : O →ₗ[ℤ] O
  st_mul : ∀ x y, st (x * y) = st y * st x
  br_mul : ∀ x y, br (x * y) = br y * br x
  st_st : ∀ x, st (st x) = x
  br_br : ∀ x, br (br x) = x
  st_one : st 1 = 1
  br_one : br 1 = 1
  vec : Submodule ℤ O
  wv : Submodule ℤ O
  ev : Submodule ℤ O
  ret : O →ₗ[ℤ] ℤ
  ret_one : ret 1 = 1
  one_ev : (1 : O) ∈ ev
  ev_mul : ∀ x ∈ ev, ∀ y ∈ ev, x * y ∈ ev
  st_ev : ∀ x ∈ ev, st x ∈ ev
  brst_ev : ∀ x ∈ ev, br (st x) = x
  free_vec : Module.Free ℤ (O ⧸ vec)
  free_wv : Module.Free ℤ (O ⧸ wv)
  free_ev : Module.Free ℤ (O ⧸ ev)

namespace OrdData

variable {O : Type u} [Ring O]

section BaseChange

variable (R : Type u) [CommRing R]

/-- `P ⊗ R ⊆ 𝒪 ⊗ R`, the image of `R ⊗ P → R ⊗ 𝒪`. -/
def Pb (P : Submodule ℤ O) : Submodule R (R ⊗[ℤ] O) := LinearMap.range (P.subtype.baseChange R)

theorem tmul_mem_Pb (P : Submodule ℤ O) (r : R) {p : O} (hp : p ∈ P) : r ⊗ₜ[ℤ] p ∈ Pb R P :=
  ⟨r ⊗ₜ ⟨p, hp⟩, rfl⟩

theorem baseChange_anti {f : O →ₗ[ℤ] O} (hf : ∀ x y, f (x * y) = f y * f x)
    (x y : R ⊗[ℤ] O) : f.baseChange R (x * y) = f.baseChange R y * f.baseChange R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, mul_add, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, add_mul, hy, hy']
    | tmul s b => simp [Algebra.TensorProduct.tmul_mul_tmul, hf, mul_comm]

theorem baseChange_invol {f : O →ₗ[ℤ] O} (hf : ∀ x, f (f x) = x) (x : R ⊗[ℤ] O) :
    f.baseChange R (f.baseChange R x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | tmul r a => simp [hf]

theorem baseChange_alg {f : O →ₗ[ℤ] O} (hf : f 1 = 1) (r : R) :
    f.baseChange R (algebraMap R (R ⊗[ℤ] O) r) = algebraMap R (R ⊗[ℤ] O) r := by
  simp [Algebra.TensorProduct.algebraMap_apply, hf]

theorem baseChange_mem {f : O →ₗ[ℤ] O} {P : Submodule ℤ O} (hf : ∀ x ∈ P, f x ∈ P)
    {x : R ⊗[ℤ] O} (hx : x ∈ Pb R P) : f.baseChange R x ∈ Pb R P := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simpa using Submodule.add_mem _ hz hz'
  | tmul r p => simpa using tmul_mem_Pb R P r (hf p p.2)

theorem baseChange_eq_of_mem {f : O →ₗ[ℤ] O} {P : Submodule ℤ O} (hf : ∀ x ∈ P, f x = x)
    {x : R ⊗[ℤ] O} (hx : x ∈ Pb R P) : f.baseChange R x = x := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul r p => simp [hf p p.2]

theorem Pb_mul {P : Submodule ℤ O} (hP : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) {x y : R ⊗[ℤ] O}
    (hx : x ∈ Pb R P) (hy : y ∈ Pb R P) : x * y ∈ Pb R P := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨z', rfl⟩ := hy
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simpa [add_mul] using Submodule.add_mem _ h₁ h₂
  | tmul r p =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simpa [mul_add] using Submodule.add_mem _ h₁ h₂
    | tmul s p' =>
      simpa [Algebra.TensorProduct.tmul_mul_tmul] using
        tmul_mem_Pb R P (r * s) (hP _ p.2 _ p'.2)

/-- `P ⊗ R` is spanned by `1 ⊗ e_j` for a basis `e` of `P`. -/
theorem Pb_eq_span (P : Submodule ℤ O) {κ : Type*} (b : Module.Basis κ ℤ P) :
    Pb R P = Submodule.span R (Set.range fun j => (1 : R) ⊗ₜ[ℤ] ((b j : P) : O)) := by
  rw [Pb, LinearMap.range_eq_map, ← (b.baseChange R).span_eq, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext fun j => by simp))

/-- An `R`-linear condition holds on a span iff it holds on the generators. -/
theorem forall_span_iff {M : Type*} [AddCommGroup M] [Module R M] (L : M →ₗ[R] M)
    (P T : Submodule R M) {κ : Type*} (v : κ → M) (hT : T = Submodule.span R (Set.range v)) :
    (∀ x ∈ T, L x ∈ P) ↔ ∀ j, L (v j) ∈ P := by
  subst hT
  constructor
  · exact fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h x hx
    have : Submodule.span R (Set.range v) ≤ P.comap L :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    exact this hx

end BaseChange

section Coordinates

variable [Module.Free ℤ O] [Module.Finite ℤ O] (R : Type u) [CommRing R]

/-- The coordinate functionals of `𝒪/P` composed with `𝒪 → 𝒪/P`, on the basis `bF` of `𝒪`. -/
def phi (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)]
    (k : Module.Free.ChooseBasisIndex ℤ (O ⧸ P)) (i : Fin (rk O)) : ℤ :=
  (Module.Free.chooseBasis ℤ (O ⧸ P)).repr (P.mkQ (bF O i)) k

theorem repr_mkQ_baseChange (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)] (x : R ⊗[ℤ] O) (k) :
    ((Module.Free.chooseBasis ℤ (O ⧸ P)).baseChange R).repr (P.mkQ.baseChange R x) k =
      ∑ i, (B O R).repr x i * (phi P k i : R) := by
  conv_lhs => rw [← (B O R).sum_repr x]
  simp only [map_sum, map_smul, B_apply, LinearMap.baseChange_tmul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.baseChange_repr_tmul,
    zsmul_eq_mul, mul_one, phi, Submodule.mkQ_apply]

/-- **Membership in `P ⊗ R` is linear in coordinates.** For `P ⊆ 𝒪` with free quotient
(right exactness of `R ⊗ -`): `x ∈ P ⊗ R` iff `Σ_i x_i φ_k(e_i) = 0` for all `k`. -/
theorem mem_Pb_iff (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)] (x : R ⊗[ℤ] O) :
    x ∈ Pb R P ↔ ∀ k, ∑ i, (B O R).repr x i * (phi P k i : R) = 0 := by
  have hex := lTensor_exact R (LinearMap.exact_subtype_mkQ P) (Submodule.mkQ_surjective P)
  have h1 : x ∈ Pb R P ↔ P.mkQ.baseChange R x = 0 := by
    rw [Pb, LinearMap.mem_range]
    exact (hex x).symm
  rw [h1]
  simp only [← repr_mkQ_baseChange]
  constructor
  · intro h k; simp [h]
  · intro h
    exact ((Module.Free.chooseBasis ℤ (O ⧸ P)).baseChange R).ext_elem fun k => by simpa using h k

end Coordinates

end OrdData

namespace OrdData

variable {O : Type u} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (D : OrdData O)

section Alg

omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem orderMap_baseChange (g : O →ₗ[ℤ] O) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R ⊗[ℤ] O) :
    orderMap f (g.baseChange R x) = g.baseChange S (orderMap f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp [orderMap_tmul]

variable (R : Type u) [CommRing R]

/-- `ret ⊗ R : R ⊗ 𝒪 → R`. -/
def retR : R ⊗[ℤ] O →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid ℤ R R).toLinearMap ∘ₗ D.ret.baseChange R

omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem retR_tmul (r : R) (a : O) : D.retR R (r ⊗ₜ a) = (D.ret a : R) * r := by
  simp [retR, zsmul_eq_mul]

omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem retR_alg (r : R) : D.retR R (algebraMap R (R ⊗[ℤ] O) r) = r := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    retR_tmul, D.ret_one, Int.cast_one, one_mul]

theorem retR_eq_sum (x : R ⊗[ℤ] O) :
    D.retR R x = ∑ i, (B O R).repr x i * (D.ret (bF O i) : R) := by
  conv_lhs => rw [← (B O R).sum_repr x]
  simp only [map_sum, map_smul, B_apply, retR_tmul, one_mul, smul_eq_mul, mul_comm]

theorem retR_natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : R ⊗[ℤ] O) :
    f (D.retR R x) = D.retR S (orderMap f x) := by
  simp only [retR_eq_sum, map_sum, map_mul, map_intCast, repr_orderMap]

/-- The involution data on `R ⊗ 𝒪`: `x^*`, `x̄` extended `R`-linearly, `Vec`, `W`, `C_+` read
as `(𝒪 ∩ Vec(q_ℚ)) ⊗ R`, `(𝒪 ∩ W_ℚ) ⊗ R`, `(𝒪 ∩ Clf_+) ⊗ R`, and "`∈ R`" as `∈ ℤ·1 ⊗ R`. -/
def alg : InvAlg R (R ⊗[ℤ] O) where
  st := D.st.baseChange R
  br := D.br.baseChange R
  st_mul := baseChange_anti R D.st_mul
  br_mul := baseChange_anti R D.br_mul
  st_st := baseChange_invol R D.st_st
  br_br := baseChange_invol R D.br_br
  st_alg := baseChange_alg R D.st_one
  br_alg := baseChange_alg R D.br_one
  vec := Pb R D.vec
  wv := Pb R D.wv
  ev := Pb R D.ev
  ret := D.retR R
  ret_alg := D.retR_alg R
  one_ev := by rw [Algebra.TensorProduct.one_def]; exact tmul_mem_Pb R _ 1 D.one_ev
  ev_mul := fun _ hx _ hy => Pb_mul R D.ev_mul hx hy
  st_ev := fun _ hx => baseChange_mem R D.st_ev hx
  brst_ev := fun x hx => by
    have := baseChange_eq_of_mem R (f := D.br ∘ₗ D.st) (fun y hy => D.brst_ev y hy) hx
    rwa [LinearMap.baseChange_comp] at this

theorem mem_one_iff (x : R ⊗[ℤ] O) :
    x ∈ (1 : Submodule R (R ⊗[ℤ] O)) ↔ x - algebraMap R _ (D.retR R x) = 0 := by
  rw [Submodule.mem_one, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩; rw [retR_alg]
  · intro h; exact ⟨_, h.symm⟩

end Alg

/-! ### Natural elements and their coordinate equations -/

/-- A natural `R ⊗ 𝒪`-valued function of coordinates `c : ι → R`. -/
structure ONat (ι : Type) where
  toFun : ∀ (R : Type u) [CommRing R], (ι → R) → R ⊗[ℤ] O
  natural : ∀ (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) (c : ι → R),
    orderMap f (toFun R c) = toFun S (f ∘ c)

namespace ONat

variable {D} {ι : Type}

instance : Mul (ONat (O := O) ι) :=
  ⟨fun y z => ⟨fun R _ c => y.toFun R c * z.toFun R c, fun R S _ _ f c => by
    rw [map_mul, y.natural, z.natural]⟩⟩
instance : Add (ONat (O := O) ι) :=
  ⟨fun y z => ⟨fun R _ c => y.toFun R c + z.toFun R c, fun R S _ _ f c => by
    rw [map_add, y.natural, z.natural]⟩⟩
instance : Sub (ONat (O := O) ι) :=
  ⟨fun y z => ⟨fun R _ c => y.toFun R c - z.toFun R c, fun R S _ _ f c => by
    rw [map_sub, y.natural, z.natural]⟩⟩
instance : One (ONat (O := O) ι) := ⟨⟨fun _ _ _ => 1, fun _ _ _ _ _ _ => map_one _⟩⟩

@[simp] theorem mul_toFun (y z : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (y * z).toFun R c = y.toFun R c * z.toFun R c := rfl
@[simp] theorem add_toFun (y z : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (y + z).toFun R c = y.toFun R c + z.toFun R c := rfl
@[simp] theorem sub_toFun (y z : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (y - z).toFun R c = y.toFun R c - z.toFun R c := rfl
@[simp] theorem one_toFun (R : Type u) [CommRing R] (c : ι → R) :
    (1 : ONat (O := O) ι).toFun R c = 1 := rfl

theorem orderMap_equivFun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin (rk O) → R) :
    orderMap f ((B O R).equivFun.symm v) = (B O S).equivFun.symm (f ∘ v) :=
  (B O S).ext_elem fun i => by
    rw [repr_orderMap, ← Module.Basis.equivFun_apply, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

/-- The element with coordinates `c ∘ p`. -/
def ofCoords (p : Fin (rk O) → ι) : ONat (O := O) ι :=
  ⟨fun R _ c => (B O R).equivFun.symm (fun j => c (p j)), fun R S _ _ f c => by
    rw [orderMap_equivFun]; rfl⟩

/-- The constant `1 ⊗ o`. -/
def const (o : O) : ONat (O := O) ι :=
  ⟨fun _ _ _ => 1 ⊗ₜ o, fun _ _ _ _ f _ => by rw [orderMap_tmul, map_one]⟩

/-- `x ↦ x^*`. -/
def stE (D : OrdData O) (y : ONat (O := O) ι) : ONat (O := O) ι :=
  ⟨fun R _ c => D.st.baseChange R (y.toFun R c), fun R S _ _ f c => by
    rw [orderMap_baseChange, y.natural]⟩

/-- `x ↦ x̄`. -/
def brE (D : OrdData O) (y : ONat (O := O) ι) : ONat (O := O) ι :=
  ⟨fun R _ c => D.br.baseChange R (y.toFun R c), fun R S _ _ f c => by
    rw [orderMap_baseChange, y.natural]⟩

@[simp] theorem stE_toFun (y : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (stE D y).toFun R c = (D.alg R).st (y.toFun R c) := rfl
@[simp] theorem brE_toFun (y : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (brE D y).toFun R c = (D.alg R).br (y.toFun R c) := rfl
@[simp] theorem const_toFun (o : O) (R : Type u) [CommRing R] (c : ι → R) :
    (const o : ONat (O := O) ι).toFun R c = 1 ⊗ₜ o := rfl

/-- `x ↦ ret(x)·1`. -/
def scalOf (D : OrdData O) (y : ONat (O := O) ι) : ONat (O := O) ι :=
  ⟨fun R _ c => algebraMap R _ (D.retR R (y.toFun R c)), fun R S _ _ f c => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
      orderMap_tmul, retR_natural, y.natural]⟩

/-- The coordinates of `y`. -/
def coordP (y : ONat (O := O) ι) (k : Fin (rk O)) : NatPoly.{u} ι where
  toFun R _ c := (B O R).repr (y.toFun R c) k
  natural R S _ _ f c := by rw [← repr_orderMap, y.natural]

theorem coordP_iff (y : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (∀ k, (y.coordP k).toFun R c = 0) ↔ y.toFun R c = 0 := by
  constructor
  · intro h; exact (B O R).ext_elem fun k => by rw [map_zero, Finsupp.zero_apply]; exact h k
  · intro h k; change (B O R).repr _ k = 0; simp [h]

/-- The equations of `y ∈ P ⊗ R`. -/
def memP (y : ONat (O := O) ι) (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)]
    (k : Module.Free.ChooseBasisIndex ℤ (O ⧸ P)) : NatPoly.{u} ι where
  toFun R _ c := ∑ i, (B O R).repr (y.toFun R c) i * (phi P k i : R)
  natural R S _ _ f c := by
    simp only [map_sum, map_mul, map_intCast, repr_orderMap, ← y.natural]

theorem memP_iff (y : ONat (O := O) ι) (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)]
    (R : Type u) [CommRing R] (c : ι → R) :
    (∀ k, (y.memP P k).toFun R c = 0) ↔ y.toFun R c ∈ Pb R P :=
  (mem_Pb_iff R P _).symm

/-- The equations of `y ∈ ℤ·1 ⊗ R`: `y - ret(y)·1 = 0`. -/
def sclP (D : OrdData O) (y : ONat (O := O) ι) : Fin (rk O) → NatPoly.{u} ι :=
  (y - scalOf D y).coordP

theorem sclP_iff (y : ONat (O := O) ι) (R : Type u) [CommRing R] (c : ι → R) :
    (∀ k, (sclP D y k).toFun R c = 0) ↔ y.toFun R c ∈ (1 : Submodule R (R ⊗[ℤ] O)) := by
  rw [sclP, coordP_iff, D.mem_one_iff]; rfl

/-- `ret(y)` as a natural function. -/
def retP (D : OrdData O) (y : ONat (O := O) ι) : NatPoly.{u} ι where
  toFun R _ c := D.retR R (y.toFun R c)
  natural R S _ _ f c := by rw [retR_natural, y.natural]

end ONat

end OrdData

/-! ## Part C. Representable submonoid functors -/

section Rep

variable (M : CommRingCat.{u} → Type u) [∀ R, Monoid (M R)]
  (φ : ∀ {R S : CommRingCat.{u}}, (R ⟶ S) → M R →* M S) (φ_id : ∀ R x, φ (𝟙 R) x = x)
  (φ_comp : ∀ {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) x, φ (f ≫ g) x = φ g (φ f x))
  (X : ∀ R : CommRingCat.{u}, Submonoid (M R))
  {ι : Type} {K : Type*} (E : K → NatPoly.{u} ι)
  (co : ∀ R : CommRingCat.{u}, X R → ι → R) (dec : ∀ R : CommRingCat.{u}, (ι → R) → M R)
  (dec_co : ∀ R x, dec R (co R x) = x)
  (dec_nat : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) (c : ι → R),
    dec S (f.hom ∘ c) = φ f (dec R c))
  (zl : ∀ (R : CommRingCat.{u}) c, (∀ k, (E k).toFun R c = 0) ↔ ∃ x, co R x = c)

include φ_id φ_comp dec_co dec_nat zl

theorem rep_map {R S : CommRingCat.{u}} (f : R ⟶ S) (x : X R) :
    ∃ y : X S, (y : M S) = φ f (x : M R) ∧ co S y = f.hom ∘ co R x := by
  have hz : ∀ k, (E k).toFun S (f.hom ∘ co R x) = 0 := fun k => by
    rw [← (E k).natural, (zl R _).2 ⟨x, rfl⟩ k, map_zero]
  obtain ⟨y, hy⟩ := (zl S _).1 hz
  refine ⟨y, ?_, hy⟩
  rw [← dec_co S y, hy, dec_nat, dec_co]

/-- The induced map `X(R) → X(S)`. -/
def repMap {R S : CommRingCat.{u}} (f : R ⟶ S) : X R →* X S where
  toFun x := ⟨φ f (x : M R), by
    obtain ⟨y, hy, -⟩ := rep_map M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x
    rw [← hy]; exact y.2⟩
  map_one' := Subtype.ext (map_one (φ f))
  map_mul' x y := Subtype.ext (map_mul (φ f) (x : M R) y)

theorem repMap_co {R S : CommRingCat.{u}} (f : R ⟶ S) (x : X R) :
    co S (repMap M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x) = f.hom ∘ co R x := by
  obtain ⟨y, hy, hco⟩ := rep_map M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x
  have : repMap M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x = y := Subtype.ext hy.symm
  rw [this, hco]

/-- The monoid functor `R ↦ X(R)`. -/
def repFunctor : CommRingCat.{u} ⥤ MonCat.{u} where
  obj R := MonCat.of (X R)
  map f := MonCat.ofHom (repMap M φ φ_id φ_comp X E co dec dec_co dec_nat zl f)
  map_id R := by
    apply MonCat.hom_ext; ext x : 1; apply Subtype.ext
    exact φ_id R (x : M R)
  map_comp f g := by
    apply MonCat.hom_ext; ext x : 1; apply Subtype.ext
    exact φ_comp f g (x : M _)

theorem co_injective (R : CommRingCat.{u}) : Function.Injective (co R) := fun x y h =>
  Subtype.ext (by rw [← dec_co R x, ← dec_co R y, h])

/-- The coordinates identify `X(R)` with the zero locus of `E`. -/
def repEquiv (R : CommRingCat.{u}) : X R ≃ ZeroLocus E R :=
  zeroLocusEquiv E (co R) (co_injective M φ φ_id φ_comp X E co dec dec_co dec_nat zl R)
    (fun x k => (zl R _).2 ⟨x, rfl⟩ k) (fun c hc => (zl R c).1 hc)

/-- **Representability**: `R ↦ X(R)` is represented by `ℤ[x_i]/(E)`. -/
def repIso : coyoneda.obj (op (coordRing E)) ≅
    repFunctor M φ φ_id φ_comp X E co dec dec_co dec_nat zl ⋙ forget MonCat :=
  coyonedaIso E _ (repEquiv M φ φ_id φ_comp X E co dec dec_co dec_nat zl)
    (fun f x => repMap_co M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x)

variable (inv : ∀ R : CommRingCat.{u}, X R → X R) (hinv : ∀ R x, inv R x * x = 1)

/-- The group structure on `X(R)` given by `inv`. -/
@[reducible] def repGroup (R : CommRingCat.{u}) : Group (X R) :=
  { (X R).toMonoid with inv := inv R, inv_mul_cancel := hinv R }

/-- The group functor `R ↦ X(R)`. -/
def repGrpFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := @GrpCat.of (X R) (repGroup M X inv hinv R)
  map {R S} f := @GrpCat.ofHom (X R) (X S) (repGroup M X inv hinv R) (repGroup M X inv hinv S)
    (repMap M φ φ_id φ_comp X E co dec dec_co dec_nat zl f)
  map_id R := by
    apply GrpCat.hom_ext; ext x : 1; apply Subtype.ext
    exact φ_id R (x : M R)
  map_comp f g := by
    apply GrpCat.hom_ext; ext x : 1; apply Subtype.ext
    exact φ_comp f g (x : M _)

/-- **Representability** of the group functor `R ↦ X(R)` by `ℤ[x_i]/(E)`. -/
def repGrpIso : coyoneda.obj (op (coordRing E)) ≅
    repGrpFunctor M φ φ_id φ_comp X E co dec dec_co dec_nat zl inv hinv ⋙ forget GrpCat :=
  coyonedaIso E _ (repEquiv M φ φ_id φ_comp X E co dec dec_co dec_nat zl)
    (fun f x => repMap_co M φ φ_id φ_comp X E co dec dec_co dec_nat zl f x)

end Rep

/-! ## Part D. The equations of `(𝒪⊗R)^mon`, `(𝒪⊗R)^×`, `Spin`, `GL_2`, `SL_2` -/

namespace OrdData

variable {O : Type u} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (D : OrdData O)

instance freeVec : Module.Free ℤ (O ⧸ D.vec) := D.free_vec
instance freeWv : Module.Free ℤ (O ⧸ D.wv) := D.free_wv
instance freeEv : Module.Free ℤ (O ⧸ D.ev) := D.free_ev

/-- A `ℤ`-basis of `P ⊆ 𝒪`. -/
abbrev bP (P : Submodule ℤ O) := Module.Free.chooseBasis ℤ P

/-- The `ℤ`-basis vectors `e_j` of `𝒪 ∩ Vec(q_ℚ)`, as elements of `𝒪`. -/
abbrev eV (j : Module.Free.ChooseBasisIndex ℤ D.vec) : O := ((bP D.vec j : D.vec) : O)

/-- The `ℤ`-basis vectors of `𝒪 ∩ W_ℚ`, as elements of `𝒪`. -/
abbrev eW (j : Module.Free.ChooseBasisIndex ℤ D.wv) : O := ((bP D.wv j : D.wv) : O)

variable (R : Type u) [CommRing R]

theorem conj_forall_iff (x : R ⊗[ℤ] O) (P : Submodule ℤ O) :
    (∀ v ∈ Pb R P, x * v * (D.alg R).st x ∈ Pb R P) ↔
      ∀ j, x * (1 ⊗ₜ ((bP P j : P) : O)) * (D.alg R).st x ∈ Pb R P := by
  have := forall_span_iff R ((D.alg R).conjL x) (Pb R P) (Pb R P) _ (Pb_eq_span R P (bP P))
  simpa only [InvAlg.conjL_apply] using this

/-- `x ↦ u x y + w x̄ z`. -/
def lin2 (u w y z : R ⊗[ℤ] O) : R ⊗[ℤ] O →ₗ[R] R ⊗[ℤ] O :=
  LinearMap.mulLeft R u ∘ₗ LinearMap.mulRight R y +
    LinearMap.mulLeft R w ∘ₗ LinearMap.mulRight R z ∘ₗ (D.alg R).br

theorem lin2_apply (u w y z x : R ⊗[ℤ] O) :
    D.lin2 R u w y z x = u * x * y + w * (D.alg R).br x * z := by
  simp [lin2, mul_assoc]

theorem lin2_forall_iff (u w y z : R ⊗[ℤ] O) (P : Submodule R (R ⊗[ℤ] O)) :
    (∀ x ∈ Pb R D.vec, u * x * y + w * (D.alg R).br x * z ∈ P) ↔
      ∀ j, u * (1 ⊗ₜ D.eV j) * y + w * (D.alg R).br (1 ⊗ₜ D.eV j) * z ∈ P := by
  have := forall_span_iff R (D.lin2 R u w y z) P (Pb R D.vec) _ (Pb_eq_span R D.vec (bP D.vec))
  simpa only [lin2_apply] using this

open ONat

variable {ι : Type}

theorem forall_elim {α β : Type*} (f : α → NatPoly.{u} ι) (g : β → NatPoly.{u} ι) (c : ι → R) :
    (∀ k, (Sum.elim f g k).toFun R c = 0) ↔ (∀ a, (f a).toFun R c = 0) ∧ ∀ b, (g b).toFun R c = 0 :=
  Sum.forall

/-- The equations of `y_j ∈ P ⊗ R` for a family `y_j`. -/
def famP (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)] {J : Type*} (ys : J → ONat (O := O) ι)
    (jk : J × Module.Free.ChooseBasisIndex ℤ (O ⧸ P)) : NatPoly.{u} ι :=
  (ys jk.1).memP P jk.2

theorem famP_iff (P : Submodule ℤ O) [Module.Free ℤ (O ⧸ P)] {J : Type*}
    (ys : J → ONat (O := O) ι) (c : ι → R) :
    (∀ k, (famP P ys k).toFun R c = 0) ↔ ∀ j, (ys j).toFun R c ∈ Pb R P := by
  constructor
  · intro h j; exact (memP_iff (ys j) P R c).1 fun k => h (j, k)
  · intro h jk; exact (memP_iff (ys jk.1) P R c).2 (h jk.1) jk.2

/-- The equations of `y_j ∈ ℤ·1 ⊗ R` for a family `y_j`. -/
def sclFam {J : Type*} (ys : J → ONat (O := O) ι) (jk : J × Fin (rk O)) : NatPoly.{u} ι :=
  sclP D (ys jk.1) jk.2

theorem sclFam_iff {J : Type*} (ys : J → ONat (O := O) ι) (c : ι → R) :
    (∀ k, (D.sclFam ys k).toFun R c = 0) ↔
      ∀ j, (ys j).toFun R c ∈ (1 : Submodule R (R ⊗[ℤ] O)) := by
  constructor
  · intro h j; exact (sclP_iff (D := D) (ys j) R c).1 fun k => h (j, k)
  · intro h jk; exact (sclP_iff (D := D) (ys jk.1) R c).2 (h jk.1) jk.2

/-- The equations of `y ∈ (𝒪 ⊗ R)^mon`. -/
def monPolys (y : ONat (O := O) ι) :=
  Sum.elim (sclP D (y * brE D y)) (famP D.vec fun j => y * const (D.eV j) * stE D y)

theorem monPolys_iff (y : ONat (O := O) ι) (c : ι → R) :
    (∀ k, (D.monPolys y k).toFun R c = 0) ↔ y.toFun R c ∈ (D.alg R).mon := by
  rw [monPolys, forall_elim, sclP_iff, famP_iff]
  exact and_congr Iff.rfl (D.conj_forall_iff R _ D.vec).symm

/-- The equations of `y ∈ Spin(𝒪 ⊗ R)`. -/
def spinPolys (y : ONat (O := O) ι) :=
  Sum.elim (y.memP D.ev) (Sum.elim (D.monPolys y) (Sum.elim (coordP (y * stE D y - 1))
    (famP D.wv fun j => y * const (D.eW j) * stE D y)))

theorem spinPolys_iff (y : ONat (O := O) ι) (c : ι → R) :
    (∀ k, (D.spinPolys y k).toFun R c = 0) ↔ y.toFun R c ∈ (D.alg R).spin := by
  rw [spinPolys, forall_elim, forall_elim, forall_elim, memP_iff, monPolys_iff, coordP_iff,
    famP_iff, sub_toFun, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (D.conj_forall_iff R _ D.wv).symm))

/-- The equations of items (2)-(6) of `def:gl2` for the matrix `(a b; c d)`. -/
def corePolys (a b c d : ONat (O := O) ι) :=
  Sum.elim (Sum.elim (coordP (a * stE D b - b * stE D a)) (coordP (c * stE D d - d * stE D c)))
  (Sum.elim (Sum.elim (Sum.elim (sclP D (a * brE D a)) (sclP D (b * brE D b)))
      (Sum.elim (sclP D (c * brE D c)) (sclP D (d * brE D d))))
    (Sum.elim (Sum.elim ((a * brE D c).memP D.vec) ((b * brE D d).memP D.vec))
      (Sum.elim (Sum.elim
          (D.sclFam fun j => a * const (D.eV j) * brE D b + b * brE D (const (D.eV j)) * brE D a)
          (D.sclFam fun j => c * const (D.eV j) * brE D d + d * brE D (const (D.eV j)) * brE D c))
        (famP D.vec fun j =>
          a * const (D.eV j) * brE D d + b * brE D (const (D.eV j)) * brE D c))))

theorem corePolys_iff (a b c d : ONat (O := O) ι) (x : ι → R)
    (g : Matrix (Fin 2) (Fin 2) (R ⊗[ℤ] O)) (h00 : a.toFun R x = g 0 0) (h01 : b.toFun R x = g 0 1)
    (h10 : c.toFun R x = g 1 0) (h11 : d.toFun R x = g 1 1) :
    (∀ k, (D.corePolys a b c d k).toFun R x = 0) ↔
    ((g 0 0 * (D.alg R).st (g 0 1) = g 0 1 * (D.alg R).st (g 0 0) ∧
        g 1 0 * (D.alg R).st (g 1 1) = g 1 1 * (D.alg R).st (g 1 0)) ∧
    ((D.alg R).nrd (g 0 0) ∈ (1 : Submodule R (R ⊗[ℤ] O)) ∧
      (D.alg R).nrd (g 0 1) ∈ (1 : Submodule R (R ⊗[ℤ] O)) ∧
      (D.alg R).nrd (g 1 0) ∈ (1 : Submodule R (R ⊗[ℤ] O)) ∧
      (D.alg R).nrd (g 1 1) ∈ (1 : Submodule R (R ⊗[ℤ] O))) ∧
    (g 0 0 * (D.alg R).br (g 1 0) ∈ (D.alg R).vec ∧ g 0 1 * (D.alg R).br (g 1 1) ∈ (D.alg R).vec) ∧
    (∀ y ∈ (D.alg R).vec, g 0 0 * y * (D.alg R).br (g 0 1) + g 0 1 * (D.alg R).br y *
        (D.alg R).br (g 0 0) ∈ (1 : Submodule R (R ⊗[ℤ] O)) ∧
      g 1 0 * y * (D.alg R).br (g 1 1) + g 1 1 * (D.alg R).br y * (D.alg R).br (g 1 0) ∈
        (1 : Submodule R (R ⊗[ℤ] O))) ∧
    (∀ y ∈ (D.alg R).vec, g 0 0 * y * (D.alg R).br (g 1 1) + g 0 1 * (D.alg R).br y *
        (D.alg R).br (g 1 0) ∈ (D.alg R).vec)) := by
  rw [corePolys, forall_elim, forall_elim, forall_elim, forall_elim, forall_elim, forall_elim,
    forall_elim, forall_elim, forall_elim, forall_elim, coordP_iff, coordP_iff, sclP_iff, sclP_iff,
    sclP_iff, sclP_iff, memP_iff, memP_iff, sclFam_iff, sclFam_iff, famP_iff, sub_toFun,
    sub_toFun, sub_eq_zero, sub_eq_zero]
  have hv : (D.alg R).vec = Pb R D.vec := rfl
  simp only [imp_and, forall_and, hv]
  rw [D.lin2_forall_iff, D.lin2_forall_iff, D.lin2_forall_iff]
  simp only [mul_toFun, add_toFun, stE_toFun, brE_toFun, const_toFun, h00, h01, h10, h11,
    InvAlg.nrd, and_assoc]

end OrdData

/-! ## Part E. The functors and their representing rings -/

theorem simple_zl (M : CommRingCat.{u} → Type u) [∀ R, Monoid (M R)]
    (X : ∀ R : CommRingCat.{u}, Submonoid (M R))
    {ι : Type} {K : Type*} (E : K → NatPoly.{u} ι)
    (co' : ∀ R : CommRingCat.{u}, M R → ι → R) (dec : ∀ R : CommRingCat.{u}, (ι → R) → M R)
    (hcd : ∀ R c, co' R (dec R c) = c)
    (hE : ∀ (R : CommRingCat.{u}) c, (∀ k, (E k).toFun R c = 0) ↔ dec R c ∈ X R)
    (hdc : ∀ R x, dec R (co' R x) = x) (R : CommRingCat.{u}) (c : ι → R) :
    (∀ k, (E k).toFun R c = 0) ↔ ∃ x : X R, co' R x = c := by
  rw [hE]
  constructor
  · intro h; exact ⟨⟨_, h⟩, hcd R c⟩
  · rintro ⟨x, rfl⟩; rw [hdc]; exact x.2

namespace OrdData

variable {O : Type u} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (D : OrdData O)

open ONat

theorem repr_equivFun_symm (R : Type u) [CommRing R] (v : Fin (rk O) → R) (k : Fin (rk O)) :
    (B O R).repr ((B O R).equivFun.symm v) k = v k := by
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

variable (O) in
/-- The ring functor `R ↦ M_2(𝒪 ⊗ R)`. -/
def matFunctor : CommRingCat.{u} ⥤ RingCat.{u} where
  obj R := RingCat.of (Matrix (Fin 2) (Fin 2) (R ⊗[ℤ] O))
  map f := RingCat.ofHom (orderMap f.hom).mapMatrix
  map_id R := by
    apply RingCat.hom_ext; apply RingHom.ext; intro g; funext i j; exact orderMap_id (g i j)
  map_comp f g := by
    apply RingCat.hom_ext; apply RingHom.ext; intro x; funext i j
    exact orderMap_comp f.hom g.hom (x i j)

/-! ### Coordinates on `𝒪 ⊗ R` -/

/-- Coordinates in the basis `1 ⊗ e_i`. -/
def co1 (R : CommRingCat.{u}) (x : R ⊗[ℤ] O) : Fin (rk O) → R :=
  fun k => (B O R).repr x k

/-- The element with given coordinates. -/
def dec1 (R : CommRingCat.{u}) (c : Fin (rk O) → R) : R ⊗[ℤ] O :=
  (B O R).equivFun.symm c

theorem dec1_co1 (R : CommRingCat.{u}) (x : R ⊗[ℤ] O) : dec1 R (co1 R x) = x :=
  (B O R).equivFun.symm_apply_apply x

theorem co1_dec1 (R : CommRingCat.{u}) (c) : co1 (O := O) R (dec1 R c) = c :=
  funext fun k => repr_equivFun_symm R c k

theorem dec1_nat {R S : CommRingCat.{u}} (f : R ⟶ S) (c : Fin (rk O) → R) :
    dec1 S (f.hom ∘ c) = orderMap f.hom (dec1 R c) :=
  (orderMap_equivFun f.hom c).symm

/-- The ambient `R ↦ 𝒪 ⊗ R`, as a family of monoids with base-change maps. -/
abbrev TA (R : CommRingCat.{u}) : Type u := R ⊗[ℤ] O

/-- The base-change maps of `R ↦ 𝒪 ⊗ R`. -/
def tφ {R S : CommRingCat.{u}} (f : R ⟶ S) : TA (O := O) R →* TA (O := O) S := (orderMap f.hom).toMonoidHom

theorem tφ_id (R : CommRingCat.{u}) (x : TA (O := O) R) : tφ (𝟙 R) x = x := orderMap_id x

theorem tφ_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : TA (O := O) R) :
    tφ (f ≫ g) x = tφ g (tφ f x) := orderMap_comp f.hom g.hom x

/-- The identity natural element. -/
def idE : ONat (O := O) (Fin (rk O)) := ofCoords id

/-! ### The Clifford monoid `(𝒪 ⊗ R)^mon` -/

theorem mon_zl (R : CommRingCat.{u}) (c : Fin (rk O) → R) :
    (∀ k, (D.monPolys idE k).toFun R c = 0) ↔
      ∃ x : (D.alg R).monSub, co1 R (x : R ⊗[ℤ] O) = c :=
  simple_zl (TA (O := O)) (fun R => (D.alg R).monSub) (D.monPolys idE) co1 dec1 co1_dec1
    (fun R c => D.monPolys_iff R idE c) dec1_co1 R c

/-- The monoid functor `R ↦ (𝒪 ⊗ R)^mon` (`defn:CliffordGroup`, read for `𝒪 ⊗ R`). -/
def monFunctor : CommRingCat.{u} ⥤ MonCat.{u} :=
  repFunctor (TA (O := O)) tφ tφ_id tφ_comp (fun R => (D.alg R).monSub) (D.monPolys idE)
    (fun R x => co1 R (x : R ⊗[ℤ] O)) dec1 (fun R x => dec1_co1 R (x : R ⊗[ℤ] O)) dec1_nat D.mon_zl

/-- `R ↦ (𝒪 ⊗ R)^mon` is represented by `ℤ[x_i]/(monPolys)`. -/
def monIso : coyoneda.obj (op (coordRing (D.monPolys idE))) ≅ D.monFunctor ⋙ forget MonCat :=
  repIso _ _ _ _ _ _ _ _ _ _ _

/-! ### The Clifford units `(𝒪 ⊗ R)^×` -/

/-- `x_0`, the first block of coordinates. -/
def x0E : ONat (O := O) (Fin 2 × Fin (rk O)) := ofCoords fun j => (0, j)

/-- The equations of `(𝒪 ⊗ R)^×`: `x y = 1`, `y x = 1` and `x ∈ (𝒪 ⊗ R)^mon`. -/
def unitPolys := Sum.elim (unitsPolys.{u} O) (D.monPolys x0E)

/-- Coordinates of a Clifford unit: those of `x` and of `x^{-1}`. -/
def coU (R : CommRingCat.{u}) (x : (D.alg R).unitSub) : Fin 2 × Fin (rk O) → R :=
  fun tj => (B O R).repr (if tj.1 = 0 then (x : R ⊗[ℤ] O) else Ring.inverse (x : R ⊗[ℤ] O)) tj.2

/-- The element with coordinates `c(0, ·)`. -/
def decU (R : CommRingCat.{u}) (c : Fin 2 × Fin (rk O) → R) : R ⊗[ℤ] O := ofC R c 0

theorem ofC_coU (R : CommRingCat.{u}) (x : (D.alg R).unitSub) :
    ofC R (D.coU R x) 0 = x ∧ ofC R (D.coU R x) 1 = Ring.inverse (x : R ⊗[ℤ] O) :=
  ⟨(B O R).ext_elem fun j => by simp [repr_ofC, coU],
    (B O R).ext_elem fun j => by simp [repr_ofC, coU]⟩

theorem units_zl (R : CommRingCat.{u}) (c : Fin 2 × Fin (rk O) → R) :
    (∀ k, (D.unitPolys k).toFun R c = 0) ↔ ∃ x, D.coU R x = c := by
  rw [unitPolys, forall_elim, monPolys_iff, unitsPolys, forall_elim, mulPoly_zero_iff,
    mulPoly_zero_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hm⟩
    have hu : IsUnit (ofC R c 0) := ⟨⟨_, _, h1, h2⟩, rfl⟩
    refine ⟨⟨ofC R c 0, hm, hu⟩, ?_⟩
    have hinv : Ring.inverse (ofC R c 0) = ofC R c 1 := by
      calc Ring.inverse (ofC R c 0) = Ring.inverse (ofC R c 0) * (ofC R c 0 * ofC R c 1) := by
            rw [h1, mul_one]
        _ = ofC R c 1 := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    funext ⟨t, j⟩
    fin_cases t
    · simp [coU, repr_ofC]
    · simp [coU, hinv, repr_ofC]
  · rintro ⟨x, rfl⟩
    obtain ⟨h0, h1⟩ := D.ofC_coU R x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h0, h1]; exact Ring.mul_inverse_cancel _ x.2.2
    · rw [h0, h1]; exact Ring.inverse_mul_cancel _ x.2.2
    · change ofC R (D.coU R x) 0 ∈ _
      rw [h0]; exact x.2.1

theorem decU_coU (R : CommRingCat.{u}) (x : (D.alg R).unitSub) : decU R (D.coU R x) = x :=
  (D.ofC_coU R x).1

theorem decU_nat {R S : CommRingCat.{u}} (f : R ⟶ S) (c : Fin 2 × Fin (rk O) → R) :
    decU S (f.hom ∘ c) = orderMap f.hom (decU R c) :=
  (orderMap_equivFun f.hom _).symm

/-- The group functor `R ↦ (𝒪 ⊗ R)^×` of Clifford units (`defn:CliffordGroup`). -/
def unitFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  repGrpFunctor (TA (O := O)) tφ tφ_id tφ_comp (fun R => (D.alg R).unitSub) D.unitPolys D.coU decU
    D.decU_coU decU_nat D.units_zl (fun _ x => x⁻¹) (fun _ x => inv_mul_cancel x)

/-- `R ↦ (𝒪 ⊗ R)^×` is represented by `ℤ[x_i, y_i]/(unitPolys)`. -/
def unitIso : coyoneda.obj (op (coordRing D.unitPolys)) ≅ D.unitFunctor ⋙ forget GrpCat :=
  repGrpIso _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### `Spin(𝒪 ⊗ R)` -/

theorem spin_zl (R : CommRingCat.{u}) (c : Fin (rk O) → R) :
    (∀ k, (D.spinPolys idE k).toFun R c = 0) ↔
      ∃ x : (D.alg R).spinSub, co1 R (x : R ⊗[ℤ] O) = c :=
  simple_zl (TA (O := O)) (fun R => (D.alg R).spinSub) (D.spinPolys idE) co1 dec1 co1_dec1
    (fun R c => D.spinPolys_iff R idE c) dec1_co1 R c

/-- The group functor `R ↦ Spin(𝒪 ⊗ R)` (`defn:spin`, read for `𝒪 ⊗ R`). -/
def spinFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  repGrpFunctor (TA (O := O)) tφ tφ_id tφ_comp (fun R => (D.alg R).spinSub) (D.spinPolys idE)
    (fun R x => co1 R (x : R ⊗[ℤ] O)) dec1 (fun R x => dec1_co1 R (x : R ⊗[ℤ] O)) dec1_nat D.spin_zl
    (fun _ x => x⁻¹) (fun _ x => inv_mul_cancel x)

/-- `R ↦ Spin(𝒪 ⊗ R)` is represented by `ℤ[x_i]/(spinPolys)`. -/
def spinIso : coyoneda.obj (op (coordRing (D.spinPolys idE))) ≅ D.spinFunctor ⋙ forget GrpCat :=
  repGrpIso _ _ _ _ _ _ _ _ _ _ _ _ _

end OrdData

/-! ### `GL_2(𝒪 ⊗ R)` and `SL_2(𝒪 ⊗ R)` -/

namespace OrdData

variable {O : Type u} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (D : OrdData O)

open ONat

/-- The ambient `R ↦ M_2(𝒪 ⊗ R)`. -/
abbrev MA (R : CommRingCat.{u}) : Type u := Matrix (Fin 2) (Fin 2) (R ⊗[ℤ] O)

/-- Its base-change maps. -/
def mφ {R S : CommRingCat.{u}} (f : R ⟶ S) : MA (O := O) R →* MA (O := O) S :=
  (orderMap f.hom).mapMatrix.toMonoidHom

theorem mφ_id (R : CommRingCat.{u}) (x : MA (O := O) R) : mφ (𝟙 R) x = x := by
  funext i j; exact orderMap_id (x i j)

theorem mφ_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : MA (O := O) R) :
    mφ (f ≫ g) x = mφ g (mφ f x) := by
  funext i j; exact orderMap_comp f.hom g.hom (x i j)

/-- Index type of the coordinates of `GL_2`: the entries, and `Δ^{-1}`. -/
abbrev GI (O : Type u) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] : Type :=
  (Fin 2 × Fin 2 × Fin (rk O)) ⊕ Unit

/-- The entry `g_{ij}` as a natural element. -/
def entG (i j : Fin 2) : ONat (O := O) (GI O) := ofCoords fun k => Sum.inl (i, j, k)

/-- `Δ = a d^* - b c^*`. -/
def pdG : ONat (O := O) (GI O) := entG 0 0 * stE D (entG 1 1) - entG 0 1 * stE D (entG 1 0)

/-- `t ret(Δ) - 1`. -/
def tPoly : NatPoly.{u} (GI O) where
  toFun R _ c := c (Sum.inr ()) * D.retR R ((D.pdG).toFun R c) - 1
  natural R S _ _ f c := by
    rw [map_sub, map_mul, map_one, retR_natural, (D.pdG).natural]; rfl

/-- The equations of `GL_2(𝒪 ⊗ R)` (`def:gl2`). -/
def gl2Polys := Sum.elim (Sum.elim (sclP D D.pdG) fun _ : Unit => D.tPoly)
  (D.corePolys (entG 0 0) (entG 0 1) (entG 1 0) (entG 1 1))

/-- The matrix with entries `c`. -/
def decG (R : CommRingCat.{u}) (c : GI O → R) : MA (O := O) R :=
  Matrix.of fun i j => (entG i j).toFun R c

/-- Coordinates of `g ∈ GL_2`: the entries and `Δ(g)^{-1}`. -/
def coG (R : CommRingCat.{u}) (g : (D.alg R).GL2Sub) : GI O → R :=
  Sum.elim (fun ijk => (B O R).repr ((g : MA (O := O) R) ijk.1 ijk.2.1) ijk.2.2)
    fun _ => (((D.alg R).detUnit g)⁻¹ : Rˣ)

theorem decG_coG (R : CommRingCat.{u}) (g : (D.alg R).GL2Sub) :
    decG R (D.coG R g) = g := by
  funext i j
  change (B O R).equivFun.symm (fun k => (B O R).repr ((g : MA (O := O) R) i j) k) = _
  exact (B O R).ext_elem fun k => repr_equivFun_symm R _ k

theorem decG_nat {R S : CommRingCat.{u}} (f : R ⟶ S) (c : GI O → R) :
    decG S (f.hom ∘ c) = mφ f (decG R c) := by
  funext i j
  exact ((entG i j).natural R S f.hom c).symm

theorem gl2_zl (R : CommRingCat.{u}) (c : GI O → R) :
    (∀ k, (D.gl2Polys k).toFun R c = 0) ↔ ∃ g, D.coG R g = c := by
  rw [gl2Polys, forall_elim, forall_elim, sclP_iff,
    D.corePolys_iff R _ _ _ _ c (decG R c) rfl rfl rfl rfl]
  constructor
  · rintro ⟨⟨hs, ht⟩, hcore⟩
    have hpd := (D.mem_one_iff R _).1 hs
    rw [sub_eq_zero] at hpd
    have ht' : c (Sum.inr ()) * D.retR R ((D.pdG).toFun R c) = 1 := sub_eq_zero.1 (ht ())
    let u : Rˣ := ⟨D.retR R ((D.pdG).toFun R c), c (Sum.inr ()), by rw [mul_comm]; exact ht', ht'⟩
    have hG : decG R c ∈ (D.alg R).GL2 := ⟨⟨u, hpd⟩, hcore⟩
    refine ⟨⟨decG R c, hG⟩, ?_⟩
    funext k
    rcases k with ⟨i, j, k⟩ | ⟨⟩
    · exact repr_equivFun_symm R _ k
    · change (((D.alg R).detUnit ⟨decG R c, hG⟩)⁻¹ : Rˣ).val = c (Sum.inr ())
      rw [(D.alg R).detUnit_eq ⟨decG R c, hG⟩ (u := u) hpd]
      rfl
  · rintro ⟨g, rfl⟩
    have hdec := D.decG_coG R g
    have hpd : (D.pdG).toFun R (D.coG R g) = (D.alg R).pd (g : MA (O := O) R) := by
      rw [← hdec]; rfl
    obtain ⟨u, hu⟩ := g.2.1
    have hdu := (D.alg R).detUnit_eq g hu
    refine ⟨⟨?_, fun _ => ?_⟩, ?_⟩
    · rw [hpd, hu]; exact Submodule.mem_one.2 ⟨_, rfl⟩
    · change (((D.alg R).detUnit g)⁻¹ : Rˣ).val * D.retR R ((D.pdG).toFun R (D.coG R g)) - 1 = 0
      rw [hpd, hu, retR_alg, hdu, Units.inv_mul, sub_self]
    · rw [hdec]; exact g.2.2

/-- The group functor `R ↦ GL_2(𝒪 ⊗ R)` (`def:gl2` for `C = 𝒪 ⊗ R`, `lem:gl-is-group`). -/
def gl2Functor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  repGrpFunctor (MA (O := O)) mφ mφ_id mφ_comp (fun R => (D.alg R).GL2Sub) D.gl2Polys D.coG
    decG D.decG_coG decG_nat D.gl2_zl (fun _ x => x⁻¹) (fun _ x => inv_mul_cancel x)

/-- `R ↦ GL_2(𝒪 ⊗ R)` is represented by `ℤ[g_{ijk}, t]/(gl2Polys)`. -/
def gl2Iso : coyoneda.obj (op (coordRing D.gl2Polys)) ≅ D.gl2Functor ⋙ forget GrpCat :=
  repGrpIso _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Index type of the coordinates of `SL_2`: the entries. -/
abbrev SI (O : Type u) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] : Type :=
  Fin 2 × Fin 2 × Fin (rk O)

/-- The entry `g_{ij}`. -/
def entS (i j : Fin 2) : ONat (O := O) (SI O) := ofCoords fun k => (i, j, k)

/-- `Δ`. -/
def pdS : ONat (O := O) (SI O) := entS 0 0 * stE D (entS 1 1) - entS 0 1 * stE D (entS 1 0)

/-- The equations of `SL_2(𝒪 ⊗ R)`: `Δ = 1` and items (2)-(6) of `def:gl2`. -/
def sl2Polys := Sum.elim (coordP (D.pdS - 1))
  (D.corePolys (entS 0 0) (entS 0 1) (entS 1 0) (entS 1 1))

/-- The matrix with entries `c`. -/
def decS (R : CommRingCat.{u}) (c : SI O → R) : MA (O := O) R :=
  Matrix.of fun i j => (entS i j).toFun R c

/-- The entries' coordinates. -/
def coS (R : CommRingCat.{u}) (g : MA (O := O) R) : SI O → R :=
  fun ijk => (B O R).repr (g ijk.1 ijk.2.1) ijk.2.2

theorem decS_coS (R : CommRingCat.{u}) (g : MA (O := O) R) : decS R (coS R g) = g := by
  funext i j
  change (B O R).equivFun.symm (fun k => (B O R).repr (g i j) k) = _
  exact (B O R).ext_elem fun k => repr_equivFun_symm R _ k

theorem coS_decS (R : CommRingCat.{u}) (c : SI O → R) : coS R (decS (O := O) R c) = c := by
  funext ⟨i, j, k⟩
  exact repr_equivFun_symm R _ k

theorem decS_nat {R S : CommRingCat.{u}} (f : R ⟶ S) (c : SI O → R) :
    decS S (f.hom ∘ c) = mφ f (decS R c) := by
  funext i j
  exact ((entS i j).natural R S f.hom c).symm

theorem sl2_iff (R : CommRingCat.{u}) (c : SI O → R) :
    (∀ k, (D.sl2Polys k).toFun R c = 0) ↔ decS R c ∈ (D.alg R).SL2Sub := by
  rw [sl2Polys, forall_elim, coordP_iff, D.corePolys_iff R _ _ _ _ c (decS R c) rfl rfl rfl rfl,
    sub_toFun, sub_eq_zero]
  constructor
  · rintro ⟨h1, hcore⟩
    exact ⟨⟨⟨1, by rw [Units.val_one, map_one]; exact h1⟩, hcore⟩, h1⟩
  · rintro ⟨⟨-, hcore⟩, h1⟩
    exact ⟨h1, hcore⟩

theorem sl2_zl (R : CommRingCat.{u}) (c : SI O → R) :
    (∀ k, (D.sl2Polys k).toFun R c = 0) ↔
      ∃ g : (D.alg R).SL2Sub, coS R (g : MA (O := O) R) = c :=
  simple_zl (MA (O := O)) (fun R => (D.alg R).SL2Sub) D.sl2Polys coS decS coS_decS
    D.sl2_iff decS_coS R c

/-- The group functor `R ↦ SL_2(𝒪 ⊗ R)` (`def:gl2` for `C = 𝒪 ⊗ R`, `lem:gl-is-group`). -/
def sl2Functor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  repGrpFunctor (MA (O := O)) mφ mφ_id mφ_comp (fun R => (D.alg R).SL2Sub) D.sl2Polys
    (fun R g => coS R (g : MA (O := O) R)) decS (fun R g => decS_coS R (g : MA (O := O) R))
    decS_nat D.sl2_zl (fun _ x => x⁻¹) (fun _ x => inv_mul_cancel x)

/-- `R ↦ SL_2(𝒪 ⊗ R)` is represented by `ℤ[g_{ijk}]/(sl2Polys)`. -/
def sl2Iso : coyoneda.obj (op (coordRing D.sl2Polys)) ≅ D.sl2Functor ⋙ forget GrpCat :=
  repGrpIso _ _ _ _ _ _ _ _ _ _ _ _ _

end OrdData

/-! ## Part F. Clifford-stable orders `𝒪 ⊂ Clf(q_ℚ)` -/

section Clifford

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj CliffordAlgebra

variable {W : Type u} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

/-- The restriction to `𝒪` of a `ℚ`-linear map preserving `𝒪`, as a `ℤ`-linear map. -/
def restrO (O : Subring (Clf q)) (f : Clf q →ₗ[ℚ] Clf q) (hf : ∀ x ∈ O, f x ∈ O) :
    O →ₗ[ℤ] O where
  toFun x := ⟨f (x : Clf q), hf _ x.2⟩
  map_add' x y := Subtype.ext (map_add f (x : Clf q) y)
  map_smul' m x := Subtype.ext (by
    change f (m • (x : Clf q)) = m • f (x : Clf q)
    exact map_zsmul f m (x : Clf q))

/-- `𝒪 ∩ U` for a `ℚ`-subspace `U ⊆ Clf(q_ℚ)`. -/
def interO (O : Subring (Clf q)) (U : Submodule ℚ (Clf q)) : Submodule ℤ O where
  carrier := {x | (x : Clf q) ∈ U}
  add_mem' hx hy := U.add_mem hx hy
  zero_mem' := U.zero_mem
  smul_mem' m x hx := by
    change m • (x : Clf q) ∈ U
    exact U.smul_of_tower_mem m hx

theorem torsionFree_quot {O : Type u} [Ring O] (P : Submodule ℤ O)
    (hP : ∀ (n : ℤ) (x : O), n ≠ 0 → n • x ∈ P → x ∈ P) : Module.IsTorsionFree ℤ (O ⧸ P) :=
  Module.IsTorsionFree.of_smul_eq_zero fun n y h => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ((Submodule.Quotient.mk_eq_zero P).2 (hP n x hn h))

theorem interO_saturated (O : Subring (Clf q)) (U : Submodule ℚ (Clf q)) (n : ℤ) (x : O)
    (hn : n ≠ 0) (h : n • x ∈ interO O U) : x ∈ interO O U := by
  change n • (x : Clf q) ∈ U at h
  change (x : Clf q) ∈ U
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  have := U.smul_mem ((n : ℚ)⁻¹) h
  rwa [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), one_smul] at this

/-- `ℤ·1` is saturated in an order: an element `x ∈ 𝒪` with `n x ∈ ℤ·1` is in `ℤ·1`, because
`x = r·1` with `r ∈ ℚ` integral over `ℤ`. -/
theorem span_one_saturated (O : Subring (Clf q)) [Module.Finite ℤ O] (n : ℤ) (x : O)
    (hn : n ≠ 0) (h : n • x ∈ Submodule.span ℤ {(1 : O)}) : x ∈ Submodule.span ℤ {(1 : O)} := by
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 h
  have hx : (x : Clf q) = algebraMap ℚ (Clf q) ((m : ℚ) / n) := by
    have h' := congrArg (fun y : O => (y : Clf q)) hm
    change m • (1 : Clf q) = n • (x : Clf q) at h'
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h'
    have := congrArg (fun y => ((n : ℚ)⁻¹) • y) h'
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn
    simp only [smul_smul, inv_mul_cancel₀ hn', one_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one, div_eq_inv_mul]
  have hint : IsIntegral ℤ (x : Clf q) :=
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).map (Subring.subtype O).toIntAlgHom
  let f : ℚ →ₐ[ℤ] Clf q := (Algebra.ofId ℚ (Clf q)).restrictScalars ℤ
  have hf : Function.Injective f := (algebraMap ℚ (Clf q)).injective
  rw [hx] at hint
  have hr : IsIntegral ℤ ((m : ℚ) / n) := (isIntegral_algHom_iff f hf).1 hint
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
  refine Submodule.mem_span_singleton.2 ⟨k, Subtype.ext ?_⟩
  change k • (1 : Clf q) = _
  rw [hx, ← hk]
  simp

/-- A retraction `ret : 𝒪 → ℤ` of `ℤ → 𝒪`: `ℤ·1` is a direct summand of `𝒪`. -/
theorem exists_ret (O : Subring (Clf q)) [Module.Finite ℤ O] :
    ∃ ret : O →ₗ[ℤ] ℤ, ret 1 = 1 := by
  set P := Submodule.span ℤ {(1 : O)}
  have : Module.IsTorsionFree ℤ (O ⧸ P) := torsionFree_quot P (span_one_saturated O)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  let p : O →ₗ[ℤ] O := LinearMap.id - s ∘ₗ P.mkQ
  have hp : ∀ x, p x ∈ P := fun x => by
    rw [← Submodule.ker_mkQ P, LinearMap.mem_ker]
    have := congrArg (fun g : (O ⧸ P) →ₗ[ℤ] O ⧸ P => g (P.mkQ x)) hs
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at this
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      Submodule.mkQ_apply, this, sub_self]
  have h1 : (1 : O) ≠ 0 := one_ne_zero
  have : Module.IsTorsionFree ℤ (Clf q) := isTorsionFree_clf
  have : Module.IsTorsionFree ℤ O :=
    Function.Injective.moduleIsTorsionFree (Subtype.val : O → Clf q) Subtype.val_injective
      fun _ _ => rfl
  refine ⟨(LinearEquiv.toSpanNonzeroSingleton ℤ O 1 h1).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict P p hp, ?_⟩
  have hp1 : p 1 = 1 := by
    have : P.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero P).2 (Submodule.mem_span_singleton_self 1)
    simp [p, this]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
    LinearEquiv.toSpanNonzeroSingleton_one]
  exact Subtype.ext hp1

theorem transpose_mem {O : Subring (Clf q)} (hO : IsCliffordStable q O) {x : Clf q}
    (hx : x ∈ O) : transpose q x ∈ O := by
  have : transpose q x ∈ transpose q '' (O : Set (Clf q)) := ⟨x, hx, rfl⟩
  rwa [hO.1] at this

theorem bar_mem {O : Subring (Clf q)} (hO : IsCliffordStable q O) {x : Clf q}
    (hx : x ∈ O) : bar q x ∈ O := by
  have : bar q x ∈ bar q '' (O : Set (Clf q)) := ⟨x, hx, rfl⟩
  rwa [hO.2] at this

/-- The data of `OrdData` for a Clifford-stable order `𝒪 ⊂ Clf(q_ℚ)`: `x^*`, `x̄`,
`𝒪 ∩ Vec(q_ℚ)`, `𝒪 ∩ W_ℚ` (`W = ι(W)`, `ImVec`), `𝒪 ∩ Clf(q_ℚ)_+`, and a retraction to `ℤ`. -/
def cliffOrdData (O : Subring (Clf q)) (hO : IsCliffordStableOrder q O) : OrdData O :=
  haveI := (IsOrder.finite_free hO.1).1
  { st := restrO O (transpose q) fun x hx => transpose_mem hO.2 hx
    br := restrO O (bar q) fun x hx => bar_mem hO.2 hx
    st_mul := fun x y => Subtype.ext (transpose_mul q x y)
    br_mul := fun x y => Subtype.ext (bar_mul q x y)
    st_st := fun x => Subtype.ext (reverse_reverse (x : Clf q))
    br_br := fun x => Subtype.ext (bar_bar q x)
    st_one := Subtype.ext reverse.map_one
    br_one := Subtype.ext (bar_one q)
    vec := interO O (Vec q)
    wv := interO O (ImVec q)
    ev := interO O (evenOdd (-q) 0)
    ret := (exists_ret O).choose
    ret_one := (exists_ret O).choose_spec
    one_ev := show (1 : Clf q) ∈ evenOdd (-q) 0 from SetLike.one_mem_graded _
    ev_mul := fun x hx y hy => by
      change (x : Clf q) * y ∈ evenOdd (-q) 0
      have := SetLike.mul_mem_graded (A := evenOdd (-q)) (i := 0) (j := 0) hx hy
      simpa using this
    st_ev := fun x hx => (reverse_mem_evenOdd_iff (-q)).2 hx
    brst_ev := fun x hx => Subtype.ext (by
      change bar q (reverse (x : Clf q)) = x
      rw [bar_apply, reverse_reverse, involute_eq_of_mem_even hx])
    free_vec := by
      have := torsionFree_quot _ (interO_saturated O (Vec q)); infer_instance
    free_wv := by
      have := torsionFree_quot _ (interO_saturated O (ImVec q)); infer_instance
    free_ev := by
      have := torsionFree_quot _ (interO_saturated O (evenOdd (-q) 0)); infer_instance }

end Clifford

/-! ## Part G. The theorem -/

section Main

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj AlgebraicGeometry

variable {W : Type u} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

/-- The statement of the orders clause of `thm:group-schemes` for `D = cliffOrdData 𝒪`: each of
`R ↦ (𝒪⊗R)^mon` (a monoid functor), `(𝒪⊗R)^×`, `GL_2(𝒪⊗R)`, `SL_2(𝒪⊗R)`, `Spin(𝒪⊗R)`
(group functors) is represented by a commutative ring `A`, and `Spec A` is a monoid scheme,
resp. a group scheme (a monoid / group object in the category of schemes). -/
def OrderGroupSchemesClaim (O : Subring (Clf q)) (hO : IsCliffordStableOrder q O)
    [i₁ : Module.Free ℤ O] [i₂ : Module.Finite ℤ O] : Prop :=
  let D := cliffOrdData O hO
  (∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ D.monFunctor ⋙ forget MonCat) ∧
      Nonempty (MonObj (Spec A))) ∧
  (∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ D.unitFunctor ⋙ forget GrpCat) ∧
      Nonempty (GrpObj (Spec A))) ∧
  (∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ D.gl2Functor ⋙ forget GrpCat) ∧
      Nonempty (GrpObj (Spec A))) ∧
  (∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ D.sl2Functor ⋙ forget GrpCat) ∧
      Nonempty (GrpObj (Spec A))) ∧
  (∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ D.spinFunctor ⋙ forget GrpCat) ∧
      Nonempty (GrpObj (Spec A)))

/-- **`thm:group-schemes`, orders clause** (auto tex, theorem at line 3562, functors defined at
lines 3549-3554): for a Clifford-stable order `𝒪 ⊂ Clf(q_ℚ)` (`def:clifford-stable`,
`IsCliffordStableOrder`), the functors `R ↦ (𝒪⊗R)^mon`, `(𝒪⊗R)^×`, `GL_2(𝒪⊗R)`,
`SL_2(𝒪⊗R)` and `Spin(𝒪⊗R)` are, respectively, a monoid scheme and affine group schemes over
`ℤ`. (`R ↦ 𝒪⊗R` itself is `thm_group_schemes_order` in `GroupSchemes.lean`.)

Readings (as fixed by the tex at line 3554 for `GL_2`, `SL_2`, and extended in the same way to
the other functors): `C = 𝒪 ⊗_ℤ R` with `x^*`, `x̄` extended `R`-linearly; "`∈ R`" is
"`∈ ℤ·1 ⊗ R`"; `Vec(C)` is `(𝒪 ∩ Vec(q_ℚ)) ⊗ R`; and, for `Spin`, `W` is `(𝒪 ∩ W_ℚ) ⊗ R` and
`C_+` is `(𝒪 ∩ Clf(q_ℚ)_+) ⊗ R`, where `P ⊗ R` means the image of `P ⊗ R → 𝒪 ⊗ R`. The
Clifford units are the units of `C` lying in `C^mon` (`defn:CliffordGroup`: `S^× = U(S) ∩ Clf^×`).

Divergences: none in the hypotheses. The instance arguments `Module.Free ℤ 𝒪`,
`Module.Finite ℤ 𝒪` always hold for an order (`IsOrder.finite_free`; see
`thm_group_schemes_order_clause`). Monoid / group schemes are stated as in `GroupSchemes.lean`:
representability of the functor on commutative rings, and the induced monoid / group object
structure on `Spec A` in the category of schemes. -/
theorem thm_group_schemes_order_clause_of_free (O : Subring (Clf q))
    (hO : IsCliffordStableOrder q O) [Module.Free ℤ O] [Module.Finite ℤ O] :
    OrderGroupSchemesClaim O hO := by
  set D := cliffOrdData O hO
  exact ⟨⟨_, ⟨D.monIso⟩, ⟨specMonObj _ _ D.monIso⟩⟩,
    ⟨_, ⟨D.unitIso⟩, ⟨specGrpObj _ _ D.unitIso⟩⟩,
    ⟨_, ⟨D.gl2Iso⟩, ⟨specGrpObj _ _ D.gl2Iso⟩⟩,
    ⟨_, ⟨D.sl2Iso⟩, ⟨specGrpObj _ _ D.sl2Iso⟩⟩,
    ⟨_, ⟨D.spinIso⟩, ⟨specGrpObj _ _ D.spinIso⟩⟩⟩

/-- **`thm:group-schemes`, orders clause**, without instance arguments: an order is a free
`ℤ`-module of finite rank, and then `thm_group_schemes_order_clause_of_free` applies. -/
theorem thm_group_schemes_order_clause (O : Subring (Clf q)) (hO : IsCliffordStableOrder q O) :
    ∃ (h₁ : Module.Free ℤ O) (h₂ : Module.Finite ℤ O),
      OrderGroupSchemesClaim (i₁ := h₁) (i₂ := h₂) O hO := by
  obtain ⟨h₂, h₁⟩ := IsOrder.finite_free hO.1
  exact ⟨h₁, h₂, thm_group_schemes_order_clause_of_free O hO⟩

end Main

end CliffAuto.Representability.OrderGroupSchemes
