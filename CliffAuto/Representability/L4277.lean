import CliffAuto.Cusps.CuspClasses
import CliffAuto.Clifford.GL2Short
import CliffAuto.Clifford.BigForm
import CliffAuto.Orders.CoveringRadius

/-!
# The unlabelled lemma at L4277: `Cusps(G) ≅ Cusps(B)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
lemma at L4277-4279 (inventory ID `L4277-lemma`), with its proof (L4280-4291) and the
definitions it uses: `B = Clf(q)_ℚ` for a positive definite `q` (L4199, `def:satake` L4219-4221),
`Cusps(B) := Vec(B) ∪ {∞}` (L4243), `G(ℚ) = SL_2(B)` (L4258), `P(R)` (L4262-4264) and
`Cusps(G) := G(ℚ)/P(ℚ)` (L4274).

Main declaration: `L4277_lemma`. Supporting declarations: the group `SL2B q = SL_2(B)`
(`def:gl2`, `glgSL2Subgroup`), the subgroup `PQ q = P(ℚ)` (as printed), the Möbius action
`cuspAction` of `SL_2(B)` on `Cusps(B)` (`moeb`, `CliffAuto.Cusps`), `PQ_iff_fix_infty`
(the stabilizer of `∞` is `P(ℚ)`) and `moeb_At_one` (the matrix `(v, v-1; 1, 1)` takes `∞`
to `v`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of the statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace CliffAuto.Representability.L4277

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable (q : QuadraticForm ℚ W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-! ### Consequences of positive definiteness -/

section Positive

variable {q}

theorem finite_clf : Module.Finite ℚ (Clf q) := glg_cliffordAlgebra_finite (Qm := -q)

/-- A positive definite rational form is strongly anisotropic for the `γ_∅`-coordinate `ρ` of an
orthogonal basis with positive values (`prop:big-form-02`(2)). -/
theorem exists_rho (hpos : ∀ w, w ≠ 0 → 0 < q w) :
    ∃ ρ : Clf q →ₗ[ℚ] ℚ, ρ 1 = 1 ∧ CliffAuto.Orders.IsStronglyAnisotropic q ρ := by
  obtain ⟨b, hb, hbpos⟩ := CliffAuto.Orders.CoveringRadius.exists_pos_orthoBasis hpos
  refine ⟨rho q b, ?_, BigForm.item2 hb hbpos⟩
  simpa using rho_algebraMap (q := q) (b := b) 1

theorem nontrivial_clf (hpos : ∀ w, w ≠ 0 → 0 < q w) : Nontrivial (Clf q) := by
  obtain ⟨ρ, hρ, -⟩ := exists_rho hpos
  exact ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩

/-- Nonzero elements of the Clifford monoid are invertible. -/
theorem hU (hpos : ∀ w, w ≠ 0 → 0 < q w) :
    ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x := by
  have := finite_clf (q := q)
  obtain ⟨ρ, hρ, hq⟩ := exists_rho hpos
  exact fun x hx hx0 => isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0

end Positive

/-! ### `SL_2(B)` and the matrices of its elements -/

/-- `G(ℚ) = SL_2(B)` (`def:gl2`, a group by `lem:gl-is-group`), for `B = Clf(q)_ℚ`. -/
abbrev SL2B : Type _ := ↥(glgSL2Subgroup q)

variable {q}

/-- The matrix of `g ∈ SL_2(B)`. -/
def mat (g : SL2B q) : M₂ := ((g : glgGL2Submonoid q) : M₂)

theorem mat_mul (g h : SL2B q) : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat (1 : SL2B q) = 1 := rfl

theorem mat_mem (g : SL2B q) : mat g ∈ glgSL2 q :=
  (glgSL2Subgroup_mem_iff (g : glgGL2Submonoid q)).1 g.2

/-- Elements of `SL_2(B)` satisfy the short description `eqn:simple-defn` (`thm:gl2-short`). -/
theorem inSL2 (hpos : ∀ w, w ≠ 0 → 0 < q w) (g : SL2B q) : InSL2 q ⊤ (mat g) := by
  obtain ⟨ρ, hρ, hq⟩ := exists_rho hpos
  obtain ⟨hG, hΔ⟩ := mat_mem g
  obtain ⟨⟨h00, h01, h10, h11⟩, -, hab, hdc⟩ :=
    gl2s_long_subset q two_ne_zero ρ hρ hq hG
  refine ⟨fun _ _ => Subring.mem_top _, fun i j => ?_, hΔ, hab, hdc⟩
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

/-- A matrix satisfying `eqn:simple-defn` is an element of `SL_2(B)`. -/
def ofInSL2 (hpos : ∀ w, w ≠ 0 → 0 < q w) {A : M₂} (hA : InSL2 q ⊤ A) : SL2B q := by
  refine ⟨⟨A, ?_⟩, ?_⟩
  · obtain ⟨ρ, hρ, hq⟩ := exists_rho hpos
    obtain ⟨-, hm, hΔ, hab, hdc⟩ := hA
    refine gl2s_short_subset q two_ne_zero ρ hρ hq
      ⟨⟨hm 0 0, hm 0 1, hm 1 0, hm 1 1⟩, ⟨1, ?_⟩, hab, hdc⟩
    rw [hΔ, Units.val_one, map_one]
  · rw [glgSL2Subgroup_mem_iff]
    refine ⟨?_, hA.2.2.1⟩
    obtain ⟨ρ, hρ, hq⟩ := exists_rho hpos
    obtain ⟨-, hm, hΔ, hab, hdc⟩ := hA
    refine gl2s_short_subset q two_ne_zero ρ hρ hq
      ⟨⟨hm 0 0, hm 0 1, hm 1 0, hm 1 1⟩, ⟨1, ?_⟩, hab, hdc⟩
    rw [hΔ, Units.val_one, map_one]

theorem mat_ofInSL2 (hpos : ∀ w, w ≠ 0 → 0 < q w) {A : M₂} (hA : InSL2 q ⊤ A) :
    mat (ofInSL2 hpos hA) = A := rfl

/-! ### The Möbius action of `SL_2(B)` on `Cusps(B)` -/

variable (q) in
/-- `Cusps(B) := Vec(B) ∪ {∞}` (L4243); `none` is `∞`. This is `CliffAuto.Cusps.Cusp`. -/
abbrev CuspsB : Type _ := Cusp q

/-- The cusp `∞`. -/
def infty : CuspsB q := ⟨none, trivial⟩

theorem moeb_mul' (hpos : ∀ w, w ≠ 0 → 0 < q w) (g h : SL2B q) (x : Option (Clf q))
    (hx : IsCusp q x) : moeb q (mat (g * h)) x = moeb q (mat g) (moeb q (mat h) x) := by
  have := finite_clf (q := q)
  have := nontrivial_clf hpos
  exact moeb_mul q (hU hpos) (inSL2 hpos g) (inSL2 hpos h) hx

/-- The action "in the usual way" (L4281-4282) of `SL_2(B)` on `Cusps(B)`:
`g x = (ax+b)(cx+d)^{-1}` (`∞` if `cx + d = 0`) and `g ∞ = a c^{-1}` (`∞` if `c = 0`). It is a
group action (`moeb_one`, `moeb_mul`). -/
@[instance_reducible]
def cuspAction (hpos : ∀ w, w ≠ 0 → 0 < q w) : MulAction (SL2B q) (CuspsB q) where
  smul g x := ⟨moeb q (mat g) x.1, by
    have := finite_clf (q := q)
    have := nontrivial_clf hpos
    exact (cocycle_exists q (hU hpos) (inSL2 hpos g) x.1 x.2).1⟩
  one_smul x := Subtype.ext (moeb_one q x.1)
  mul_smul g h x := Subtype.ext (moeb_mul' hpos g h x.1 x.2)

/-! ### The parabolic subgroup `P(ℚ)` -/

theorem mat_inv_mul (g : SL2B q) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

theorem moeb_none_eq_none_iff (A : M₂) : moeb q A none = none ↔ A 1 0 = 0 := by
  simp only [moeb]
  split_ifs with h <;> simp [h]

/-- For `g ∈ SL_2(B)` with `c = 0`, the entry `a^*` is invertible and `d = (a^*)^{-1}`. -/
theorem d_eq_of_c_eq_zero (g : SL2B q) (hc : mat g 1 0 = 0) :
    IsUnit (transpose q (mat g 0 0)) ∧ mat g 1 1 = Ring.inverse (transpose q (mat g 0 0)) := by
  have := finite_clf (q := q)
  have hΔ := (mat_mem g).2
  simp only [pseudodet, hc, map_zero, mul_zero, sub_zero] at hΔ
  -- `a d^* = 1`, hence `d a^* = 1` and `a^* d = 1`
  have h1 : mat g 1 1 * transpose q (mat g 0 0) = 1 := by
    have := congrArg (transpose q) hΔ
    rwa [transpose_mul, transpose_transpose, transpose_one] at this
  have h2 : transpose q (mat g 0 0) * mat g 1 1 = 1 :=
    mul_eq_one_symm_of_finite (R := ℚ) h1
  have hu : IsUnit (transpose q (mat g 0 0)) := ⟨⟨_, _, h2, h1⟩, rfl⟩
  exact ⟨hu, (inverse_eq_of_mul_eq_one q hu h2).symm⟩

variable (q) in
/-- `P(ℚ) = {(a b; 0 (a^*)^{-1}) ∈ G(ℚ)}` (L4262-4264), the stabilizer of `∞`. -/
def PQ (hpos : ∀ w, w ≠ 0 → 0 < q w) : Subgroup (SL2B q) where
  carrier := {g | mat g 1 0 = 0 ∧ mat g 1 1 = Ring.inverse (transpose q (mat g 0 0))}
  one_mem' := by
    refine ⟨rfl, ?_⟩
    change (1 : M₂) 1 1 = Ring.inverse (transpose q ((1 : M₂) 0 0))
    simp
  mul_mem' := by
    intro g h hg hh
    have hc : mat (g * h) 1 0 = 0 := by
      rw [← moeb_none_eq_none_iff, moeb_mul' hpos g h none trivial,
        (moeb_none_eq_none_iff _).2 hh.1, (moeb_none_eq_none_iff _).2 hg.1]
    exact ⟨hc, (d_eq_of_c_eq_zero _ hc).2⟩
  inv_mem' := by
    intro g hg
    have hc : mat g⁻¹ 1 0 = 0 := by
      rw [← moeb_none_eq_none_iff]
      have h := moeb_mul' hpos g⁻¹ g none trivial
      rw [inv_mul_cancel, mat_one, moeb_one, (moeb_none_eq_none_iff _).2 hg.1] at h
      exact h.symm
    exact ⟨hc, (d_eq_of_c_eq_zero _ hc).2⟩

/-- The stabilizer of `∞` is `P(ℚ)` (L4282-4283: "the stabilizer of `∞` is the set of matrices
with `c = 0`, which is `P(ℚ)`"). -/
theorem PQ_iff_fix_infty (hpos : ∀ w, w ≠ 0 → 0 < q w) (g : SL2B q) :
    g ∈ PQ q hpos ↔ moeb q (mat g) none = none := by
  rw [moeb_none_eq_none_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, (d_eq_of_c_eq_zero g h).2⟩⟩

/-- The matrix `(v, v-1; 1, 1) ∈ SL_2(B)` takes `∞` to `v` (L4286-4288). -/
theorem moeb_At_one (v : Clf q) : moeb q (At q v 1) none = some v := by
  simp [moeb, At]

/-- `SL_2(B)` acts transitively on `Cusps(B)`. -/
theorem exists_eq_infty (hpos : ∀ w, w ≠ 0 → 0 < q w) (x : CuspsB q) :
    ∃ g : SL2B q, moeb q (mat g) none = x.1 := by
  have := finite_clf (q := q)
  have := nontrivial_clf hpos
  obtain ⟨x, hx⟩ := x
  cases x with
  | none => exact ⟨1, moeb_one q _⟩
  | some v =>
    exact ⟨ofInSL2 hpos (At_mem q (hU hpos) hx (one_mem_Vec q)), moeb_At_one v⟩

/-! ### The lemma -/

/-- **The unlabelled lemma at L4277** (`cliff-revised-revision-01-auto.tex`, L4277-4279):

"`Cusps(G) ≅ Cusps(B)` as left `SL_2(B)`-sets."

Formalized as: for a finite-dimensional `ℚ`-space `W` with positive definite `q`, `B = Clf(W,q)`
(paper convention: Mathlib's `CliffordAlgebra (-q)`), there is a bijection
`e : SL_2(B)/P(ℚ) ≃ Vec(B) ∪ {∞}` that takes the coset of `1` to `∞` and is equivariant:
`e(g · x) = g e(x)`, where `SL_2(B)` acts on cosets by left multiplication and on `Cusps(B)` by
Möbius transformations (`moeb`; this is the action `cuspAction`).

Conventions and divergences:
* `G(ℚ)` is taken to be `SL_2(B)` (`def:gl2`, `glgSL2Subgroup q`), as asserted at L4258. The
  `ℤ`-group scheme `G = SL_2(\underline{O})` of `thm:group-schemes` (which needs a
  Clifford-stable order `O`) is not used: the lemma only involves `G(ℚ)` and `P(ℚ)`.
* `P(ℚ)` is the printed `{(a b; 0 (a^*)^{-1}) ∈ G(ℚ)}`; `d = (a^*)^{-1}` is read as
  `a^*` invertible with `d = Ring.inverse a^*`, which is automatic when `c = 0`.
* "The usual way" (L4281-4282) is the Möbius action of `def:moebius` on rational points:
  `g x = (ax+b)(cx+d)^{-1}`, `= ∞` when `cx + d = 0`, `g ∞ = a c^{-1}`, `= ∞` when `c = 0`
  (`CliffAuto.Cusps.moeb`). That it is an action of `SL_2(B)` is proved (`cuspAction`).
* "As left `SL_2(B)`-sets" is stated as the equivariance clause; the left action on
  `SL_2(B)/P(ℚ)` is Mathlib's `MulAction` on left cosets.
* The proof is the printed one: orbit-stabilizer, with stabilizer `P(ℚ)` (`PQ_iff_fix_infty`)
  and transitivity through `(v, v-1; 1, 1)` (`moeb_At_one`, `At q v 1`). -/
theorem L4277_lemma (hpos : ∀ w, w ≠ 0 → 0 < q w) :
    ∃ e : SL2B q ⧸ PQ q hpos ≃ CuspsB q,
      e (QuotientGroup.mk 1) = infty ∧
      ∀ (g : SL2B q) (x : SL2B q ⧸ PQ q hpos), (e (g • x)).1 = moeb q (mat g) (e x).1 := by
  -- `g P ↦ g ∞`
  let f : SL2B q ⧸ PQ q hpos → CuspsB q := fun x =>
    Quotient.liftOn' x (fun g => (⟨moeb q (mat g) none, by
        have := finite_clf (q := q)
        have := nontrivial_clf hpos
        exact (cocycle_exists q (hU hpos) (inSL2 hpos g) none trivial).1⟩ : CuspsB q))
      (by
        intro g h hgh
        rw [QuotientGroup.leftRel_apply, PQ_iff_fix_infty] at hgh
        apply Subtype.ext
        change moeb q (mat g) none = moeb q (mat h) none
        have e1 : h = g * (g⁻¹ * h) := by group
        rw [e1, moeb_mul' hpos g (g⁻¹ * h) none trivial]
        change moeb q (mat g) none = moeb q (mat g) (moeb q (mat (g⁻¹ * h)) none)
        rw [hgh])
  have hf : ∀ g : SL2B q, (f (QuotientGroup.mk g)).1 = moeb q (mat g) none := fun _ => rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H g => ?_
    induction y using QuotientGroup.induction_on with | H h => ?_
    rw [QuotientGroup.eq, PQ_iff_fix_infty, moeb_mul' hpos g⁻¹ h none trivial]
    have h2 := congrArg Subtype.val hxy
    rw [hf, hf] at h2
    change moeb q (mat g⁻¹) (moeb q (mat h) none) = none
    rw [← h2, ← moeb_mul' hpos g⁻¹ g none trivial, inv_mul_cancel, mat_one, moeb_one]
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨g, hg⟩ := exists_eq_infty hpos x
    exact ⟨QuotientGroup.mk g, Subtype.ext (by rw [hf, hg])⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, Subtype.ext ?_, ?_⟩
  · change moeb q (mat 1) none = none
    rw [mat_one, moeb_one]
  · intro g x
    induction x using QuotientGroup.induction_on with | H h => ?_
    change (f (g • (QuotientGroup.mk h : SL2B q ⧸ PQ q hpos))).1 = moeb q (mat g) (f _).1
    rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, moeb_mul' hpos g h none trivial]

end CliffAuto.Representability.L4277

