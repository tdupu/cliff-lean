import CliffAuto.Domains.Stabilizer

/-!
# `L4640-corollary`: `PSL_2(O)` is special iff `Γ_∞ ≠ Λ`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
corollary at L4640-4642, following `lem:stabilizer-of-infinity` (L4617-4622, formalized in
`CliffAuto.Domains.Stabilizer`), with the definition of *special* (L4605-4613).

Main declarations: `lamHom` (`Λ = Vec(O) → Γ_∞`, `s ↦ [τ_s]`), `lamHom_injective`
(`Λ` embeds in `Γ_∞`), `L4640_corollary`.

## Conventions

* `Γ_∞`, the stabilizer of `∞` in `Γ = PSL_2(O) = SL_2(O)/{±1}`, is `GammaInf`: the quotient
  of `SL_2(O)_∞` (`stabInf`) by its central subgroup `{±1}` (`pmOne`). Since `±1` fix `∞`, this
  is the stabilizer of `∞` in `PSL_2(O)`.
* `Λ = Vec(O)` sits in `Γ_∞` through `s ↦ [τ_s]` (`lamHom`); "`Γ_∞` is larger than `Λ`" is
  `lamHom.range ≠ ⊤`.
* `Ocal^× ≠ {±1}` is `(cliffordUnits q O : Set (Clf q)ˣ) ≠ {1, -1}`.

## Divergences

The same as `lem_stabilizer_of_infinity`: `Clf q` over a field, nontrivial and
finite-dimensional, in place of `ℂ_n`; `O` any `*`-stable subring in place of a
Clifford-stable order (the subsection uses only `*`-stability, L4600-4603).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]
variable {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)

/-- The subgroup `{±1}` of `SL_2(O)_∞`. -/
def pmOne : Subgroup (stabInf q hO) where
  carrier := {u | ((u : (M₂)ˣ) : M₂) = 1 ∨ ((u : (M₂)ˣ) : M₂) = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;>
      simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, ha, hb] <;> simp
  inv_mem' := by
    rintro a (ha | ha)
    · left
      have : ((a : (M₂)ˣ)) = 1 := Units.ext ha
      simp [this]
    · right
      have h1 : ((a : (M₂)ˣ) : M₂) * (((a : (M₂)ˣ)⁻¹ : (M₂)ˣ) : M₂) = 1 := Units.mul_inv _
      rw [ha] at h1
      change (((a : (M₂)ˣ)⁻¹ : (M₂)ˣ) : M₂) = -1
      have := congrArg Neg.neg h1
      simpa using this

instance pmOne_normal : (pmOne q hO).Normal where
  conj_mem n hn g := by
    change ((g * n * g⁻¹ : stabInf q hO) : (M₂)ˣ).val = 1 ∨
      ((g * n * g⁻¹ : stabInf q hO) : (M₂)ˣ).val = -1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rcases hn with h | h <;> rw [h]
    · left; simp
    · right; simp

/-- `Γ_∞`: the stabilizer of `∞` in `PSL_2(O)`, i.e. `SL_2(O)_∞ / {±1}`. -/
abbrev GammaInf := stabInf q hO ⧸ pmOne q hO

/-- `s ↦ τ_s`, into `SL_2(O)_∞`. -/
def tauStab : Multiplicative (vecO q O) →* stabInf q hO :=
  (tauHom q O).codRestrict (stabInf q hO) (fun s => by
    rw [stabInf_eq_range]
    refine ⟨⟨s, 1⟩, Units.ext ?_⟩
    rw [stabHom_val, tauHom_val]
    simp [sigma_one])

/-- `Λ = Vec(O) → Γ_∞`, `s ↦ [τ_s]`. -/
def lamHom : Multiplicative (vecO q O) →* GammaInf q hO :=
  (QuotientGroup.mk' (pmOne q hO)).comp (tauStab q hO)

theorem tauStab_val (s : Multiplicative (vecO q O)) :
    (((tauStab q hO s : stabInf q hO) : (M₂)ˣ) : M₂) = tau q (s.toAdd : Clf q) := rfl

/-- `Λ` embeds in `Γ_∞` ("`τ_s ≠ ±1` for `s ≠ 0`"). -/
theorem lamHom_injective : Function.Injective (lamHom q hO) := by
  rw [injective_iff_map_eq_one]
  intro s hs
  have hmem : tauStab q hO s ∈ pmOne q hO := (QuotientGroup.eq_one_iff _).1 hs
  have h01 : (s.toAdd : Clf q) = 0 := by
    rcases hmem with h | h <;>
    · have := congrFun (congrFun h 0) 1
      rw [tauStab_val] at this
      simpa [tau] using this
  have : s.toAdd = 0 := Subtype.ext h01
  simpa using congrArg Multiplicative.ofAdd this

theorem neg_one_mem_cliffordUnits : (-1 : (Clf q)ˣ) ∈ cliffordUnits q O :=
  ⟨by simp [neg_mem (one_mem O)], by simp [neg_mem (one_mem O)],
    by simpa using mem_group q (neg_mem_monoid q (one_mem _)) isUnit_one.neg⟩

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem sigma_neg_one : sigma q (-1) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma]

/-- The unlabelled corollary at L4640-4642 of the target.

"The group `Γ = PSL_2(O)` is special if and only if `Γ_∞` is larger than `Λ = Vec(O)`."

Here `Λ` is embedded in `Γ_∞` by `lamHom` (injective by `lamHom_injective`), and "larger" means
the embedding is not onto. Special means `O^× ≠ {±1}` (L4610-4613).

Divergences: those of `lem_stabilizer_of_infinity` (`Clf q` over a field, nontrivial and
finite-dimensional, for `ℂ_n`; `O` any `*`-stable subring). `Γ_∞` is modelled as
`SL_2(O)_∞/{±1}` (`GammaInf`), the stabilizer of `∞` in `PSL_2(O)`. -/
theorem L4640_corollary :
    (cliffordUnits q O : Set (Clf q)ˣ) ≠ {1, -1} ↔ (lamHom q hO).range ≠ ⊤ := by
  rw [not_iff_not]
  constructor
  · intro hU
    rw [eq_top_iff]
    rintro x -
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    have hu : (u : (M₂)ˣ) ∈ (stabHom q hO).range := stabInf_eq_range q hO ▸ u.2
    obtain ⟨y, hy⟩ := hu
    refine ⟨y.left, ?_⟩
    change (QuotientGroup.mk (tauStab q hO y.left) : GammaInf q hO) = QuotientGroup.mk u
    rw [QuotientGroup.eq]
    have ht : (y.right : (Clf q)ˣ) ∈ ({1, -1} : Set (Clf q)ˣ) := hU ▸ y.right.2
    have hu' : ((u : (M₂)ˣ) : M₂) = tau q (y.left.toAdd : Clf q) * sigma q (y.right : (Clf q)ˣ) :=
      by rw [← hy, stabHom_val]
    have hinv : (((tauStab q hO y.left)⁻¹ : stabInf q hO) : (M₂)ˣ).val =
        tau q (-(y.left.toAdd : Clf q)) := rfl
    change (((tauStab q hO y.left)⁻¹ * u : stabInf q hO) : (M₂)ˣ).val = 1 ∨
      (((tauStab q hO y.left)⁻¹ * u : stabInf q hO) : (M₂)ˣ).val = -1
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hinv, hu', ← mul_assoc, tau_mul_tau, neg_add_cancel, tau_zero, one_mul]
    rcases ht with h | h
    · left; rw [h, sigma_one]
    · right; rw [Set.mem_singleton_iff.1 h, sigma_neg_one]
  · intro htop
    apply Set.Subset.antisymm
    · intro t ht
      have hu : sigmaHom q O ⟨t, ht⟩ ∈ stabInf q hO := by
        rw [stabInf_eq_range]
        refine ⟨⟨1, ⟨t, ht⟩⟩, Units.ext ?_⟩
        rw [stabHom_val, sigmaHom_val]
        simp [tau_zero]
      obtain ⟨s, hs⟩ : (QuotientGroup.mk ⟨_, hu⟩ : GammaInf q hO) ∈ (lamHom q hO).range :=
        htop ▸ Subgroup.mem_top _
      change (QuotientGroup.mk (tauStab q hO s) : GammaInf q hO) = QuotientGroup.mk _ at hs
      rw [QuotientGroup.eq] at hs
      have hinv : (((tauStab q hO s)⁻¹ : stabInf q hO) : (M₂)ˣ).val =
          tau q (-(s.toAdd : Clf q)) := rfl
      change (((tauStab q hO s)⁻¹ * ⟨_, hu⟩ : stabInf q hO) : (M₂)ˣ).val = 1 ∨
        (((tauStab q hO s)⁻¹ * ⟨_, hu⟩ : stabInf q hO) : (M₂)ˣ).val = -1 at hs
      simp only [Subgroup.coe_mul, Units.val_mul] at hs
      rw [hinv, sigmaHom_val] at hs
      rcases hs with h | h
      · left
        have := congrFun (congrFun h 0) 0
        simp [tau, sigma] at this
        exact this
      · right
        have := congrFun (congrFun h 0) 0
        simp [tau, sigma] at this
        exact Set.mem_singleton_iff.2 (Units.ext (by simpa using this))
    · rintro t (h | h)
      · rw [h]; exact one_mem _
      · rw [Set.mem_singleton_iff.1 h]; exact neg_one_mem_cliffordUnits q

end CliffAuto.Domains
