import Mathlib

/-!
# Left and right zero-divisors in orders

Manuscript: `cliff-revised.tex`, Section 3, `lem:left-implies-right` (lines 2737–2753).

Convention: `x` is a *left zero-divisor* in `O` if `x * y = 0` for some nonzero `y ∈ O`, and a
*right zero-divisor* if `y * x = 0` for some nonzero `y ∈ O`.

An `R`-order in a finite-dimensional `K`-algebra `A` (`K` the fraction field of `R`) is taken
to be an `R`-subalgebra `O` of `A` that is finitely generated as an `R`-module and spans `A`
over `K` (`IsROrder`). The manuscript does not spell out this definition at line 2737; only
the spanning condition is used in the proof (to clear denominators), and the finite generation
is recorded for fidelity with the usual notion and with line 2290.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-08.
The Lean statement is an AI translation of the manuscript statement; the proof was produced
by the agent and is checked by Lean. No human has reviewed this file yet. Responsibility for
the mathematics remains with the human authors of the manuscript.
-/

namespace CliffAuto.Orders

variable {R K A : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

/-- An `R`-order in the `K`-algebra `A`: an `R`-subalgebra that is a finitely generated
`R`-module and spans `A` over `K`. -/
def IsROrder (K : Type*) [Field K] [Algebra R K] [Algebra K A] (O : Subalgebra R A) : Prop :=
  (Subalgebra.toSubmodule O).FG ∧ Submodule.span K (O : Set A) = ⊤

/-- Clearing denominators: every element of `A` has a nonzero `R`-multiple in `O`. -/
theorem exists_smul_mem_of_span_eq_top {O : Subalgebra R A}
    (h : Submodule.span K (O : Set A) = ⊤) (a : A) : ∃ r : R, r ≠ 0 ∧ r • a ∈ O := by
  let P : Submodule K A :=
    { carrier := {a | ∃ r : R, r ≠ 0 ∧ r • a ∈ O}
      add_mem' := by
        rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
        refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
        rw [smul_add]
        refine O.add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact O.smul_mem ha s
        · rw [mul_smul]; exact O.smul_mem hb r
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro k a ⟨r, hr, ha⟩
        obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) k
        have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
        have hy' : algebraMap R K y ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hy0
        refine ⟨y * r, mul_ne_zero hy0 hr, ?_⟩
        have : (y * r) • ((algebraMap R K x / algebraMap R K y) • a) = x • (r • a) := by
          rw [← algebraMap_smul K (y * r), smul_smul, ← algebraMap_smul K x,
            ← algebraMap_smul K r, smul_smul, map_mul]
          congr 1
          field_simp
        rw [this]
        exact O.smul_mem ha x }
  have hO : (O : Set A) ⊆ P := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  have : (⊤ : Submodule K A) ≤ P := h ▸ Submodule.span_le.2 hO
  exact this trivial

/-- `lem:left-implies-right` (lines 2737–2753): in an `R`-order `O` of a finite-dimensional
`K`-algebra, an element is a left zero-divisor iff it is a right zero-divisor. -/
theorem isLeftZeroDivisor_iff_isRightZeroDivisor [FiniteDimensional K A] {O : Subalgebra R A}
    (hO : IsROrder K O) (x : O) :
    (∃ y : O, y ≠ 0 ∧ x * y = 0) ↔ (∃ y : O, y ≠ 0 ∧ y * x = 0) := by
  -- transport a nonzero annihilator in `A` to one in `O`
  have clear : ∀ w : A, w ≠ 0 → ∃ r : R, r ≠ 0 ∧ r • w ∈ O ∧ r • w ≠ 0 := by
    intro w hw
    obtain ⟨r, hr, hrw⟩ := exists_smul_mem_of_span_eq_top hO.2 w
    refine ⟨r, hr, hrw, ?_⟩
    rw [← algebraMap_smul K r w]
    exact smul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr) hw
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyA : (y : A) ≠ 0 := fun h => hy (Subtype.ext h)
    have hxyA : (x : A) * y = 0 := congrArg Subtype.val hxy
    -- right multiplication by `x` is not injective on `A`
    have : ∃ w : A, w ≠ 0 ∧ w * x = 0 := by
      by_contra hcon
      push_neg at hcon
      have hinj : Function.Injective (LinearMap.mulRight K (x : A)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro w hw
        by_contra hw0
        exact hcon w hw0 hw
      obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
      have hz' : z * x = 1 := hz
      apply hyA
      calc (y : A) = z * x * y := by rw [hz', one_mul]
        _ = 0 := by rw [mul_assoc, hxyA, mul_zero]
    obtain ⟨w, hw, hwx⟩ := this
    obtain ⟨r, -, hrO, hr0⟩ := clear w hw
    refine ⟨⟨r • w, hrO⟩, fun h => hr0 (congrArg Subtype.val h), Subtype.ext ?_⟩
    change (r • w) * (x : A) = 0
    rw [smul_mul_assoc, hwx, smul_zero]
  · rintro ⟨y, hy, hyx⟩
    have hyA : (y : A) ≠ 0 := fun h => hy (Subtype.ext h)
    have hyxA : (y : A) * x = 0 := congrArg Subtype.val hyx
    have : ∃ w : A, w ≠ 0 ∧ (x : A) * w = 0 := by
      by_contra hcon
      push_neg at hcon
      have hinj : Function.Injective (LinearMap.mulLeft K (x : A)) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro w hw
        by_contra hw0
        exact hcon w hw0 hw
      obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
      have hz' : (x : A) * z = 1 := hz
      apply hyA
      calc (y : A) = y * (x * z) := by rw [hz', mul_one]
        _ = 0 := by rw [← mul_assoc, hyxA, zero_mul]
    obtain ⟨w, hw, hxw⟩ := this
    obtain ⟨r, -, hrO, hr0⟩ := clear w hw
    refine ⟨⟨r • w, hrO⟩, fun h => hr0 (congrArg Subtype.val h), Subtype.ext ?_⟩
    change (x : A) * (r • w) = 0
    rw [mul_smul_comm, hxw, smul_zero]

end CliffAuto.Orders
