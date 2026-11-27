import CliffAuto.CasesLarge.C1111
import CliffAuto.CasesO5.NotInvariant

/-!
# Sorry-free replacements for statements of `CasesLarge/C1111.lean`

NIGHT-QUEUE item 6. `CasesLarge/C1111.lean` states five claims with `sorry`. This file proves,
exactly as stated there (same declarations `CliffCases.C1111.O50`, `O5b`, `Λ₀`,
`IsVecPreservingAut`, model notion `CliffCases.IsMaximalOrder`):

* `vec_O5b'` = `CliffCases.C1111.vec_O5b` (C1111.lean L196): `Vec(𝒪_{5,!}) = ℤ⁵`
  (auto tex `sec:1-1-1-1`, L7393–7394, "the code associated to the remaining maximal order is
  trivial");
* `maximal'` = `CliffCases.C1111.maximal` (C1111.lean L202): `𝒪_{5,0}` and `𝒪_{5,!}` are
  maximal orders (auto tex L7384–7394);
* `no_vec_aut'`: the fourth conjunct of `CliffCases.C1111.rem_not_invariant` (C1111.lean
  L255; auto tex `rem:not-invariant`, L7428–7433): no Clifford-vector-preserving automorphism
  maps `𝒪_{5,0}` onto `𝒪_{5,!}`.

The remaining conjunct of `rem_not_invariant` (`|𝒪_{5,0}^×| ≠ |𝒪_{5,!}^×|` as `ncard`) and
`units_card` (`1152`, `1920`) are not proved here (no enumeration of these unit groups exists
in the workspace); see the NIGHT-QUEUE item 6 report.

## Proof

`CliffAuto/CasesO5/NotInvariant.lean` copies the lattices `O50B`, `O5bB` of `C1111.lean`
verbatim, so `C1111.O50 = NotInvariant.O50` and `C1111.O5b = NotInvariant.O5b` hold by `rfl`.
Then `maximal'` is `NotInvariant.maximal_O50`, `maximal_O5b`; `vec_O5b'` is
`NotInvariant.vec_int_O5b` (integral functionals) with `Λ₀ ≤ 𝒪_{5,!}`; `no_vec_aut'` builds
a `ℚ`-algebra automorphism from `f` and applies `NotInvariant.no_vec_aut`.

`C1111.lean` contains `sorry`; it is imported only for the statements' declarations, and
`#print axioms` shows that no `sorryAx` is used.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-12, working for Taylor Dupuy. The proofs are AI-generated and
checked by the Lean kernel; no human has reviewed this file.
-/

namespace CliffAuto.CasesLarge.C1111Fixed

open CliffCases Matrix


theorem O50_eq : CliffCases.C1111.O50 = CliffAuto.CasesO5.NotInvariant.O50 := rfl
theorem O5b_eq : CliffCases.C1111.O5b = CliffAuto.CasesO5.NotInvariant.O5b := rfl
theorem Λ₀_eq : CliffCases.C1111.Λ₀ = CliffAuto.CasesO5.NotInvariant.Λ₀ := rfl

/-- **`C1111.maximal`** (C1111.lean L202): `𝒪_{5,0}` and `𝒪_{5,!}` are maximal orders. -/
theorem maximal' :
    IsMaximalOrder CliffCases.C1111.O50 ∧ IsMaximalOrder CliffCases.C1111.O5b := by
  rw [O50_eq, O5b_eq]
  exact ⟨CliffAuto.CasesO5.NotInvariant.maximal_O50, CliffAuto.CasesO5.NotInvariant.maximal_O5b⟩

theorem vec_index (i : Fin (2 ^ 4)) :
    (∃ k : Fin 5, CliffAuto.CasesO5.NotInvariant.vi k = i) ∨ 1 < grade 4 i.val := by
  revert i; decide

/-- **`C1111.vec_O5b`** (C1111.lean L196): `Vec(𝒪_{5,!}) = ℤ⁵`. -/
theorem vec_O5b' (x : CliffCases.C1111.A) (hx : Cl.IsVec x) :
    x ∈ CliffCases.C1111.O5b ↔ x ∈ CliffCases.C1111.Λ₀ := by
  rw [O5b_eq, Λ₀_eq]
  constructor
  · intro h
    rw [CliffAuto.CasesO5.NotInvariant.Λ₀, mem_lat_iff 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)]
    intro i
    rw [vecMul_one]
    rcases vec_index i with ⟨k, rfl⟩ | hg
    · obtain ⟨z, hz⟩ := CliffAuto.CasesO5.NotInvariant.vec_int_O5b x h hx k
      change (x (CliffAuto.CasesO5.NotInvariant.vi k)).den = 1
      rw [hz]; simp
    · change (x i).den = 1
      rw [hx i hg]; rfl
  · intro h
    exact CliffAuto.CasesO5.NotInvariant.Λ₀_le.2 h

/-- **Fourth conjunct of `C1111.rem_not_invariant`** (C1111.lean L255): no `ℚ`-algebra
automorphism of the Clifford algebra preserving the Clifford vectors maps `𝒪_{5,0}` onto
`𝒪_{5,!}`. -/
theorem no_vec_aut' :
    ¬ ∃ f : CliffCases.C1111.A → CliffCases.C1111.A, CliffCases.C1111.IsVecPreservingAut f ∧
      f '' (CliffCases.C1111.O50 : Set CliffCases.C1111.A) = CliffCases.C1111.O5b := by
  rintro ⟨f, ⟨hbij, hadd, hsmul, hmul, hone, hV⟩, himg⟩
  apply CliffAuto.CasesO5.NotInvariant.no_vec_aut
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  let F : CliffAuto.CasesO5.NotInvariant.A →ₐ[ℚ] CliffAuto.CasesO5.NotInvariant.A :=
    { toFun := f
      map_one' := hone
      map_mul' := hmul
      map_zero' := h0
      map_add' := hadd
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (hsmul r 1).trans (by rw [hone]) }
  refine ⟨AlgEquiv.ofBijective F hbij, fun x => hV x, fun x => ?_⟩
  change x ∈ CliffAuto.CasesO5.NotInvariant.O50 ↔ f x ∈ CliffAuto.CasesO5.NotInvariant.O5b
  rw [← O50_eq, ← O5b_eq]
  constructor
  · intro hx
    have : f x ∈ f '' (CliffCases.C1111.O50 : Set CliffCases.C1111.A) := ⟨x, hx, rfl⟩
    rw [himg] at this
    exact this
  · intro hx
    have : f x ∈ f '' (CliffCases.C1111.O50 : Set CliffCases.C1111.A) := by
      rw [himg]; exact hx
    obtain ⟨y, hy, hyx⟩ := this
    rw [← hbij.1 hyx]
    exact hy

end CliffAuto.CasesLarge.C1111Fixed

