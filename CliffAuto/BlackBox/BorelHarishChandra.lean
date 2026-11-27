import CliffAuto.Arithmeticity.Arithmeticity
import Mathlib

/-!
# Black box: the Borel–Harish-Chandra theorem (`thm:borel-harish-chandra`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:borel-harish-chandra`, Theorem `thm:borel-harish-chandra`:

  "Let `H` be a semisimple Lie group. If `Γ < H` is an arithmetic group, then `Γ` is a
  lattice."

(a lattice being "a subgroup which is discrete and has finite covolume with respect to the Haar
measure on `H`"). The manuscript proves it by citation only: [Morris 2015, Major Theorem 5.1.11],
see also [Platonov–Rapinchuk 1994, Theorem 4.14] (cf. Theorem 4.13) and [Borel 1969, Corollaire 13.2].

This file does NOT prove the theorem. It states it as a `Prop` (`BorelHarishChandra`), to be
taken as an explicit hypothesis by its consumers and discharged when the theorem is formalized
elsewhere. There is no `axiom` here.

## Main declarations

* `schemeLieSet`: the Lie algebra of `G(ℝ)`, as the set of `X ∈ M_k(ℝ)` with
  `1 + εX ∈ G(ℝ[ε])` (dual numbers).
* `IsSemisimpleScheme`: that set is a Lie subalgebra of `M_k(ℝ)` which is
  semisimple (Mathlib's `LieAlgebra.IsSemisimple`).
* `IsSSArithmetic`: `D:arithmetic` with the semisimplicity of the manuscript's `H` imposed at the
  base clause; `IsSSArithmetic.toIsArithmetic`, `IsSSArithmetic.map_equiv`
  (`rem:arithmetic-iso-invariant`), `soQ_int_ssArithmetic`.
* `BorelHarishChandra : Prop` (the black box).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 68) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript and to the cited source has
NOT been reviewed by a human.
-/

namespace CliffAuto.BlackBox

open CliffAuto.Arithmeticity MeasureTheory DualNumber

/- In this Mathlib `LieRing.ofAssociativeRing` (commutator bracket) is not a global instance. -/
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme k)

/-- The Lie algebra of `G(ℝ)` as a subset of `M_k(ℝ)`: the `X` with `1 + εX ∈ G(ℝ[ε])`,
`ℝ[ε] = ℝ[ε]/(ε²)` the dual numbers. This is the tangent space at `1` of the `ℝ`-group scheme
`G_ℝ`; in characteristic `0` group schemes are smooth (Cartier), so it is the Lie algebra of the
Lie group `G(ℝ)`. -/
def schemeLieSet : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {X | ∃ u ∈ G.pts (DualNumber ℝ),
    ((u : (Matrix (Fin k) (Fin k) (DualNumber ℝ))ˣ) : Matrix (Fin k) (Fin k) (DualNumber ℝ)) =
      1 + X.map (fun x => x • (ε : DualNumber ℝ))}

/-- `G` is semisimple: its Lie algebra `schemeLieSet G` is (the carrier of) a semisimple Lie
subalgebra of `M_k(ℝ)` (commutator bracket `⁅X, Y⁆ = XY - YX`, `LieRing.ofAssociativeRing`). Over `ℝ` this says that the identity component of
the Lie group `G(ℝ)` is semisimple. Closure of `schemeLieSet G` under the bracket is part of the
assertion, not proved here (it holds for every group scheme). -/
def IsSemisimpleScheme : Prop :=
  ∃ L : LieSubalgebra ℝ (Matrix (Fin k) (Fin k) ℝ),
    (L : Set (Matrix (Fin k) (Fin k) ℝ)) = schemeLieSet G ∧ LieAlgebra.IsSemisimple ℝ L

/-- `D:arithmetic` (auto tex, Definition `D:arithmetic`) for semisimple ambient groups: the
least predicate closed under the four clauses of `CliffAuto.Arithmeticity.IsArithmetic`, with
the base clause restricted to closed `ℤ`-subgroup schemes `G ⊂ SL_k` that are semisimple
(`IsSemisimpleScheme`).

Why a separate predicate: `D:arithmetic` starts "Let `H` be a semisimple Lie group", but the
workspace's `IsArithmetic` drops that hypothesis (its divergence (a)), so `IsArithmetic` holds
for, e.g., the diagonal torus `G(ℤ) = {±1} ⊂ G(ℝ) = ℝˣ`, which is not a lattice. Imposing
semisimplicity at the base suffices: the identity component of a semisimple Lie group, and its
quotient by a compact normal subgroup, are again semisimple, so every `H` produced by the clauses
is semisimple, as in the manuscript. -/
inductive IsSSArithmetic : (H : Type) → [Group H] → [TopologicalSpace H] →
    [IsTopologicalGroup H] → Subgroup H → Prop
  | base {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ : Subgroup H)
      {k : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme k)
      (hG : IsSemisimpleScheme G) (e : H ≃ₜ* G.pts ℝ)
      (he : cmap e Γ = G.intPoints) : IsSSArithmetic H Γ
  | comm {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ Γ' : Subgroup H)
      (h' : IsSSArithmetic H Γ') (hc : Γ.Commensurable Γ') : IsSSArithmetic H Γ
  | comp {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] (Γ : Subgroup H)
      (Γ' : Subgroup H') (h' : IsSSArithmetic H' Γ')
      (e : H ≃ₜ* Subgroup.connectedComponentOfOne H')
      (he : cmap e Γ = Γ'.comap (Subgroup.connectedComponentOfOne H').subtype) :
      IsSSArithmetic H Γ
  | quot {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] (Γ : Subgroup H)
      (Γ' : Subgroup H') (h' : IsSSArithmetic H' Γ') (K : Subgroup H') [K.Normal]
      (hK : IsCompact (K : Set H')) (e : H ≃ₜ* H' ⧸ K)
      (he : cmap e Γ = Γ'.map (QuotientGroup.mk' K)) : IsSSArithmetic H Γ

/-- A semisimple arithmetic pair is an arithmetic pair. -/
theorem IsSSArithmetic.toIsArithmetic {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {Γ : Subgroup H} (h : IsSSArithmetic H Γ) : IsArithmetic H Γ := by
  induction h with
  | base Γ G _ e he => exact .base Γ G e he
  | comm Γ Γ' _ hc ih => exact .comm Γ Γ' ih hc
  | comp Γ Γ' _ e he ih => exact .comp Γ Γ' ih e he
  | quot Γ Γ' _ K hK e he ih => exact .quot Γ Γ' ih K hK e he

/-- `rem:arithmetic-iso-invariant` for `IsSSArithmetic` (same proof as
`IsArithmetic.map_equiv`). -/
theorem IsSSArithmetic.map_equiv {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {Γ : Subgroup H} (h : IsSSArithmetic H Γ) {H'' : Type} [Group H'']
    [TopologicalSpace H''] [IsTopologicalGroup H''] (α : H ≃ₜ* H'') :
    IsSSArithmetic H'' (cmap α Γ) := by
  induction h generalizing H'' with
  | base Γ G hG e he => exact .base _ G hG (α.symm.trans e) (by rw [cmap_symm_trans, he])
  | comm Γ Γ' h' hc ih => exact .comm _ _ (ih α) (hc.map _)
  | comp Γ Γ' h' e he ih => exact .comp _ Γ' h' (α.symm.trans e) (by rw [cmap_symm_trans, he])
  | quot Γ Γ' h' K hK e he ih =>
      exact .quot _ Γ' h' K hK (α.symm.trans e) (by rw [cmap_symm_trans, he])

/-- `SO_Q(ℤ) ∩ O_Q(ℝ)°` is a semisimple arithmetic subgroup of `O_Q(ℝ)°` when `SO_Q` is
semisimple (parts (1) and (3) of `D:arithmetic`; cf. `soQ_int_arithmetic`). -/
theorem soQ_int_ssArithmetic {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ)
    (hss : IsSemisimpleScheme (SOQ U)) :
    IsSSArithmetic (OQc U) ((SOQ U).intPoints.comap (OQc U).subtype) :=
  .comp _ _ (.base _ (SOQ U) hss (ContinuousMulEquiv.refl _) (cmap_refl _))
    (ContinuousMulEquiv.refl _) (cmap_refl _)

/-- **Black box: the Borel–Harish-Chandra theorem** (`thm:borel-harish-chandra`).

Source, as cited in the manuscript: [Morris 2015, Major Theorem 5.1.11] (D. W. Morris,
*Introduction to Arithmetic Groups*, Deductive Press, 2015); see also [Platonov–Rapinchuk 1994, Theorem 4.14] (cf. Theorem 4.13) and [Borel 1969, Corollaire 13.2]. Morris is not available locally (unverified). Platonov–Rapinchuk Theorem 4.8 as cited in the manuscript is the reduction-theory theorem (fundamental sets); the lattice statement is Theorem 4.14 (verified 2026-11-17).

Statement assumed: for every topological group `H` and subgroup `Γ` such that `(Γ, H)` is a
semisimple arithmetic pair (`IsSSArithmetic`, i.e. `D:arithmetic` with `H` semisimple),
1. `Γ` is discrete in `H`, and
2. for every Borel measurable structure on `H` and every (left) Haar measure `ν` on `H`, the
   left translation action of `Γ` on `H` has a fundamental domain `F` with `ν F < ∞`
   (finite covolume).

Divergences from the textbook formulation.
* Morris's theorem is stated for `G_ℤ ⊂ G` with `G ⊂ SL_ℓ(ℝ)` a semisimple group defined over
  `ℚ`; the manuscript (and this `Prop`) states it for all arithmetic pairs of `D:arithmetic`,
  which are generated from the base case by commensurability, identity components, quotients by
  compact normal subgroups and Lie isomorphisms. That the lattice property passes through these
  clauses is standard (finite index, finitely many components, compact kernels), and is part of
  what is assumed here.
* "Semisimple Lie group" is encoded as semisimplicity of the Lie algebra of the base group
  scheme over `ℝ` (`IsSemisimpleScheme`), imposed in the base clause of
  `IsSSArithmetic`; the base is a closed `ℤ`-subgroup scheme of `SL_k` (the workspace's
  `ClosedSubgroupScheme`), not a `ℚ`-group, following `D:arithmetic`. Its `ℚ`-fibre is a
  `ℚ`-group in Morris's sense, and `G(ℤ)` is an arithmetic subgroup of it in his sense, so this
  is a special case of the textbook statement.
* "Finite covolume" is the existence of a fundamental domain of finite Haar measure, which is
  the form used by `CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient`.
* `H` is a topological group, with Lie isomorphisms read as topological ones, as in
  `IsArithmetic`. -/
def BorelHarishChandra : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ : Subgroup H),
    IsSSArithmetic H Γ →
      IsDiscrete (Γ : Set H) ∧
        ∀ [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure],
          ∃ F : Set H, IsFundamentalDomain Γ F ν ∧ ν F < ⊤

end CliffAuto.BlackBox
