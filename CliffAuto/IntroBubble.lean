import CliffAuto.Domains.FundamentalDomain

/-!
# Introduction theorem `thm:bubble-domain`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`thm:bubble-domain` (L756-762), with the introduction's definitions of unimodular pairs (L748)
and of the bubble domain (L750-754). The theorem restates `T:fundamental-domain` (L5123) and is
derived here from the proved body results:

* `CliffAuto.Domains.FundamentalDomain.fundamental_domain` (`T:fundamental-domain`);
* `CliffAuto.Domains.BubbleDomain.mem_bubble_iff_core`, `core_iff_sphere`, `core_zero`
  (the steps of `T:characterization-of-bubble-domain` relating `B` to `|cx + d| ≥ 1`);
* `CliffAuto.Orders.ProperInputs.isSL2O_swap`, `isSL2O_swap'` (right multiplication by `∓S`).

Main declarations: `introBubbleDomain` (the introduction's `B`), `introBubbleDomain_eq` (it is
the body's `B` of `def:bubble-domain`), `introDomainD`, `thm_bubble_domain`.

## The index convention

The introduction (L748, L753) lets `(λ, μ)` run over *unimodular* pairs with `μ ≠ 0`, where
`(λ, μ)` unimodular means `(* *; λ μ) ∈ SL_2(O)`. The body (`def:bubble-domain`, L5020-5037)
lets `(λ, μ)` run over the pairs with `μ ≠ 0` and `(μ, -λ)` right unimodular. Read literally the
two index sets differ, but they give the same set `B`: `(λ, μ)` is right unimodular iff
`(μ, -λ)` is (right multiplication by `(0 -1; 1 0)` and its inverse, which lie in `SL_2(O)`).
This is `introBubbleDomain_eq`, proved here; it is not an extra hypothesis.

## Conventions

As in `Domains/BubbleDomain.lean` and `Domains/FundamentalDomain.lean`: `C_n = C p`
(`n = p + 1`), `ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `|x - c| = distBdry (zpart x) (ht x) c`,
`μ^{-1} = Ring.inverse μ`, `|μ| = √(normSq μ)`; `Γ = PSL_2(O)` and `Γ_∞` are represented by their
matrices in `SL_2(O)` (`gammaSet`, `gammaInfSet`; `e_Γ` is `±1`); `Γ_∞` acts on `V_n` by `bact`;
`π(x) = x_0 + ⋯ + x_{n-1} i_{n-1}` is `piV`; "open fundamental domain" is
`IsOpenFundamentalDomain` (`defn:fundamentalDomain`, with `D̄` the closure in the ambient space).

## Divergences

* Hypotheses on `O`: "Let `Γ = PSL_2(O)` act on `ℋ^{n+1}`, where `O` is a Clifford-stable
  order" (L745) is replaced, as in the body files, by a Clifford-stable subring `O` of `C_n` that is
  discrete (`IsDiscrete`); "order ⟹ discrete" is not formalized.
* The standing clauses of `defn:fundamentalDomain` ("`E` contractible", "`Γ` acts with discrete
  orbits") are not part of `IsOpenFundamentalDomain` and are not proved.
* The polytope hypothesis is carried (`IsPolytopeInterior`) but not used by the proof.
* The intro statement claims less than the body: it omits the closure formula
  `D̄ = {x ∈ B : π(x) ∈ F̄}` of `T:fundamental-domain`, which is therefore not restated here.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.FundamentalDomain

noncomputable section

namespace CliffAuto.IntroBubble

variable {p : ℕ}

/-- The introduction's bubble domain (L750-754): `x ∈ ℋ^{n+1}` with `|x - μ^{-1}λ| ≥ 1/|μ|`
for all unimodular `(λ, μ)` (i.e. `(* *; λ μ) ∈ SL_2(O)`) with `μ ≠ 0`. -/
def introBubbleDomain (O : Subring (C p)) : Set (E (p + 1)) :=
  {x | 0 < ht x ∧ ∀ l m : C p, m ≠ 0 → RightUnimodular O l m →
    1 / Real.sqrt (normSq (ι := Fin p) m) ≤
      distBdry (ι := Fin p) (zpart x) (ht x) (Ring.inverse m * l)}

/-- `(c, d)` right unimodular ⟹ `(d, -c)` right unimodular (right multiplication by `S`). -/
theorem rightUnimodular_swap' {O : Subring (C p)} {c d : C p} (h : RightUnimodular O c d) :
    RightUnimodular O d (-c) := by
  obtain ⟨a, b, hg⟩ := h
  exact ⟨b, -a, isSL2O_swap' hg⟩

/-- `(c, d)` right unimodular ⟹ `(-d, c)` right unimodular (right multiplication by `-S`). -/
theorem rightUnimodular_swap {O : Subring (C p)} {c d : C p} (h : RightUnimodular O c d) :
    RightUnimodular O (-d) c := by
  obtain ⟨a, b, hg⟩ := h
  exact ⟨-b, a, isSL2O_swap hg⟩

/-- The introduction's `B` equals the body's `B` (`def:bubble-domain`): the two index
conventions give the same bubbles. -/
theorem introBubbleDomain_eq {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) : introBubbleDomain O = bubbleDomain O := by
  ext x
  constructor
  · rintro ⟨hx, hB⟩
    refine (mem_bubble_iff_core hO hdisc hx).2 fun μ ν h => ?_
    by_cases hμ0 : μ = 0
    · subst hμ0; exact core_zero hO hdisc h x
    have hB' := hB (-ν) μ hμ0 (rightUnimodular_swap h)
    rw [mul_neg] at hB'
    exact (core_iff_sphere hO h hμ0 hx).2 hB'
  · intro hxB
    have hx := hxB.1
    have hC := (mem_bubble_iff_core hO hdisc hx).1 hxB
    refine ⟨hx, fun l m hm0 h => ?_⟩
    have h' := rightUnimodular_swap' h
    have := (core_iff_sphere hO h' hm0 hx).1 (hC _ _ h')
    rwa [mul_neg, neg_neg] at this

/-- The set `D = {x ∈ B° : π(x) ∈ F}` of `thm:bubble-domain`, with the introduction's `B`. -/
def introDomainD (O : Subring (C p)) (F : Set (E p)) : Set (E (p + 1)) :=
  interior (introBubbleDomain O) ∩ piV ⁻¹' F

/-- **`thm:bubble-domain`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`thm:bubble-domain`, line 756):

> Let `F` be an open fundamental domain for `Γ_∞` acting on `V_n` which is the interior of a
> compact convex polytope. The set
> `D = {x_0 + x_1 i_1 + ⋯ + x_n i_n ∈ B° : x_0 + x_1 i_1 + ⋯ + x_{n-1} i_{n-1} ∈ F} ⊂ ℋ^{n+1}`,
> where `B°` is the interior of `B`, is an open fundamental domain for `Γ`.

`B` is the introduction's bubble domain (`introBubbleDomain`, L750-754), indexed by unimodular
pairs `(λ, μ)` with `μ ≠ 0`. Derived from `fundamental_domain` (`T:fundamental-domain`) via
`introBubbleDomain_eq`. Divergences (module docstring): `O` is a Clifford-stable discrete
subring rather than a Clifford-stable order; `Γ`, `Γ_∞` are represented by matrices of
`SL_2(O)` with `e_Γ = ±1`; the polytope hypothesis `hpoly` is carried but not used. -/
theorem thm_bubble_domain {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)} (hpoly : IsPolytopeInterior F)
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F) :
    IsOpenFundamentalDomain {x : E (p + 1) | 0 < ht x} (gammaSet O)
      CliffAuto.Algorithms.L5750.act IsPMOne (introDomainD O F) := by
  have h := (fundamental_domain hO hdisc hpoly hF).1
  unfold introDomainD
  rw [introBubbleDomain_eq hO hdisc]
  exact h

end CliffAuto.IntroBubble
