import CliffAuto.BlackBox.BorelHarishChandra

/-!
# Black box: images of arithmetic subgroups under surjective `ℚ`-homomorphisms

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`thm:arithmeticity`, "The case `𝒪 = Λ`":

  "Since `ψ` is a surjective homomorphism defined over `ℚ`, [Morris 2015, Proposition 9.4.5]
  shows that `ψ(SL_2(Λ))` is commensurable with `SO_Q(ℤ)`".

This file does NOT prove the cited result. It states it as a `Prop`
(`MorrisCommensurableImage`), to be taken as an explicit hypothesis by its consumers and
discharged when it is formalized elsewhere. There is no `axiom` here.

## Main declarations

* `QHom G G'`: a homomorphism of `ℚ`-groups between the `ℚ`-fibres of two closed
  `ℤ`-subgroup schemes `G ⊂ SL_k`, `G' ⊂ SL_{k'}`: matrix entries given by polynomials with
  rational coefficients, natural group homomorphisms on `R`-points for every commutative
  `ℚ`-algebra `R`.
* `QHom.IsSurjective`: surjective on `ℂ`-points.
* `MorrisCommensurableImage : Prop` (the black box).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 68) on 2026-11-16, working for Taylor
Dupuy. All Lean statements in this file are AI-generated; the fidelity of the statements to the
manuscript and to the cited source has NOT been reviewed by a human.
-/

namespace CliffAuto.BlackBox

open CliffAuto.Arithmeticity

/-- A homomorphism of `ℚ`-groups `G_ℚ → G'_ℚ` between the generic fibres of closed
`ℤ`-subgroup schemes `G ⊂ SL_k` and `G' ⊂ SL_{k'}`. It is given by polynomials
`poly (i, j) ∈ ℚ[X_{ab}]` (the matrix entries of the image), and on `R`-points, for every
commutative `ℚ`-algebra `R`, by a group homomorphism `map R : G(R) → G'(R)` computed by these
polynomials (`map_apply`). Naturality in `R` follows from `map_apply`. -/
structure QHom {k k' : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme k)
    (G' : CliffAuto.Arithmeticity.ClosedSubgroupScheme k') where
  poly : Fin k' × Fin k' → MvPolynomial (Fin k × Fin k) ℚ
  map : ∀ (R : Type) [CommRing R] [Algebra ℚ R], G.pts R →* G'.pts R
  map_apply : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (g : G.pts R) (i j : Fin k'),
    (((map R g : G'.pts R) : (Matrix (Fin k') (Fin k') R)ˣ) : Matrix (Fin k') (Fin k') R) i j =
      MvPolynomial.aeval
        (fun ab : Fin k × Fin k =>
          ((g : (Matrix (Fin k) (Fin k) R)ˣ) : Matrix (Fin k) (Fin k) R) ab.1 ab.2)
        (poly (i, j))

/-- A `ℚ`-homomorphism is surjective (as a morphism of algebraic groups over `ℚ`) when it is
surjective on points over an algebraically closed field of characteristic `0`; we use `ℂ`. -/
def QHom.IsSurjective {k k' : ℕ} {G : CliffAuto.Arithmeticity.ClosedSubgroupScheme k}
    {G' : CliffAuto.Arithmeticity.ClosedSubgroupScheme k'} (f : QHom G G') : Prop :=
  Function.Surjective (f.map ℂ)

/-- **Black box: [Morris 2015, Proposition 9.4.5]** as cited in the proof of
`thm:arithmeticity`: the image of an arithmetic subgroup under a surjective homomorphism of
`ℚ`-groups is commensurable with the arithmetic subgroup of the target.

Source, as cited in the manuscript: D. W. Morris, *Introduction to Arithmetic Groups*,
Deductive Press, 2015, Proposition 9.4.5. The pinpoint is copied from the manuscript and has
NOT been verified against the book (no local copy available to this agent); the same fact is Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Theorem 4.1 (§4.1; verified, no semisimplicity hypothesis), and Borel, *Introduction aux groupes arithmétiques* (1969), Théorème 8.9 with Remarque 8.11 (verified).

Statement assumed: let `G ⊂ SL_k` and `G' ⊂ SL_{k'}` be closed `ℤ`-subgroup schemes
(`ClosedSubgroupScheme`), with `G` semisimple (`IsSemisimpleScheme`: the Lie
algebra of `G(ℝ)` is semisimple), and let `f : G_ℚ → G'_ℚ` be a homomorphism of `ℚ`-groups
(`QHom`) that is surjective (on `ℂ`-points). Then `f_ℝ(G(ℤ))` is commensurable with `G'(ℤ)`
in `G'(ℝ)`, where `G(ℤ) ⊂ G(ℝ)` is `ClosedSubgroupScheme.intPoints`.

Divergences from the textbook formulation (as far as it can be inferred without the book).
* Groups are presented as closed `ℤ`-subgroup schemes of `SL_k` (as in `D:arithmetic`), and
  "arithmetic subgroup of `G_ℚ`" is `G(ℤ)` for that integral model; Morris works with
  `ℚ`-subgroups of `SL_ℓ(ℝ)` and their `ℤ`-points, which is the same thing for the model
  `G ⊂ SL_k` obtained by Zariski closure. Arbitrary arithmetic subgroups (commensurable with
  `G(ℤ)`) are not quantified over; that case follows from this one.
* Restricted to semisimple source `G` (the class needed: `SL_2(Clf_q) ≅ Spin_Q`). This only
  weakens the assumed statement.
* Surjectivity is surjectivity on `ℂ`-points. -/
def MorrisCommensurableImage : Prop :=
  ∀ {k k' : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme k)
    (G' : CliffAuto.Arithmeticity.ClosedSubgroupScheme k') (f : QHom G G'),
    IsSemisimpleScheme G → f.IsSurjective →
      (G.intPoints.map (f.map ℝ)).Commensurable G'.intPoints

end CliffAuto.BlackBox
