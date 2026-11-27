import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.PicardGroup

/-!
# Black box: fppf `𝔾_m`-torsors over `Spec R` are trivial when `Pic R = 0`

Used only by the `Pic(R) = 0` clause of `thm:short-exact-sequence`
(`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L3594–L3614):
"`PSpin_q(R) = GSpin_q(R)/R^×` for every commutative ring `R` with `Pic(R) = 0`", see
`CliffAuto.Representability.ShortExactSequenceC.thm_short_exact_sequence_points`.

The textbook input is Stacks Tag 03P8 (Theorem 59.24.1): for every scheme `X`,
`H¹_fppf(X, 𝔾_m) = Pic(X)`, combined with Stacks Tag 03AJ (Lemma 21.4.3: `H¹(𝒞, ℋ)` classifies
`ℋ`-torsors) and `Pic(Spec R) = Pic(R)`. Consequently, when `Pic(R) = 0` every `𝔾_m`-torsor on
the big fppf site of `Spec R` is trivial, i.e. has a global section. Neither Mathlib nor the
pinned Tau Ceti has the fppf cohomology comparison, so the consequence is stated here as a
`def … : Prop` and is assumed only as an explicit hypothesis. It is NOT an `axiom`.

## Formulation

A `𝔾_m`-torsor over `X` on the big fppf site `(Sch/X)_fppf` is presented, through the standard
equivalence `Sh((Sch/X)_fppf) ≃ Sh(Sch_fppf)/h_X`, as a sheaf of sets `P` on the big fppf site of
all schemes together with a structure map `π : P → h_X` and an action of `𝔾_m = Γ(-, 𝒪)^×` on
the fibres of `π`, natural in the test scheme, which is simply transitive on every fibre and
whose fibres are locally nonempty (Stacks Tag 03AH, torsor). "Trivial" means that the fibre over
`id_X` is nonempty.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code, lean-auto child for
NIGHT-QUEUE item 98) on 2026-11-17 for Taylor Dupuy. Not reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.BlackBox.FppfGmTorsors

/-- A `𝔾_m`-torsor over the scheme `X` on the big fppf site, presented as a sheaf `P` over the
representable sheaf `h_X` with a simply transitive, locally nonempty action of `Γ(-, 𝒪)^×` on
the fibres of `π`. -/
structure FppfGmTorsor (X : Scheme.{0}) where
  /-- The underlying presheaf of sets on all schemes. -/
  P : Scheme.{0}ᵒᵖ ⥤ Type
  /-- `P` is a sheaf for the big fppf topology. -/
  isSheaf : Presieve.IsSheaf Scheme.fppfTopology P
  /-- The structure map to `h_X`. -/
  π : P ⟶ yoneda.obj X
  /-- The action of `𝔾_m(T) = Γ(T, 𝒪_T)^×`. -/
  act : ∀ T : Scheme.{0}ᵒᵖ, Γ(T.unop, ⊤)ˣ → P.obj T → P.obj T
  act_one : ∀ T p, act T 1 p = p
  act_mul : ∀ T c d p, act T (c * d) p = act T c (act T d p)
  π_act : ∀ T c p, π.app T (act T c p) = π.app T p
  act_natural : ∀ {T T' : Scheme.{0}} (g : T' ⟶ T) (c : Γ(T, ⊤)ˣ) (p : P.obj (op T)),
    P.map g.op (act (op T) c p) =
      act (op T') (Units.map g.appTop.hom.toMonoidHom c) (P.map g.op p)
  /-- The action is simply transitive on each fibre of `π`. -/
  simplyTransitive : ∀ T (p p' : P.obj T), π.app T p = π.app T p' → ∃! c, act T c p = p'
  /-- The fibres of `π` are fppf-locally nonempty. -/
  locallyNonempty : ∀ (T : Scheme.{0}) (f : T ⟶ X), ∃ S ∈ Scheme.fppfTopology T,
    ∀ ⦃V : Scheme.{0}⦄ (g : V ⟶ T), S g → ∃ p : P.obj (op V), π.app (op V) p = g ≫ f

/-- **Black box** (Stacks Tags 03P8 and 03AJ). If `Pic(R) = 0`, every fppf `𝔾_m`-torsor over
`Spec R` is trivial: its fibre over `id_{Spec R}` is nonempty. -/
def FppfGmTorsorsTrivial : Prop :=
  ∀ (R : Type) [CommRing R], Subsingleton (CommRing.Pic R) →
    ∀ τ : FppfGmTorsor (Spec (CommRingCat.of R)),
      ∃ p : τ.P.obj (op (Spec (CommRingCat.of R))), τ.π.app _ p = 𝟙 _

end CliffAuto.BlackBox.FppfGmTorsors
