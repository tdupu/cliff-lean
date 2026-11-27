import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix
import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare
import CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalarMono
import CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair
import CliffAuto.Representability.SpinMuTwoGeneralRelativeCentral

/-!
# `thm:short-exact-sequence`, clause (A): the scalar sequence on the big fppf site

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
Theorem `thm:short-exact-sequence` (line 3594), first two sentences:

> Let $q$ be a quadratic form over $\ZZ$ on a free module $W$ of finite rank.
> The scalars $\mu_2\subset\Spin_q$ form a central closed subgroup scheme, the
> fppf quotient sheaf $\PSpin_q=\Spin_q/\mu_2$ is represented by an affine group
> scheme over $\ZZ$, and we have the following exact sequence of sheaves of
> groups on the big fppf site of $\Spec(\ZZ)$:
> $1 \to \mu_2 \to \Spin_q \to \PSpin_q \to 1$.

This file only *assembles* results proved in the Codex item-35 modules
(`SpinMuTwo*`); it adds no new mathematics. Main declaration:
`ShortExactSequenceA.thm_short_exact_sequence_A`.

## How each phrase is formalized

* *Big fppf site of `Spec ℤ`.* `Scheme.fppfTopology` on the category `Scheme.{0}`
  of all schemes (the terminal object is `Spec ℤ`, so schemes over `Spec ℤ` are
  all schemes; `Over.equivalenceOfIsTerminal specZIsTerminal`). Sheaves of groups
  are group objects `Grp (Sheaf Scheme.fppfTopology (Type 1))`; `Type 1` because
  Yoneda is universe-lifted.
* *`Spin_q`.* `spinSheaf b q`: the big-fppf sheafification of the original group
  functor `X ↦ Spin(q_{Γ(X)})`, where `q_R` is the base-changed form on
  `R ⊗[ℤ] W` and `Spin` is the manuscript's `defn:spin` in `CliffordAlgebra (-q_R)`
  (`CliffFamily.spinSub`). Its representability by the affine group scheme
  `spinGrpQ M` (with `M` a describing matrix) is
  `SpinMuTwoFiniteFreeGroupYoneda.finiteFreeSpinGroupYonedaIso`, recorded in
  conjunct (1).
* *`μ₂`.* The represented group sheaf of `Spec ℤ[ℤ/2]` (chosen Hopf model of
  `Spec ℤ[t]/(t²-1)`), `SpinMuTwoGeneralBigFppfScalar.chosenMuTwoBigFppfGroup`.
* *Central closed subgroup scheme.* The scalar map of group schemes
  `scalarGrpHomQ M : μ₂ → Spin` is a closed immersion, gives a
  `TauCeti.ClosedSubgroupScheme` over `Spec ℤ`, and is central on every test
  scheme over `Spec ℤ` (conjunct (2)).
* *`PSpin_q` is represented by an affine group scheme over `ℤ`.*
  `PSpin_q := bigFppfYonedaGroup.obj (candidateAbsoluteGroup M)`, the group
  scheme `Spec` of the commutative Hopf `ℤ`-algebra of `μ₂`-coinvariants
  (`hopfSpec ℤ` of `candidateHopfObj M`), so it is affine (conjunct (3)).
* *The fppf quotient sheaf `Spin_q/μ₂`.* Two forms are given (conjunct (4)):
  the projection is the categorical cokernel of `μ₂ → Spin_q` in big-fppf group
  sheaves, and (in the chosen Hopf model) its underlying map of type-valued sheaves
  is an effective epimorphism whose kernel pair is the `μ₂`-translation action
  `μ₂ × Spin ⇉ Spin`, i.e. `Spin ×_{PSpin} Spin = μ₂ × Spin`; so `PSpin_q` is the
  coequalizer (= fppf quotient sheaf) of the action groupoid.
* *Exactness of `1 → μ₂ → Spin_q → PSpin_q → 1`.* `ι` is mono, `ι ≫ π = 0`,
  `ι` is the categorical kernel of `π`, and `π` is epi (conjunct (5)).

## Divergences

* A basis `b` of `W` is chosen (the source has "free of finite rank"); a
  describing integer matrix is chosen internally (`describingMatrix`). The object
  `spinSheaf b q` is the sheafified original functor; the quotient object and
  maps are constructed from the chosen-basis Hopf presentation. Basis independence
  of `PSpin_q` follows from the universal property (cokernel), but no explicit
  comparison between two bases is stated.
* Centrality/closedness (conjunct (2)) and the kernel-pair square (conjunct (4b))
  are stated for the matrix-model group schemes `spinGrpQ M` / chosen Hopf model
  `spinBigFppfGroup M`, which conjunct (1) and the Codex comparison isomorphisms
  identify with `Spin_q`; they are not re-transported to `spinSheaf b q`.
* The source's `μ₂ = Spec ℤ[t]/(t²-1)`; here `Spec ℤ[Multiplicative (ZMod 2)]`,
  isomorphic as Hopf algebras (Codex `SpinMuTwoGeneralScalarQuotientHopfIso`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code, lean-auto
child for NIGHT-QUEUE item 96) on 2026-11-17 for Taylor Dupuy, assembling
AI-written (Codex) results. Kernel-checked; fidelity not reviewed by a human.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CliffAuto.Clifford Module
  Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.ShortExactSequenceA

open SpinMuTwoFiniteFreeBigFppfNoMatrix
open SpinMuTwoFiniteFreeBigFppfSheafCompare
open SpinMuTwoFiniteFreeBigFppfProjection
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralFunctor
open SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

section Transport

variable {C : Type*} [Category* C]

/-- A kernel transported along an isomorphism of the middle object. -/
private def isKernelTransport [HasZeroMorphisms C] {K X X' Y : C} {i : K ⟶ X} {f : X ⟶ Y} {w : i ≫ f = 0}
    (h : IsLimit (KernelFork.ofι i w)) (e : X' ≅ X)
    (w' : (i ≫ e.inv) ≫ (e.hom ≫ f) = 0) :
    IsLimit (KernelFork.ofι (i ≫ e.inv) w') :=
  IsKernel.ofIso f h _ e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)

private theorem mono_comp_inv {K X X' : C} (i : K ⟶ X) [Mono i] (e : X' ≅ X) :
    Mono (i ≫ e.inv) := inferInstance

private theorem epi_hom_comp {X X' Y : C} (f : X ⟶ Y) [Epi f] (e : X' ≅ X) :
    Epi (e.hom ≫ f) := inferInstance

end Transport

/-- `Spin_q` on the big fppf site: the sheafification of the original
group functor `X ↦ Spin(q_{Γ(X)})` of the finite-free form `q`. -/
noncomputable abbrev spinSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  finiteFreeSpinBigFppfSheafGroup b q (describingMatrix b q) (describingMatrix_spec b q)

/-- The comparison of `spinSheaf b q` with the represented Spin group sheaf. -/
noncomputable def spinSheafIso (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    spinSheaf b q ≅ SpinMuTwoFiniteFreeBigFppfNoMatrix.spinBigFppfGroup b q :=
  finiteFreeSpinBigFppfSheafIso b q (describingMatrix b q) (describingMatrix_spec b q)

/-- `μ₂` as a big-fppf group sheaf. -/
noncomputable abbrev muTwoSheaf : Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  chosenMuTwoBigFppfGroup

/-- `PSpin_q` as a big-fppf group sheaf (represented by an affine group scheme). -/
noncomputable abbrev pspinSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  SpinMuTwoFiniteFreeBigFppfNoMatrix.pspinBigFppfGroup b q

/-- The scalar inclusion `μ₂ → Spin_q`. -/
noncomputable def scalarIncl (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    muTwoSheaf ⟶ spinSheaf b q :=
  scalarMap b q ≫ (spinSheafIso b q).inv

/-- The quotient map `Spin_q → PSpin_q`. -/
noncomputable def proj (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    spinSheaf b q ⟶ pspinSheaf b q :=
  (spinSheafIso b q).hom ≫ projection b q

theorem scalarMap_comp_projection (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    scalarMap b q ≫ projection b q = 0 :=
  SpinMuTwoFiniteFreeBigFppfScalarTriangle.finiteFreeScalarBigFppfMap_comp_projection
    b q (describingMatrix b q) (describingMatrix_spec b q)

theorem scalarIncl_comp_proj (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    scalarIncl b q ≫ proj b q = 0 := by
  unfold scalarIncl proj
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact scalarMap_comp_projection b q

theorem scalarMap_mono (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Mono (scalarMap b q) := by
  have h1 : Mono (chosenScalarBigFppfMap (describingMatrix b q)) :=
    SpinMuTwoGeneralBigFppfScalarMono.chosenScalarBigFppfMap_mono _
  unfold scalarMap SpinMuTwoFiniteFreeBigFppfScalarTriangle.finiteFreeScalarBigFppfMap
  exact mono_comp_inv _ _

theorem scalarIncl_mono (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Mono (scalarIncl b q) := by
  have := scalarMap_mono b q
  unfold scalarIncl
  exact mono_comp_inv _ _

theorem proj_epi (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Epi (proj b q) := by
  have h : Epi (projection b q) :=
    finiteFreeCandidateBigFppfProjection_epi b q _ _
  unfold proj
  exact epi_hom_comp _ _

/-- `μ₂` is the categorical kernel of `Spin_q → PSpin_q`. -/
noncomputable def scalarIncl_isKernel (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    IsLimit (KernelFork.ofι (scalarIncl b q) (scalarIncl_comp_proj b q)) :=
  isKernelTransport (scalar_isKernel b q) (spinSheafIso b q) _

/-- `Spin_q → PSpin_q` is the categorical cokernel of `μ₂ → Spin_q`. -/
noncomputable def proj_isCokernel (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    IsColimit (CokernelCofork.ofπ (proj b q) (scalarIncl_comp_proj b q)) := by
  letI : Epi (proj b q) := proj_epi b q
  apply CokernelCofork.IsColimit.ofπ'
  intro T f hf
  have hf' : scalarMap b q ≫ ((spinSheafIso b q).inv ≫ f) = 0 := by
    simpa only [scalarIncl, Category.assoc] using hf
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' (scalar_isCokernel b q) _ hf'
  refine ⟨d, ?_⟩
  change projection b q ≫ d = (spinSheafIso b q).inv ≫ f at hd
  change ((spinSheafIso b q).hom ≫ projection b q) ≫ d = f
  rw [Category.assoc, hd, Iso.hom_inv_id_assoc]

private noncomputable instance (M : Matrix (Fin m) (Fin m) ℤ) :
    GrpObj (SpinMuTwoGeneralCandidateBigFppfGroup.spinBigFppfGroup M).X :=
  (SpinMuTwoGeneralCandidateBigFppfGroup.spinBigFppfGroup M).grp

private noncomputable instance (M : Matrix (Fin m) (Fin m) ℤ) :
    MonObj (SpinMuTwoGeneralCandidateBigFppfGroup.spinBigFppfGroup M).X :=
  (SpinMuTwoGeneralCandidateBigFppfGroup.spinBigFppfGroup M).grp.toMonObj

/-- **`thm:short-exact-sequence`, clause (A)** (auto-tex L3594–L3598), assembled
from the Codex item-35 modules. Here `M := describingMatrix b q`.

1. `Spin_q` (functor `X ↦ Spin(q_{Γ X})`) is represented by the affine group
   scheme `spinGrpQ M`, and `spinSheaf b q` is its big-fppf group sheaf.
2. `μ₂ → Spin_q` is a central closed immersion of group schemes over `Spec ℤ`
   (a `TauCeti.ClosedSubgroupScheme`).
3. `PSpin_q` is the big-fppf group sheaf of an affine group scheme over `ℤ`,
   namely `Spec` of a commutative Hopf `ℤ`-algebra.
4. `PSpin_q` is the fppf quotient `Spin_q/μ₂`: (a) cokernel in big-fppf group
   sheaves; (b) in the Hopf model, the underlying type-sheaf map is an effective
   epimorphism with kernel pair `μ₂ × Spin` (translation).
5. `1 → μ₂ → Spin_q → PSpin_q → 1` is exact: mono, zero composite, kernel, epi. -/
theorem thm_short_exact_sequence_A (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    let M := describingMatrix b q
    -- (1) Spin_q is represented by an affine group scheme
    (IsAffine (spinGrpQ M).X ∧
      Nonempty ((yonedaGrp (C := Scheme)).obj (spinGrpQ M) ≅
        Scheme.Γ ⋙ (finiteFreeFamily b q M (describingMatrix_spec b q)).spinFunctor) ∧
      Nonempty (spinSheaf b q ≅ bigFppfYonedaGroup.obj (spinGrpQ M))) ∧
    -- (2) μ₂ is a central closed subgroup scheme
    (IsClosedImmersion (scalarGrpHomQ M).hom.hom ∧
      Nonempty (TauCeti.ClosedSubgroupScheme (SpinMuTwoGeneralRelative.spinRelativeQ M)) ∧
      (∀ (T : Over (Spec (CommRingCat.of ℤ)))
        (ζ : T ⟶ SpinMuTwoRelative.muTwoRelative.X)
        (x : T ⟶ (SpinMuTwoGeneralRelative.spinRelativeQ M).X),
        Commute (ζ ≫ (SpinMuTwoGeneralRelative.scalarRelativeQ M).hom.hom) x)) ∧
    -- (3) PSpin_q is represented by an affine group scheme over ℤ
    (IsAffine (candidateAbsoluteGroup M).X ∧
      pspinSheaf b q = bigFppfYonedaGroup.obj (candidateAbsoluteGroup M)) ∧
    -- (4) PSpin_q is the fppf quotient sheaf Spin_q/μ₂
    (Nonempty (IsColimit (CokernelCofork.ofπ (proj b q) (scalarIncl_comp_proj b q))) ∧
      EffectiveEpi (candidateBigFppfProjection M).hom.hom ∧
      IsPullback
        ((CartesianMonoidalCategory.fst _ _ ≫ (chosenScalarBigFppfMap M).hom.hom) *
          CartesianMonoidalCategory.snd _ _)
        (CartesianMonoidalCategory.snd _ _)
        (candidateBigFppfProjection M).hom.hom
        (candidateBigFppfProjection M).hom.hom) ∧
    -- (5) exactness of 1 → μ₂ → Spin_q → PSpin_q → 1
    (Mono (scalarIncl b q) ∧ scalarIncl b q ≫ proj b q = 0 ∧
      Nonempty (IsLimit (KernelFork.ofι (scalarIncl b q) (scalarIncl_comp_proj b q))) ∧
      Epi (proj b q)) := by
  intro M
  refine ⟨⟨?_, ⟨SpinMuTwoFiniteFreeGroupYoneda.finiteFreeSpinGroupYonedaIso b q M
      (describingMatrix_spec b q)⟩, ⟨spinSheafIso b q⟩⟩,
    ⟨SpinMuTwoGeneralGroupMapUnderlying.scalarGrpHomQ_isClosedImmersion M,
      ⟨SpinMuTwoGeneralRelative.scalarClosedSubgroupQ M⟩,
      SpinMuTwoGeneralRelativeCentral.scalarRelativeQ_central M⟩,
    ⟨?_, rfl⟩,
    ⟨⟨proj_isCokernel b q⟩,
      SpinMuTwoGeneralBigFppfGroupEffectiveEpi.candidateBigFppfProjection_underlying_effectiveEpi M,
      SpinMuTwoGeneralBigFppfKernelPair.chosenScalarBigFppf_kernelPair M⟩,
    ⟨scalarIncl_mono b q, scalarIncl_comp_proj b q, ⟨scalarIncl_isKernel b q⟩, proj_epi b q⟩⟩
  · exact inferInstanceAs (IsAffine (Spec _))
  · exact inferInstanceAs (IsAffine (Spec _))

end CliffAuto.Representability.ShortExactSequenceA

