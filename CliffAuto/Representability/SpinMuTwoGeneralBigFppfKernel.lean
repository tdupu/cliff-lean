import CliffAuto.Representability.SpinMuTwoGeneralKernelScheme
import CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# The scalar μ₂ kernel on the big fppf site

The checked group-scheme kernel is transported first through the
terminal-base equivalence and then through big-fppf Yoneda. Both
functors preserve parallel-pair limits, hence categorical kernels.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel

open SpinMuTwoGeneralKernelScheme
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralHopfPresentation
open SpinMuTwoHopfPresentation
open SpinMuTwoGeneralCandidateHopf
open SpinMuTwoGeneralOriginalHopfProjection

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F :=
  AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

private noncomputable instance : bigFppfYonedaGroup.Full := by
  unfold bigFppfYonedaGroup
  infer_instance

private noncomputable instance :
    PreservesLimitsOfShape WalkingParallelPair E.functor.mapGrp := by
  have : PreservesLimitsOfShape WalkingParallelPair
      (E.functor.mapGrp ⋙ Grp.forget Scheme.{0}) := by
    change PreservesLimitsOfShape WalkingParallelPair
      (Grp.forget (Over (Spec (CommRingCat.of ℤ))) ⋙ E.functor)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves
    E.functor.mapGrp (Grp.forget Scheme.{0})

private noncomputable instance :
    PreservesLimitsOfShape WalkingParallelPair bigFppfYonedaGroup := by
  have : PreservesLimitsOfShape WalkingParallelPair
      (bigFppfYonedaGroup ⋙ Grp.forget
        (Sheaf (Scheme.fppfTopology) (Type 1))) := by
    change PreservesLimitsOfShape WalkingParallelPair
      (Grp.forget Scheme.{0} ⋙
        (Scheme.fppfTopology).uliftYoneda.{1})
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves
    bigFppfYonedaGroup
      (Grp.forget (Sheaf (Scheme.fppfTopology) (Type 1)))

private noncomputable def scalarKernelBigFppfIsoCore :
    bigFppfYonedaGroup.obj (E.functor.mapGrp.obj (F.obj muTwoHopfObj)) ≅
      kernel (bigFppfYonedaGroup.map
        (E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op))) :=
  bigFppfYonedaGroup.mapIso
      ((E.functor.mapGrp).mapIso (scalarKernelSchemeIso M) ≪≫
        PreservesKernel.iso E.functor.mapGrp
          (F.map (candidateHopfToSpin M).op)) ≪≫
    PreservesKernel.iso bigFppfYonedaGroup
      (E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op))

private theorem scalarKernelBigFppfIsoCore_hom_comp_ι :
    (scalarKernelBigFppfIsoCore M).hom ≫
        kernel.ι (bigFppfYonedaGroup.map
          (E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op))) =
      bigFppfYonedaGroup.map
        (E.functor.mapGrp.map (F.map (scalarHopfQ M).op)) := by
  unfold scalarKernelBigFppfIsoCore
  dsimp only [Iso.trans, Functor.mapIso]
  rw [Category.assoc,
    PreservesKernel.iso_hom bigFppfYonedaGroup
      (E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op)),
    kernelComparison_comp_ι]
  rw [← Functor.map_comp]
  rw [Category.assoc,
    PreservesKernel.iso_hom E.functor.mapGrp
      (F.map (candidateHopfToSpin M).op),
    kernelComparison_comp_ι]
  rw [← Functor.map_comp, scalarKernelSchemeIso_hom_comp_ι]

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614): the chosen scalar
μ₂ group sheaf is the categorical kernel of the represented coinvariant
projection on the big fppf site. This is the matrix-form presentation;
intrinsic basis independence and the other clauses of the theorem remain open. -/
noncomputable def scalarKernelBigFppfIso :
    chosenMuTwoBigFppfGroup ≅ kernel (candidateBigFppfProjection M) :=
  scalarKernelBigFppfIsoCore M

/-- The categorical kernel inclusion is the chosen scalar map of
big-fppf group sheaves. -/
theorem scalarKernelBigFppfIso_hom_comp_ι :
    (scalarKernelBigFppfIso M).hom ≫
        kernel.ι (candidateBigFppfProjection M) =
      chosenScalarBigFppfMap M := by
  exact scalarKernelBigFppfIsoCore_hom_comp_ι M

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel.scalarKernelBigFppfIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel.scalarKernelBigFppfIso_hom_comp_ι

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernel
