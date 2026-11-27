import CliffAuto.Representability.SpinMuTwoGeneralBigFppfGroupEffectiveEpi
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

/-!
# The scalar kernel pair on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
scalar μ₂ subgroup is the fibre over the identity of the represented
coinvariant projection. The standard kernel-pair identity then gives
the translation action square needed for the group-sheaf quotient
universal property. This is a chosen matrix-form presentation.
-/

open CategoryTheory CategoryTheory.Limits
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair

open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralBigFppfKernel

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private theorem kernel_isPullback_one
    {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [HasLimits C] {G Q : Grp C} (q : G ⟶ Q) :
    IsPullback (kernel.ι q)
      (0 : kernel q ⟶ Grp.trivial C) q
      (0 : Grp.trivial C ⟶ Q) := by
  apply IsPullback.of_isLimit' ⟨by simp⟩
  apply PullbackCone.IsLimit.mk _
    (fun s => kernel.lift q s.fst (by simpa using s.condition))
  · intro s
    simp
  · intro s
    apply Subsingleton.elim
  · intro s f hf hg
    apply (cancel_mono (kernel.ι q)).mp
    simpa using hf

private noncomputable instance candidateGrpObj :
    GrpObj (candidateBigFppfGroup M).X := (candidateBigFppfGroup M).grp

private noncomputable instance candidateMonObj :
    MonObj (candidateBigFppfGroup M).X :=
  (candidateBigFppfGroup M).grp.toMonObj

private noncomputable instance spinGrpObj :
    GrpObj (spinBigFppfGroup M).X := (spinBigFppfGroup M).grp

private noncomputable instance spinMonObj :
    MonObj (spinBigFppfGroup M).X :=
  (spinBigFppfGroup M).grp.toMonObj

private noncomputable instance scalarGrpObj :
    GrpObj chosenMuTwoBigFppfGroup.X := chosenMuTwoBigFppfGroup.grp

private noncomputable instance scalarMonObj :
    MonObj chosenMuTwoBigFppfGroup.X :=
  chosenMuTwoBigFppfGroup.grp.toMonObj

/-- The scalar μ₂ sheaf is the fibre of the candidate projection
over the identity on the big fppf site. -/
theorem chosenScalarBigFppf_isPullback_one :
    IsPullback (chosenScalarBigFppfMap M).hom.hom
      (toUnit (chosenMuTwoBigFppfGroup :
        Grp (Sheaf Scheme.fppfTopology (Type 1))).X)
      (candidateBigFppfProjection M).hom.hom
      η[(candidateBigFppfGroup M).X] := by
  let q := candidateBigFppfProjection M
  have h : IsPullback (chosenScalarBigFppfMap M)
      (0 : chosenMuTwoBigFppfGroup ⟶
        Grp.trivial (Sheaf Scheme.fppfTopology (Type 1)))
      q (0 : Grp.trivial (Sheaf Scheme.fppfTopology (Type 1)) ⟶
        candidateBigFppfGroup M) := by
    apply (kernel_isPullback_one q).of_iso'
      (scalarKernelBigFppfIso M) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact scalarKernelBigFppfIso_hom_comp_ι M
    · simp
    · simp
    · simp
  have hc := h.map (Grp.forget (Sheaf Scheme.fppfTopology (Type 1)))
  change IsPullback (chosenScalarBigFppfMap M).hom.hom
    (toUnit chosenMuTwoBigFppfGroup.X)
    (candidateBigFppfProjection M).hom.hom
    η[(candidateBigFppfGroup M).X] at hc
  exact hc

/-- The kernel pair is the left scalar translation action. -/
theorem chosenScalarBigFppf_kernelPair :
    IsPullback
      ((CategoryTheory.CartesianMonoidalCategory.fst _ _ ≫
          (chosenScalarBigFppfMap M).hom.hom) *
        CategoryTheory.CartesianMonoidalCategory.snd _ _)
      (CategoryTheory.CartesianMonoidalCategory.snd _ _)
      (candidateBigFppfProjection M).hom.hom
      (candidateBigFppfProjection M).hom.hom := by
  exact TauCeti.isPullback_mul_of_isPullback_one
    (candidateBigFppfProjection M).hom.hom
    (chosenScalarBigFppfMap M).hom.hom
    (chosenScalarBigFppf_isPullback_one M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair.chosenScalarBigFppf_isPullback_one
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair.chosenScalarBigFppf_kernelPair

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair
