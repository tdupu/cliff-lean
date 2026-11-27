import CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal
import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel

/-!
# The scalar μ₂ group scheme is the kernel spectrum

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the integral
kernel Hopf-ideal equality identifies Tau Ceti's scheme-theoretic
kernel of the coinvariant projection with the chosen scalar μ₂ group
scheme. This is a comparison of group schemes over `Spec ℤ`.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealQuotientIso
open SpinMuTwoGeneralOriginalHopfProjection
open SpinMuTwoGeneralKernelHopfIdeal
open SpinMuTwoGeneralCandidateHopf
open SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F :=
  AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The chosen μ₂ Hopf spectrum is the kernel of the candidate
projection as a group scheme over `Spec ℤ`. -/
noncomputable def chosenMuTwoKernelSpecIso :
    F.obj muTwoHopfObj ≅
      TauCeti.CommHopfAlgCat.kernelSpec (candidateHopfToSpin M) := by
  have he : TauCeti.CommHopfAlgCat.kernelHopfIdeal (candidateHopfToSpin M) =
      scalarIdealQ M := kernelHopfIdeal_eq_scalarIdealQ M
  exact F.mapIso (scalarIdealQQuotientIso M).op ≪≫
    eqToIso (congrArg
      (TauCeti.CommHopfAlgCat.quotientSpec (spinHopfObjQ M).unop) he.symm)

/-- The kernel inclusion agrees with the chosen scalar subgroup map
after the checked kernel-spectrum comparison. -/
theorem chosenMuTwoKernelSpecIso_hom_comp_ι :
    (chosenMuTwoKernelSpecIso M).hom ≫
        TauCeti.CommHopfAlgCat.kernelSpecι (candidateHopfToSpin M) =
      F.map (scalarHopfQ M).op := by
  have he : TauCeti.CommHopfAlgCat.kernelHopfIdeal (candidateHopfToSpin M) =
      scalarIdealQ M := kernelHopfIdeal_eq_scalarIdealQ M
  simp only [chosenMuTwoKernelSpecIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rw [TauCeti.CommHopfAlgCat.kernelSpecι_def, Category.assoc,
    TauCeti.CommHopfAlgCat.eqToHom_comp_quotientSpecι
      (spinHopfObjQ M).unop he.symm]
  rw [TauCeti.CommHopfAlgCat.hopfSpec_map_comp_quotientSpecι]
  rw [mkQuotient_comp_scalarIdealQQuotientIso_hom M]

/-- The scalar inclusion is the fibre over the identity of the
represented coinvariant projection, as a pullback of group schemes
over `Spec ℤ`. -/
theorem chosenScalar_isPullback :
    IsPullback (F.map (scalarHopfQ M).op)
      (0 : F.obj muTwoHopfObj ⟶
        Grp.trivial (Over (Spec (CommRingCat.of ℤ))))
      (F.map (candidateHopfToSpin M).op)
      (0 : Grp.trivial (Over (Spec (CommRingCat.of ℤ))) ⟶
        F.obj (op (candidateHopfObj M))) := by
  apply (TauCeti.CommHopfAlgCat.isPullback_kernelSpec
    (candidateHopfToSpin M)).of_iso'
    (chosenMuTwoKernelSpecIso M) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact chosenMuTwoKernelSpecIso_hom_comp_ι M
  · simp
  · simp
  · simp

#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare.chosenMuTwoKernelSpecIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare.chosenMuTwoKernelSpecIso_hom_comp_ι
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare.chosenScalar_isPullback

end CliffAuto.Representability.SpinMuTwoGeneralKernelSpecCompare
