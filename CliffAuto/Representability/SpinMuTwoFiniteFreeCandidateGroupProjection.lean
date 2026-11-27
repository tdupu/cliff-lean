import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixFppfGroup
import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup
import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection

/-!
# Finite-free Spin projection to the represented affine fppf scalar quotient

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the checked
chosen-basis and chosen-Hopf comparisons transfer the represented
matrix-form scalar quotient projection to every finite-free integral
quadratic form with a selected basis. This establishes an epimorphic
group map on the affine fppf site. The identification of its kernel
with the source form's scalar `μ₂` is a separate obligation.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection

open SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoGeneralChosenMatrixFppfGroup
open SpinMuTwoGeneralCandidateGroupProjection
open SpinMuTwoGeneralHopfPresentation SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The source form's Spin affine-fppf group sheaf is the chosen Hopf
Spin point group sheaf after choosing a basis. -/
noncomputable def finiteFreeSpinChosenHopfFppfIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinFppfGroup b q M hM ≅
      TauCeti.CommHopfAlgCat.pointsFppfGroupObject (spinHopfObjQ M).unop :=
  (finiteFreeSpinFppfGroupIso b q M hM) ≪≫
    (chosenHopfMatrixFppfGroupIso M).symm

/-- Epimorphic affine-fppf group projection from the finite-free Spin
sheaf to the represented scalar quotient group sheaf. -/
noncomputable def finiteFreeCandidateGroupProjection
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinFppfGroup b q M hM ⟶ candidateGroupSheaf M :=
  (finiteFreeSpinChosenHopfFppfIso b q M hM).hom ≫
    candidateGroupProjection M

theorem finiteFreeCandidateGroupProjection_epi
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Epi (finiteFreeCandidateGroupProjection b q M hM) := by
  unfold finiteFreeCandidateGroupProjection
  letI : Epi (candidateGroupProjection M) := candidateGroupProjection_epi M
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection.finiteFreeSpinChosenHopfFppfIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection.finiteFreeCandidateGroupProjection
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection.finiteFreeCandidateGroupProjection_epi

end CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection
