import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGrpCompare

/-!
# Original and transported Spin groups on the affine fppf site

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compose the checked original Hopf
Yoneda/sheafification comparison with the checked convolution-point
comparison. The result compares the original affine group image with
the group law transported onto its affine Yoneda sheaf.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupBridge

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaSheafGrpCompare
open SpinMuTwoGeneralOriginalYonedaSheafGroup
open SpinMuTwoGeneralOriginalYonedaSheafCompare
open SpinMuTwoGeneralCandidateYonedaGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev F := J.uliftYoneda.{1}

private noncomputable instance : CategoryTheory.Limits.PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

/-- The original generic Spin affine group, after affine-fppf Yoneda,
is isomorphic to the group structure transported from its Hopf
convolution-point sheaf. -/
noncomputable def originalToTransportedYonedaGroupIso :
    F.mapGrp.obj (Grp.mk (G M)) ≅ spinYonedaGroupSheaf M :=
  (originalSpinGroupSheafIso M).symm ≪≫
    (originalSpinFppfGroupIso M) ≪≫ (spinYonedaGroupIso M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupBridge.originalToTransportedYonedaGroupIso

end CliffAuto.Representability.SpinMuTwoGeneralOriginalAffineGroupBridge
