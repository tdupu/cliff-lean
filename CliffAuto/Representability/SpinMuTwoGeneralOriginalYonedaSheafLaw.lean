import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaGroupCompare

/-!
# Original Spin Hopf law on the affine-fppf Yoneda sheaf

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), carry the checked presheaf comparison
through affine-fppf sheafification. This compares the original
Hopf group law with the law transported to the affine Yoneda sheaf.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafLaw

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaSheafGroup
open SpinMuTwoGeneralOriginalYonedaSheafCompare
open SpinMuTwoGeneralOriginalYonedaGroupCompare
open SpinMuTwoGeneralCandidateYonedaSheaf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)
private noncomputable abbrev Y :=
  (J.uliftYoneda.{1}).obj
    (op (CommAlgCat.of ℤ (spinHopfObjQ M).unop))

set_option backward.isDefEq.respectTransparency false in
/-- The sheafified original Hopf group comparison followed by
the generic Spin affine Yoneda comparison is the canonical
underlying affine Yoneda sheaf isomorphism. -/
theorem originalSpinFppfGroupIso_comp_yoneda :
    (originalSpinFppfGroupIso M).hom.hom.hom ≫
        (spinFppfYonedaIso M).hom =
      (originalSpinSheafCarrierIso M).hom := by
  have h := congrArg
    (fun f => f ≫ (sheafificationIso (Y M)).inv)
    (congrArg (S.map) (originalSpinPresheaf_comp_yoneda M))
  simpa [originalSpinFppfGroupIso, spinFppfYonedaIso,
    originalSpinSheafCarrierIso, Functor.map_comp,
    Functor.mapGrp, Functor.mapMon] using h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafLaw.originalSpinFppfGroupIso_comp_yoneda

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafLaw
