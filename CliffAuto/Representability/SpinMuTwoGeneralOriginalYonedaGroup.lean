import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaPoints

/-!
# Original Spin Hopf law as a group-valued Yoneda presheaf

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), assemble the pointwise equivalences
between the original Spin Hopf group object and convolution
points into a natural isomorphism of group-valued presheaves.
-/

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaGroup

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop

/-- The group-valued Yoneda presheaf of the original Spin Hopf
group object agrees naturally with its convolution-point presheaf. -/
noncomputable def originalSpinGroupPresheafIso :
    yonedaGrpObj (CommHopfAlgCat.grpObj (H M)) ≅
      HopfAlgebra.pointsGroupPresheaf (H M) :=
  NatIso.ofComponents
    (fun X => (originalSpinPointMulEquiv (M := M) X.unop.unop).toGrpIso)
    (by
      intro X Y φ
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro p
      apply WithConv.ofConv_injective
      rfl)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaGroup.originalSpinGroupPresheafIso

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaGroup
