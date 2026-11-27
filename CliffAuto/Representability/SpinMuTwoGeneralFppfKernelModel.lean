import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso

/-!
# Scalar kernel in abstract affine fppf coordinates for arbitrary forms

The classified scalar subgroup's fppf points are identified with the
chosen μ₂ Hopf algebra's fppf points, for every integral matrix form.
The induced inclusion agrees with the scalar Hopf-coordinate map.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralFppfKernelModel

open SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralHopfIdealQuotientIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The classified scalar subgroup's fppf group sheaf is isomorphic to
the fppf points of the chosen μ₂ Hopf algebra. -/
noncomputable def scalarKernelQFppfIso :
    TauCeti.CommHopfAlgCat.pointsFppfGroupObject muTwoHopfObj.unop ≅
      TauCeti.CommHopfAlgCat.pointsFppfGroupObject
        (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) where
  hom := TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
    (scalarIdealQQuotientIso M).hom
  inv := TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
    (scalarIdealQQuotientIso M).inv
  hom_inv_id := by
    rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp]
    simp
  inv_hom_id := by
    rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp]
    simp

/-- Under this isomorphism, the subgroup inclusion is the fppf points
map induced by the scalar Hopf morphism. -/
theorem scalarKernelQFppfIso_hom_comp_inclusion :
    (scalarKernelQFppfIso M).hom ≫
      TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObjQ M).unop (scalarIdealQ M) =
      TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) := by
  change TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
      (scalarIdealQQuotientIso M).hom ≫
      TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
        (TauCeti.CommHopfAlgCat.mkQuotient (spinHopfObjQ M).unop (scalarIdealQ M)) = _
  rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp,
    mkQuotient_comp_scalarIdealQQuotientIso_hom]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfKernelModel.scalarKernelQFppfIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralFppfKernelModel.scalarKernelQFppfIso_hom_comp_inclusion

end CliffAuto.Representability.SpinMuTwoGeneralFppfKernelModel
