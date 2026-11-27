import CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso

/-!
# The scalar kernel in abstract fppf coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the classified
kernel of the matrix-form `Q` quotient is identified with the fppf points
group of the chosen μ₂ Hopf algebra. Its inclusion agrees with the scalar
Hopf map. The remaining comparison to the manuscript's explicit integral
models and arbitrary finite-free `q` is separate.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoFppfKernelModel

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints SpinMuTwoHopfIdealQuotientIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The fppf group sheaf of the classified scalar subgroup is isomorphic
to the fppf points of the chosen μ₂ Hopf algebra. -/
noncomputable def scalarKernelFppfIso :
    TauCeti.CommHopfAlgCat.pointsFppfGroupObject muTwoHopfObj.unop ≅
      TauCeti.CommHopfAlgCat.pointsFppfGroupObject
        (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) where
  hom := TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
    (scalarIdealQuotientIso M).hom
  inv := TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
    (scalarIdealQuotientIso M).inv
  hom_inv_id := by
    rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp]
    simp
  inv_hom_id := by
    rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp]
    simp

/-- Under this isomorphism the closed-subgroup inclusion is the fppf
points map induced by the scalar Hopf-coordinate morphism. -/
theorem scalarKernelFppfIso_hom_comp_inclusion :
    (scalarKernelFppfIso M).hom ≫
      TauCeti.CommHopfAlgCat.quotientSubgroupPointsFppfGrpInclusion
        (spinHopfObj M).unop (scalarIdeal M) =
      TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopf M) := by
  change TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
      (scalarIdealQuotientIso M).hom ≫
      TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap
        (TauCeti.CommHopfAlgCat.mkQuotient (spinHopfObj M).unop (scalarIdeal M)) = _
  rw [← TauCeti.CommHopfAlgCat.pointsFppfGroupObjectMap_comp,
    mkQuotient_comp_scalarIdealQuotientIso_hom]

#print axioms CliffAuto.Representability.SpinMuTwoFppfKernelModel.scalarKernelFppfIso
#print axioms CliffAuto.Representability.SpinMuTwoFppfKernelModel.scalarKernelFppfIso_hom_comp_inclusion

end CliffAuto.Representability.SpinMuTwoFppfKernelModel
