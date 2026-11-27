import CliffAuto.Representability.SpinMuTwoFiniteFreeGroupYoneda

/-!
# Yoneda identification of the finite-free scalar subgroup map

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the generic
matrix-model scalar group-scheme map becomes the original finite-free
form's scalar μ₂ natural transformation under the group-valued
Yoneda representing isomorphisms.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapYoneda

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open SpinMuTwoGroupScheme SpinMuTwoGroupMap SpinMuTwoFunctor
open SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFamily
open SpinMuTwoFiniteFreeGroupMapPoints SpinMuTwoFiniteFreeGroupYoneda

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The represented scalar group map induces the finite-free form's
scalar μ₂ inclusion as a natural transformation on all test schemes. -/
theorem scalarGroupMap_finiteFree_yoneda
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    (yonedaGrp (C := Scheme)).map (scalarGrpHomQ M) ≫
        (finiteFreeSpinGroupYonedaIso b q M hM).hom =
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
        (Scheme.Γ ⋙ rootsFunctor)
        (specRepresentableBy _ _ rootPointIso)).hom ≫
          Functor.whiskerLeft Scheme.Γ
            (scalarNatCF (finiteFreeFamily b q M hM)) := by
  ext X ζ
  exact scalarGrpHomQ_point_finiteFree b q M hM (unop X) ζ

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapYoneda.scalarGroupMap_finiteFree_yoneda

end CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapYoneda
