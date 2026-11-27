import CliffAuto.Representability.SpinMuTwoFiniteFreeScalarSquare
import CliffAuto.Representability.SpinGeneralFppfSheaf

/-!
# Finite-free Spin is an affine fppf sheaf

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
isomorphism to a represented matrix-form Spin functor transports the
affine-fppf sheaf property to an arbitrary finite-free integral form.
This is on the affine site; the manuscript's big-site statement remains.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFppfSheaf

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinFunctorIso
open SpinGeneralFppfSheaf

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The Spin point functor of an arbitrary finite-free integral form is
a sheaf on the affine fppf site after choosing a basis and matrix. -/
theorem spinFunctorFiniteFree_isSheaf
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Presheaf.IsSheaf affineFppfTopology
      (unopUnop CommRingCat ⋙
        ((finiteFreeFamily b q M hM).spinFunctor ⋙ forget GrpCat)) := by
  let e := Functor.isoWhiskerLeft (unopUnop CommRingCat)
    (Functor.isoWhiskerRight (spinFunctorIso b q M hM) (forget GrpCat))
  exact (Presheaf.isSheaf_of_iso_iff e).2 (spinFunctorQ_isSheaf M)

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfSheaf.spinFunctorFiniteFree_isSheaf

end CliffAuto.Representability.SpinMuTwoFiniteFreeFppfSheaf
