import CliffAuto.Representability.SpinMuTwoFiniteFreeSpinRepresentable
import CliffAuto.Representability.SpecRepresentableByEval

/-!
# Comparing represented finite-free and matrix Spin points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
chosen-basis representing isomorphism is the inverse Spin equivalence
after evaluating the matrix-model representing point. This explicit
formula connects the group-scheme scalar map to the source form.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeRepresentingPoints

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeSpinEquiv SpinMuTwoFiniteFreeSpinRepresentable
open SpecRepresentableByEval

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- Evaluating a represented finite-free Spin point and then changing
basis gives the represented matrix-model Spin point. -/
theorem finiteFreeSpinPoint_compare
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (X : Scheme)
    (t : X ⟶ Spec (coordRing ((CFq M).spinPolys (CFq M).idElem))) :
    spinEquiv b q M hM (Scheme.Γ.obj (op X))
        ((specRepresentableBy _ _ (finiteFreeSpinRepresentableIso b q M hM)).homEquiv t) =
      (specRepresentableBy _ _ (CFq M).spinIso).homEquiv t := by
  rw [specRepresentableBy_homEquiv_apply, specRepresentableBy_homEquiv_apply]
  change (spinEquiv b q M hM (Scheme.Γ.obj (op X)))
    ((spinEquiv b q M hM (Scheme.Γ.obj (op X))).symm
      (((CFq M).spinIso).hom.app (Scheme.Γ.obj (op X))
        ((Scheme.ΓSpecIso _).inv ≫ t.appTop))) =
    ((CFq M).spinIso).hom.app (Scheme.Γ.obj (op X))
      ((Scheme.ΓSpecIso _).inv ≫ t.appTop)
  exact (spinEquiv b q M hM (Scheme.Γ.obj (op X))).apply_symm_apply _

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeRepresentingPoints.finiteFreeSpinPoint_compare

end CliffAuto.Representability.SpinMuTwoFiniteFreeRepresentingPoints
