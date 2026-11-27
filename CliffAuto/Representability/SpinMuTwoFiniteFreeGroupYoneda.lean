import CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapPoints

/-!
# Group-scheme Yoneda model for finite-free Spin

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the affine
matrix-model Spin group scheme represents the original finite-free
form's Spin group functor after choosing a basis. The comparison
retains the group law, not just the underlying affine scheme.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeGroupYoneda

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFamily
open SpinMuTwoFiniteFreeSpinFunctorIso

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The matrix-model affine Spin group scheme represents the
finite-free form's group-valued functor on all test schemes. -/
noncomputable def finiteFreeSpinGroupYonedaIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    (yonedaGrp (C := Scheme)).obj (spinGrpQ M) ≅
      Scheme.Γ ⋙ (finiteFreeFamily b q M hM).spinFunctor := by
  letI := spinGroupScheme M
  exact (yonedaGrpObjIsoOfRepresentableBy
      (Spec (coordRing ((CFq M).spinPolys (CFq M).idElem)))
      (Scheme.Γ ⋙ (CFq M).spinFunctor)
      (specRepresentableBy _ _ (CFq M).spinIso)) ≪≫
    Functor.isoWhiskerLeft Scheme.Γ (spinFunctorIso b q M hM).symm

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeGroupYoneda.finiteFreeSpinGroupYonedaIso

end CliffAuto.Representability.SpinMuTwoFiniteFreeGroupYoneda
