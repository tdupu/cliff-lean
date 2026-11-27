import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfSheaf

/-!
# Affine representability of finite-free Spin

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
natural isomorphism transports the verified matrix-form Spin coordinate
representation to an arbitrary finite-free integral quadratic form.
The scalar quotient and the big fppf site remain separate obligations.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeSpinRepresentable

open CategoryTheory Opposite CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinFunctorIso

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The matrix-form Spin coordinate algebra represents the chosen-basis
finite-free Spin point functor on commutative rings. -/
noncomputable def finiteFreeSpinRepresentableIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    coyoneda.obj (op (coordRing ((CFq M).spinPolys (CFq M).idElem))) ≅
      (finiteFreeFamily b q M hM).spinFunctor ⋙ forget GrpCat :=
  (CFq M).spinIso ≪≫
    Functor.isoWhiskerRight (spinFunctorIso b q M hM).symm (forget GrpCat)

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinRepresentable.finiteFreeSpinRepresentableIso

end CliffAuto.Representability.SpinMuTwoFiniteFreeSpinRepresentable
