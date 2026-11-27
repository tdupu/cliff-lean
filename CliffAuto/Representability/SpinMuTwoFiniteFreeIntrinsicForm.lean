import CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange

/-!
# Basis independence of the finite-free base-changed quadratic form

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the quadratic
form on `R ⊗[ℤ] W` must be intrinsic. The construction in
`SpinMuTwoFiniteFreeBaseChange` uses a bilinear lift selected by a
basis. The resulting quadratic form is independent of that basis,
including over rings where `2 = 0`, because it is determined by its
values on the embedded integral vectors.

This comparison concerns the forms. The Spin functor's base-change
maps and the quotient group scheme still need their own intrinsic
comparisons.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicForm

open CliffAuto.Clifford Module TensorProduct
open SpinMuTwoFiniteFreeBaseChange

variable {m n : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- The base-changed quadratic form is independent of the integral
basis used to choose a bilinear lift of `q`. -/
theorem baseChangedForm_basis_independent
    (b : Basis (Fin m) ℤ W) (b' : Basis (Fin n) ℤ W)
    (q : QuadraticForm ℤ W) (R : Type*) [CommRing R] :
    baseChangedForm b q R = baseChangedForm b' q R := by
  apply _root_.baseChange_ext
  intro w
  rw [baseChangedForm_tmul_one, baseChangedForm_tmul_one]

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicForm.baseChangedForm_basis_independent

end CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicForm
