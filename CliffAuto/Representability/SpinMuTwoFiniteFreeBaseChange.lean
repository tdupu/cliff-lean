import CliffAuto.Representability.SpinMuTwoFiniteFreeSpin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-!
# Base change of a finite-free integral form in matrix coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the source varies a
finite-free integral form over arbitrary commutative `ℤ`-algebras. The
bilinear lift relative to a chosen basis gives such a form on `R ⊗[ℤ] W`
without inverting `2`. The base-changed basis gives its coordinate map to
`Fin m → R`.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange

open CliffAuto.Clifford Module TensorProduct

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- The quadratic form on `R ⊗[ℤ] W` obtained by base changing the bilinear
lift associated to `b`. This definition works at `2`. -/
noncomputable def baseChangedForm (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (R : Type*) [CommRing R] :
    QuadraticForm R (R ⊗[ℤ] W) :=
  (LinearMap.BilinForm.baseChange R (q.toBilin b)).toQuadraticMap

/-- The base-changed form has the prescribed value on every original vector. -/
theorem baseChangedForm_tmul_one (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (R : Type*) [CommRing R] (w : W) :
    baseChangedForm b q R (1 ⊗ₜ w) = (q w : R) := by
  rw [baseChangedForm, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
  have h : (q.toBilin b) w w = q w :=
    congrArg (fun Q : QuadraticForm ℤ W => Q w)
      (QuadraticMap.toQuadraticMap_toBilin q b)
  rw [h]
  rw [algebraMap_int_eq]
  rfl

/-- The base-changed basis gives coordinates over every commutative ring. -/
noncomputable def baseChangedCoords (b : Basis (Fin m) ℤ W)
    (R : Type*) [CommRing R] : (R ⊗[ℤ] W) ≃ₗ[R] (Fin m → R) :=
  (b.baseChange R).equivFun

/-- On original vectors, the new coordinates are the integer coordinates
cast into the target ring. -/
theorem baseChangedCoords_tmul_one (b : Basis (Fin m) ℤ W)
    (R : Type*) [CommRing R] (w : W) (i : Fin m) :
    baseChangedCoords b R (1 ⊗ₜ w) i = (b.equivFun w i : R) := by
  simp [baseChangedCoords, Basis.equivFun_apply, Basis.baseChange_repr_tmul]

/-- A matrix describing `q` in `b` also describes every base change of `q`.
This is the value comparison on the embedded integral vectors. -/
theorem baseChangedForm_matrix_tmul_one (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R] (w : W) :
    qR M R (baseChangedCoords b R (1 ⊗ₜ w)) = (q w : R) := by
  have hcoord : baseChangedCoords b R (1 ⊗ₜ w) =
      (Int.castRingHom R) ∘ b.equivFun w := by
    funext i
    exact baseChangedCoords_tmul_one b R w i
  rw [hcoord, qR_map M (Int.castRingHom R) (b.equivFun w), hM]
  change ((q (b.equivFun.symm (b.equivFun w)) : ℤ) : R) = (q w : R)
  rw [LinearEquiv.symm_apply_apply]

/-- The chosen-basis coordinate map is an isometry over every commutative
`ℤ`-algebra, including rings in which `2` is not invertible. -/
noncomputable def baseChangedIsometry (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R] :
    (baseChangedForm b q R).IsometryEquiv (qR M R) := by
  have hform : baseChangedForm b q R =
      (qR M R).comp (baseChangedCoords b R).toLinearMap := by
    apply _root_.baseChange_ext
    intro w
    rw [baseChangedForm_tmul_one, QuadraticMap.comp_apply]
    exact (baseChangedForm_matrix_tmul_one b q M hM R w).symm
  exact { toLinearEquiv := baseChangedCoords b R
          map_app' := fun x => by
            have hx := congrArg (fun Q : QuadraticForm R (R ⊗[ℤ] W) => Q x) hform
            exact hx.symm }

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange.baseChangedForm_tmul_one
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange.baseChangedCoords_tmul_one
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange.baseChangedForm_matrix_tmul_one
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange.baseChangedIsometry

end CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange
