import CliffAuto.Representability.ExNormOneUnits
import Mathlib.RingTheory.AdjoinRoot

/-!
# The quotient model of the quadratic algebra

For `L8290-example` (auto tex lines 7991–7993), the coefficient algebra
`R[t]/(t²-n)` is identified with Mathlib's two-coordinate
`QuadraticAlgebra R n 0`. This closes the coordinate-model gap between the
manuscript's unit group and `pointUnitaryEquiv`.
-/

namespace CliffAuto.Representability.ExNormOneQuotient

open Polynomial

/-- The polynomial `t²-n` over a commutative ring. -/
noncomputable def quadraticPolynomial {R : Type*} [CommRing R] (n : R) : R[X] := X ^ 2 - C n

/-- The quotient by `t²-n` is the two-coordinate quadratic algebra. -/
noncomputable def quotientQuadraticEquiv {R : Type*} [CommRing R] (n : R) :
    AdjoinRoot (quadraticPolynomial n) ≃ₐ[R] QuadraticAlgebra R n 0 := by
  let p := quadraticPolynomial n
  have hω : p.eval₂ (Algebra.ofId R (QuadraticAlgebra R n 0))
      (QuadraticAlgebra.omega : QuadraticAlgebra R n 0) = 0 := by
    simp only [p, quadraticPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C,
      Algebra.toRingHom_ofId]
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp [Algebra.algebraMap_eq_smul_one]
  let f : AdjoinRoot p →ₐ[R] QuadraticAlgebra R n 0 :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R _) QuadraticAlgebra.omega hω
  have hr : (AdjoinRoot.root p) * (AdjoinRoot.root p) =
      n • (1 : AdjoinRoot p) + (0 : R) • AdjoinRoot.root p := by
    have h := AdjoinRoot.eval₂_root p
    have h' : (AdjoinRoot.root p) ^ 2 - algebraMap R (AdjoinRoot p) n = 0 := by
      change (X ^ 2 - C n).eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) = 0 at h
      simpa only [eval₂_sub, eval₂_X_pow, eval₂_C, AdjoinRoot.algebraMap_eq] using h
    calc
      AdjoinRoot.root p * AdjoinRoot.root p = AdjoinRoot.root p ^ 2 := by ring
      _ = algebraMap R (AdjoinRoot p) n := sub_eq_zero.mp h'
      _ = n • (1 : AdjoinRoot p) + (0 : R) • AdjoinRoot.root p := by
        rw [Algebra.algebraMap_eq_smul_one]
        simp
  let g : QuadraticAlgebra R n 0 →ₐ[R] AdjoinRoot p :=
    QuadraticAlgebra.lift ⟨AdjoinRoot.root p, hr⟩
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply QuadraticAlgebra.algHom_ext
    simp [f, g]
  · apply AdjoinRoot.algHom_ext
    change g (f (AdjoinRoot.root p)) = AdjoinRoot.root p
    have hfroot : f (AdjoinRoot.root p) =
        (QuadraticAlgebra.omega : QuadraticAlgebra R n 0) := by
      exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId R _) QuadraticAlgebra.omega hω
    rw [hfroot]
    simp [g]

#print axioms quotientQuadraticEquiv

end CliffAuto.Representability.ExNormOneQuotient
