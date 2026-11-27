import CliffAuto.Representability.SpinMuTwoScalarQuotientHopfIso
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra

/-!
# Transporting a scalar comodule algebra along Hopf coordinates

The classified scalar subgroup has been identified with the displayed
integral μ₂ Hopf algebra. A comodule algebra remains a comodule algebra
after applying a bialgebra homomorphism to the coefficient factor.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoComoduleTransport

open TauCeti

variable {R C D A : Type*}
  [CommRing R] [CommRing C] [Bialgebra R C]
  [CommRing D] [Bialgebra R D]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R C A]

private theorem tensorMap_eq (f : C →ₐc[R] D) :
    TensorProduct.map (LinearMap.id : A →ₗ[R] A) f.toCoalgHom.toLinearMap =
      (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom).toLinearMap := by
  apply TensorProduct.ext'
  intro a c
  rfl

/-- Restricting the coefficient coalgebra of a comodule algebra along a
bialgebra homomorphism preserves its algebra compatibility. -/
noncomputable def corestrictComoduleAlgebra (f : C →ₐc[R] D) :
    ComoduleAlgebra R D A where
  __ := Comodule.Corestrict f.toCoalgHom
  coact_one := by
    change (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      f.toCoalgHom.toLinearMap)
        (Comodule.coact (R := R) (C := C) (M := A) (1 : A)) = 1
    rw [ComoduleAlgebra.coact_one, tensorMap_eq f]
    exact map_one (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom)
  coact_mul a b := by
    change (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      f.toCoalgHom.toLinearMap)
        (Comodule.coact (R := R) (C := C) (M := A) (a * b)) =
      (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
        f.toCoalgHom.toLinearMap)
          (Comodule.coact (R := R) (C := C) (M := A) a) *
      (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
        f.toCoalgHom.toLinearMap)
          (Comodule.coact (R := R) (C := C) (M := A) b)
    rw [ComoduleAlgebra.coact_mul, tensorMap_eq f]
    exact map_mul (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom) _ _

#print axioms CliffAuto.Representability.SpinMuTwoComoduleTransport.corestrictComoduleAlgebra

end CliffAuto.Representability.SpinMuTwoComoduleTransport
