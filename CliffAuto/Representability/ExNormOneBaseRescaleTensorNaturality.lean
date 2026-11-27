import CliffAuto.Representability.ExNormOneBaseChangeMapProjections

/-!
# Scalar-extended rescaling on the tensor-product inclusions

For `L8290-example` (auto tex lines 7994–7998), the base-changed
coordinate map fixes the rational factor and acts by the original
integral coordinate map on the other factor. These formulas prepare
the comparison with the actual scheme pullback map.
-/

namespace CliffAuto.Representability.ExNormOneBaseRescaleTensorNaturality

open scoped TensorProduct
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
open CliffAuto.Representability.ExNormOneScalarRescale

theorem baseRescaleAlgHom_includeLeft (n a : ℤ) (q : ℚ) :
    baseRescaleAlgHom n a
      (Algebra.TensorProduct.includeLeftRingHom q : BaseCoord n) =
    (Algebra.TensorProduct.includeLeftRingHom q : BaseCoord (n * a ^ 2)) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
      (integralRescaleRingHom n a).toIntAlgHom) (q ⊗ₜ[ℤ] 1) = q ⊗ₜ[ℤ] 1
  rw [Algebra.TensorProduct.map_tmul]
  simp

theorem baseRescaleAlgHom_includeRight (n a : ℤ) (x : IntegralCoord n) :
    baseRescaleAlgHom n a (Algebra.TensorProduct.includeRight x) =
    Algebra.TensorProduct.includeRight (integralRescaleRingHom n a x) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
      (integralRescaleRingHom n a).toIntAlgHom) (1 ⊗ₜ[ℤ] x) =
      1 ⊗ₜ[ℤ] integralRescaleRingHom n a x
  rw [Algebra.TensorProduct.map_tmul]
  simp

#print axioms baseRescaleAlgHom_includeLeft
#print axioms baseRescaleAlgHom_includeRight

end CliffAuto.Representability.ExNormOneBaseRescaleTensorNaturality
