import CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates

/-!
# Scalar extension of integral norm-one rescaling

For `L8290-example` (auto-tex lines 7994–7998), this is the
tensor-product coordinate-ring map obtained from the integral
group-scheme morphism. It has the displayed action on coordinates.
-/

namespace CliffAuto.Representability.ExNormOneScalarRescale

open scoped TensorProduct
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
open CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates

/-- Extend the integral coordinate map from `ℤ` to `ℚ`. -/
noncomputable def baseRescaleAlgHom (n a : ℤ) :
    BaseCoord n →ₐ[ℚ] BaseCoord (n * a ^ 2) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (integralRescaleRingHom n a).toIntAlgHom

/-- The `x` coordinate of the tensor-product algebra. -/
noncomputable def baseX (n : ℤ) : BaseCoord n :=
  Algebra.TensorProduct.includeRight (integralX n)

/-- The `y` coordinate of the tensor-product algebra. -/
noncomputable def baseY (n : ℤ) : BaseCoord n :=
  Algebra.TensorProduct.includeRight (integralY n)

/-- Scalar extension retains the formula `x ↦ ax`. -/
theorem baseRescaleAlgHom_x (n a : ℤ) :
    baseRescaleAlgHom n a (baseX n) =
      (a : BaseCoord (n * a ^ 2)) * baseX (n * a ^ 2) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (integralRescaleRingHom n a).toIntAlgHom)
      (1 ⊗ₜ[ℤ] integralX n) = _
  rw [Algebra.TensorProduct.map_tmul]
  change (1 ⊗ₜ[ℤ] integralRescaleRingHom n a (integralX n)) = _
  rw [integralRescaleRingHom_x]
  change Algebra.TensorProduct.includeRight
    ((a : IntegralCoord (n * a ^ 2)) * integralX (n * a ^ 2)) = _
  rw [map_mul, map_intCast]
  rfl

/-- Scalar extension retains the formula `y ↦ y`. -/
theorem baseRescaleAlgHom_y (n a : ℤ) :
    baseRescaleAlgHom n a (baseY n) = baseY (n * a ^ 2) := by
  change (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (integralRescaleRingHom n a).toIntAlgHom)
      (1 ⊗ₜ[ℤ] integralY n) = _
  rw [Algebra.TensorProduct.map_tmul]
  change (1 ⊗ₜ[ℤ] integralRescaleRingHom n a (integralY n)) = _
  rw [integralRescaleRingHom_y]
  rfl

#print axioms baseRescaleAlgHom
#print axioms baseX
#print axioms baseY
#print axioms baseRescaleAlgHom_x
#print axioms baseRescaleAlgHom_y

end CliffAuto.Representability.ExNormOneScalarRescale
