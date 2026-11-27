import CliffAuto.Representability.ExNormOneBaseRescaleInverseEquations

/-!
# Scalar-extended rescaling is an algebra isomorphism

For `L8290-example` (auto tex lines 7994–7998), the algebra map induced
by the integral rescaling becomes an isomorphism after scalar extension to
`ℚ`, provided `a ≠ 0`. The manuscript assumes `a > 1`; the categorical
pullback comparison remains a separate obligation.
-/

namespace CliffAuto.Representability.ExNormOneBaseRescaleAlgEquiv

open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseHomCoords
open CliffAuto.Representability.ExNormOneBaseRescaleInverse
open CliffAuto.Representability.ExNormOneBaseRescaleInverseEquations
open CliffAuto.Representability.ExNormOneScalarRescale

theorem inv_comp_rescale (n a : ℤ) (ha : a ≠ 0) :
    (baseRescaleInv n a ha).comp (baseRescaleAlgHom n a) =
      AlgHom.id ℚ (BaseCoord n) := by
  apply baseAlgHom_ext n (baseObj n)
  · change baseRescaleInv n a ha (baseRescaleAlgHom n a (baseX n)) = baseX n
    have hcast : baseRescaleInv n a ha
        (a : BaseCoord (n * a ^ 2)) = (a : BaseCoord n) := by
      exact map_intCast (baseRescaleInv n a ha).toRingHom a
    rw [baseRescaleAlgHom_x, map_mul, hcast, baseRescaleInv_x]
    exact baseInversePoint_x n a ha
  · change baseRescaleInv n a ha (baseRescaleAlgHom n a (baseY n)) = baseY n
    rw [baseRescaleAlgHom_y, baseRescaleInv_y]
    exact baseInversePoint_y n a ha

theorem rescale_comp_inv (n a : ℤ) (ha : a ≠ 0) :
    (baseRescaleAlgHom n a).comp (baseRescaleInv n a ha) =
      AlgHom.id ℚ (BaseCoord (n * a ^ 2)) := by
  apply baseAlgHom_ext (n * a ^ 2) (baseObj (n * a ^ 2))
  · change baseRescaleAlgHom n a
        (baseRescaleInv n a ha (baseX (n * a ^ 2))) = baseX (n * a ^ 2)
    rw [baseRescaleInv_x]
    have h := congrArg (baseRescaleAlgHom n a) (baseInversePoint_x n a ha)
    have hcast : baseRescaleAlgHom n a
        (a : BaseCoord n) = (a : BaseCoord (n * a ^ 2)) := by
      exact map_intCast (baseRescaleAlgHom n a).toRingHom a
    rw [map_mul, hcast, baseRescaleAlgHom_x] at h
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hu : IsUnit (a : BaseCoord (n * a ^ 2)) := by
      let f : ℚ →+* BaseCoord (n * a ^ 2) :=
        Algebra.TensorProduct.includeLeftRingHom
      have hunit : IsUnit (f (a : ℚ)) :=
        (isUnit_iff_ne_zero.mpr haQ).map f
      simpa only [map_intCast] using hunit
    exact hu.mul_left_cancel h
  · change baseRescaleAlgHom n a
        (baseRescaleInv n a ha (baseY (n * a ^ 2))) = baseY (n * a ^ 2)
    rw [baseRescaleInv_y, baseInversePoint_y, baseRescaleAlgHom_y]

/-- The actual scalar extension of the integral coordinate map is an
algebra isomorphism over `ℚ` when `a ≠ 0`. -/
noncomputable def baseRescaleAlgEquiv (n a : ℤ) (ha : a ≠ 0) :
    BaseCoord n ≃ₐ[ℚ] BaseCoord (n * a ^ 2) :=
  AlgEquiv.ofBijective (baseRescaleAlgHom n a) (by
    constructor
    · intro x y h
      have h' := congrArg (baseRescaleInv n a ha) h
      simpa only [← AlgHom.comp_apply, inv_comp_rescale, AlgHom.id_apply] using h'
    · intro y
      refine ⟨baseRescaleInv n a ha y, ?_⟩
      have h := congrArg (fun f : BaseCoord (n * a ^ 2) →ₐ[ℚ]
        BaseCoord (n * a ^ 2) => f y) (rescale_comp_inv n a ha)
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h)

#print axioms inv_comp_rescale
#print axioms rescale_comp_inv
#print axioms baseRescaleAlgEquiv

end CliffAuto.Representability.ExNormOneBaseRescaleAlgEquiv
