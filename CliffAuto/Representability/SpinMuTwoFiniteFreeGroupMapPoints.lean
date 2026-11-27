import CliffAuto.Representability.SpinMuTwoFiniteFreeRepresentingPoints
import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

/-!
# The represented scalar group map on finite-free Spin points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the generic
matrix-model scalar group-scheme morphism evaluates to the scalar μ₂
inclusion of the original finite-free quadratic form, under the
chosen-basis representing isomorphism.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapPoints

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open SpinMuTwoCoord SpinMuTwoPointNat SpinMuTwoGroupScheme SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralGroupMapUnderlying
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinEquiv
open SpinMuTwoFiniteFreeSpinRepresentable
open SpinMuTwoFiniteFreeRepresentingPoints

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The generic represented scalar group map is the source form's
scalar μ₂ inclusion on every scheme point. -/
theorem scalarGrpHomQ_point_finiteFree
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (X : Scheme)
    (ζ : X ⟶ Spec (CommRingCat.of MuTwoCoord)) :
    (specRepresentableBy _ _ (finiteFreeSpinRepresentableIso b q M hM)).homEquiv
        (ζ ≫ (scalarGrpHomQ M).hom.hom) =
      ((scalarNatCF (finiteFreeFamily b q M hM)).app (Scheme.Γ.obj (op X))).hom
        ((specRepresentableBy _ _ rootPointIso).homEquiv ζ) := by
  let R := Scheme.Γ.obj (op X)
  let ξ : rootsOfUnity 2 R :=
    (specRepresentableBy _ _ rootPointIso).homEquiv ζ
  apply (spinEquiv b q M hM R).injective
  rw [finiteFreeSpinPoint_compare b q M hM X,
    scalarGrpHomQ_point M X ζ]
  change (CFq M).muTwo R ξ =
    spinEquiv b q M hM R ((finiteFreeFamily b q M hM).muTwo R ξ)
  exact (spinEquiv_muTwo b q M hM R ξ).symm

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapPoints.scalarGrpHomQ_point_finiteFree

end CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapPoints
