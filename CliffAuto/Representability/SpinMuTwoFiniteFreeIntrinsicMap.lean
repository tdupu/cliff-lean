import CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicForm
import CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality

/-!
# Basis independence of base-change maps

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the ring-map
transport on `R ⊗[ℤ] W` is intrinsic, although the existing definition
uses basis coordinates. On a pure tensor it sends `r ⊗ w` to
`f(r) ⊗ w`; additivity then gives equality for any two bases.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicMap

open CliffAuto.Clifford Module TensorProduct
open SpinMuTwoFiniteFreeBaseChange SpinMuTwoFiniteFreeNaturality

variable {m n : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- Coordinate-defined base change has the intrinsic pure-tensor formula. -/
theorem baseChangedMap_tmul (b : Basis (Fin m) ℤ W)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) (w : W) :
    baseChangedMap b f (r ⊗ₜ w) = f r ⊗ₜ w := by
  apply (baseChangedCoords b S).injective
  funext i
  rw [baseChangedMap_coords]
  simp [baseChangedCoords, Basis.equivFun_apply]

/-- The semilinear base-change map is independent of the basis used
to express it in coordinates. -/
theorem baseChangedMap_basis_independent
    (b : Basis (Fin m) ℤ W) (b' : Basis (Fin n) ℤ W)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    baseChangedMap b f = baseChangedMap b' f := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w => rw [baseChangedMap_tmul, baseChangedMap_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicMap.baseChangedMap_tmul
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicMap.baseChangedMap_basis_independent

end CliffAuto.Representability.SpinMuTwoFiniteFreeIntrinsicMap
