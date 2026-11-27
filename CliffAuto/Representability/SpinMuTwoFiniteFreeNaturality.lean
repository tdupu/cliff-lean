import CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin

/-!
# Naturality of the finite-free form's chosen-basis model

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
coordinates make the base-changed quadratic forms into a family over
commutative rings. The base-change map is characterized by applying a
ring homomorphism to every coordinate. It preserves the quadratic forms
and the base-changed basis.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality

open CliffAuto.Clifford Module TensorProduct
open SpinMuTwoFiniteFreeBaseChange

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- Coordinatewise base change on `R ⊗[ℤ] W`, expressed using the
base-changed basis on each side. -/
noncomputable def baseChangedMap (b : Basis (Fin m) ℤ W)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (R ⊗[ℤ] W) →ₛₗ[f] (S ⊗[ℤ] W) where
  toFun x := (baseChangedCoords b S).symm (f ∘ baseChangedCoords b R x)
  map_add' x y := by
    apply (baseChangedCoords b S).injective
    funext i
    simp
  map_smul' r x := by
    apply (baseChangedCoords b S).injective
    funext i
    simp [map_mul]

/-- The base-change map applies the ring homomorphism to each coordinate. -/
theorem baseChangedMap_coords (b : Basis (Fin m) ℤ W)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R ⊗[ℤ] W) :
    baseChangedCoords b S (baseChangedMap b f x) = f ∘ baseChangedCoords b R x := by
  simp [baseChangedMap]

/-- Base change preserves the chosen basis vectors. -/
theorem baseChangedMap_basis (b : Basis (Fin m) ℤ W)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin m) :
    baseChangedMap b f (b.baseChange R i) = b.baseChange S i := by
  apply (baseChangedCoords b S).injective
  funext j
  rw [baseChangedMap_coords]
  change f ((b.baseChange R).equivFun ((b.baseChange R) i) j) =
    (b.baseChange S).equivFun ((b.baseChange S) i) j
  classical
  simp

/-- The base-change maps preserve the quadratic form over every ring map. -/
theorem baseChangedMap_form (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R ⊗[ℤ] W) :
    baseChangedForm b q S (baseChangedMap b f x) = f (baseChangedForm b q R x) := by
  let eR := baseChangedIsometry b q M hM R
  let eS := baseChangedIsometry b q M hM S
  calc
    baseChangedForm b q S (baseChangedMap b f x)
        = qR M S (baseChangedCoords b S (baseChangedMap b f x)) :=
          (eS.map_app _).symm
    _ = qR M S (f ∘ baseChangedCoords b R x) := by rw [baseChangedMap_coords]
    _ = f (qR M R (baseChangedCoords b R x)) := qR_map M f _
    _ = f (baseChangedForm b q R x) := congrArg f (eR.map_app x)

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality.baseChangedMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality.baseChangedMap_coords
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality.baseChangedMap_basis
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality.baseChangedMap_form

end CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality
