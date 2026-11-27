import CliffAuto.Representability.SpinMuTwoCoinvariantProjection
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Finite presentation of the scalar coinvariant projection

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), Artin–Tate gives finite generation of
the scalar coinvariant algebra over `ℤ`: Spin coordinates are
finite type over `ℤ` and finite as a module over coinvariants.
The candidate affine projection is therefore finitely presented.
Flatness and identification with the fppf quotient remain open.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoCoinvariantPresentation

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCoinvariantsFinite

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants.toSubring

/-- Artin–Tate finite generation for the scalar coinvariant ring of
matrix-form Spin. This is a prerequisite for, not a construction of,
the affine fppf quotient. -/
theorem finiteType_coinvariants : Algebra.FiniteType ℤ (Coinvariants M) := by
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoord M
  letI : SMul ℤ (Coinvariants M) := Algebra.toSMul
  letI : SMul ℤ (SpinCoord M) := Algebra.toSMul
  letI : IsScalarTower ℤ (Coinvariants M) (SpinCoord M) :=
    IsScalarTower.of_algebraMap_eq' (by ext z; simp)
  have hfin : Module.Finite (Coinvariants M) (SpinCoord M) :=
    moduleFinite_spinOverCoinvariants M
  letI : Module.Finite (Coinvariants M) (SpinCoord M) := hfin
  have hinj : Function.Injective (algebraMap (Coinvariants M) (SpinCoord M)) := by
    intro x y h
    exact Subtype.ext h
  exact ⟨fg_of_fg_of_fg ℤ (Coinvariants M) (SpinCoord M)
    (show (⊤ : Subalgebra ℤ (SpinCoord M)).FG from
      (finiteType_spinCoord M).out)
    Module.Finite.fg_top hinj⟩

/-- The scalar coinvariant ring is Noetherian. -/
theorem noetherian_coinvariants : IsNoetherianRing (Coinvariants M) := by
  letI : Algebra.FiniteType ℤ (Coinvariants M) := finiteType_coinvariants M
  exact Algebra.FiniteType.isNoetherianRing ℤ (Coinvariants M)

/-- The finite coordinate inclusion is finitely presented as a ring map. -/
theorem coinvariantMap_finitePresentation :
    (algebraMap (Coinvariants M) (SpinCoord M)).FinitePresentation := by
  letI : IsNoetherianRing (Coinvariants M) := noetherian_coinvariants M
  have hft : Algebra.FiniteType (Coinvariants M) (SpinCoord M) :=
    (moduleFinite_spinOverCoinvariants M).finiteType
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp hft)

/-- The candidate affine quotient projection is locally of finite presentation. -/
theorem projection_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact coinvariantMap_finitePresentation M

#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantPresentation.finiteType_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantPresentation.noetherian_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantPresentation.coinvariantMap_finitePresentation
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantPresentation.projection_locallyOfFinitePresentation

end CliffAuto.Representability.SpinMuTwoCoinvariantPresentation
