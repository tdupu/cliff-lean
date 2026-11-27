import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Presentation of the generic scalar coinvariant ring

For every integral matrix form `CFq M`, Artin–Tate gives finite type
of the scalar coinvariant ring over `ℤ`, and the finite coordinate
inclusion is finitely presented. These are quotient-map prerequisites
for `thm:short-exact-sequence` (auto-tex L3594–L3614); quotient
representability remains a separate obligation.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCoinvariantsFinite

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

/-- Artin–Tate finite generation for the scalar coinvariant ring of
every integral matrix-form Spin coordinate algebra. -/
theorem finiteType_coinvariantsQ : Algebra.FiniteType ℤ (CoinvariantsQ M) := by
  letI : Algebra.FiniteType ℤ (SpinCoordQ M) := finiteType_spinCoordQ M
  letI : SMul ℤ (CoinvariantsQ M) := Algebra.toSMul
  letI : SMul ℤ (SpinCoordQ M) := Algebra.toSMul
  letI : IsScalarTower ℤ (CoinvariantsQ M) (SpinCoordQ M) :=
    IsScalarTower.of_algebraMap_eq' (by ext z; simp)
  have hfin : Module.Finite (CoinvariantsQ M) (SpinCoordQ M) :=
    moduleFinite_spinOverCoinvariantsQ M
  letI : Module.Finite (CoinvariantsQ M) (SpinCoordQ M) := hfin
  have hinj : Function.Injective (algebraMap (CoinvariantsQ M) (SpinCoordQ M)) := by
    intro x y h
    exact Subtype.ext h
  exact ⟨fg_of_fg_of_fg ℤ (CoinvariantsQ M) (SpinCoordQ M)
    (show (⊤ : Subalgebra ℤ (SpinCoordQ M)).FG from
      (finiteType_spinCoordQ M).out)
    Module.Finite.fg_top hinj⟩

/-- The generic scalar coinvariant ring is Noetherian. -/
theorem noetherian_coinvariantsQ : IsNoetherianRing (CoinvariantsQ M) := by
  letI : Algebra.FiniteType ℤ (CoinvariantsQ M) := finiteType_coinvariantsQ M
  exact Algebra.FiniteType.isNoetherianRing ℤ (CoinvariantsQ M)

/-- The finite generic coordinate inclusion is finitely presented. -/
theorem coinvariantMapQ_finitePresentation :
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)).FinitePresentation := by
  letI : IsNoetherianRing (CoinvariantsQ M) := noetherian_coinvariantsQ M
  have hft : Algebra.FiniteType (CoinvariantsQ M) (SpinCoordQ M) :=
    (moduleFinite_spinOverCoinvariantsQ M).finiteType
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp hft)

/-- The generic candidate affine quotient projection is locally of
finite presentation. -/
theorem projectionQ_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact coinvariantMapQ_finitePresentation M

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation.finiteType_coinvariantsQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation.noetherian_coinvariantsQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation.coinvariantMapQ_finitePresentation
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation.projectionQ_locallyOfFinitePresentation

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation
