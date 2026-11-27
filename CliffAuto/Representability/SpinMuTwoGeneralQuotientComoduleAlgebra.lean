import CliffAuto.Representability.SpinMuTwoGeneralActionTarget
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Fixed
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra

/-!
# The generic scalar quotient coaction on Spin coordinates

For every integral matrix form `CFq M`, corestricting the regular Hopf
comodule along the classified scalar quotient gives a comodule algebra
on the chosen Spin coordinate ring. Its fixed algebra is the classified
Hopf coinvariant ring. This is a weight-decomposition input for
`thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoordQ :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoordQ M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (SpinCoordQ M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoordQ M) := Algebra.toModule

/-- The right coaction of the classified scalar subgroup on generic
Spin coordinates, by corestriction of the regular Hopf comodule. -/
noncomputable def scalarComoduleQ : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
  Comodule.Corestrict
    ((TauCeti.CommHopfAlgCat.mkQuotient (SpinCoordQ M) (scalarIdealQ M)).hom.toCoalgHom)

/-- Its coaction is the quotient of the coproduct in the second factor. -/
theorem scalar_coactQ (h : SpinCoordQ M) :
    letI : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) := scalarComoduleQ M
    Comodule.coact (R := ℤ) (C := ScalarCoordQ M) h =
      TensorProduct.map LinearMap.id
        (TauCeti.CommHopfAlgCat.mkQuotient (SpinCoordQ M) (scalarIdealQ M)).hom.toLinearMap
        (Coalgebra.comul (R := ℤ) h) := by
  rfl

/-- Fixed vectors of the scalar coaction are exactly the scalar
Hopf coinvariants. -/
theorem fixed_iff_coinvariantQ (h : SpinCoordQ M) :
    letI : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) := scalarComoduleQ M
    h ∈ Comodule.fixedSubcomodule ℤ (ScalarCoordQ M) (SpinCoordQ M) ↔
      h ∈ (scalarIdealQ M).coinvariants := by
  letI : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) := scalarComoduleQ M
  rw [Comodule.mem_fixedSubcomodule, TauCeti.HopfIdeal.mem_coinvariants_iff,
    scalar_coactQ]
  rfl

/-- The generic scalar coaction is the checked quotient coproduct
algebra map. -/
theorem scalar_coactQ_eq_algHom (h : SpinCoordQ M) :
    letI : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) := scalarComoduleQ M
    Comodule.coact (R := ℤ) (C := ScalarCoordQ M) h =
      mapQuotQ M (comulMapQ M h) := by
  rw [scalar_coactQ]
  rfl

/-- The scalar quotient coaction is multiplicative. -/
noncomputable def scalarComoduleAlgebraQ :
    ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) where
  __ := scalarComoduleQ M
  coact_one := by
    rw [scalar_coactQ_eq_algHom]
    simp
  coact_mul a b := by
    rw [scalar_coactQ_eq_algHom, scalar_coactQ_eq_algHom,
      scalar_coactQ_eq_algHom]
    simp

/-- The invariant algebra of the generic scalar quotient coaction is
the classified scalar Hopf-coinvariant algebra. -/
theorem scalar_coinvariantsQ_eq :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      scalarComoduleAlgebraQ M
    ComoduleAlgebra.coinvariants ℤ (ScalarCoordQ M) (SpinCoordQ M) =
      (scalarIdealQ M).coinvariants := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    scalarComoduleAlgebraQ M
  ext h
  change (letI : Comodule ℤ (ScalarCoordQ M) (SpinCoordQ M) := scalarComoduleQ M
    h ∈ Comodule.fixedSubcomodule ℤ (ScalarCoordQ M) (SpinCoordQ M)) ↔
      h ∈ (scalarIdealQ M).coinvariants
  exact fixed_iff_coinvariantQ M h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra.scalar_coactQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra.fixed_iff_coinvariantQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra.scalar_coinvariantsQ_eq

end CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra
