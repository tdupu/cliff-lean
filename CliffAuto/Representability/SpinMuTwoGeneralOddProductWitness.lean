import CliffAuto.Representability.SpinMuTwoGeneralOddProductUnit
import CliffAuto.Representability.SpinMuTwoOddProductWitness

/-!
# A finite generic odd-product witness for the scalar μ₂ action

For every integral matrix form `CFq M`, the checked odd-product span
of the unit yields finite families of odd Spin coordinates whose
paired products sum to one. This supplies a dual-basis input for
`thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralOddProductWitness

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoordQ :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoordQ M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (SpinCoordQ M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoordQ M) := Algebra.toModule

set_option maxRecDepth 2048 in
/-- One is a finite sum of paired products of odd coordinates for
every integral matrix-form scalar action. -/
theorem spin_exists_odd_product_sumQ :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
    letI : ComoduleAlgebra ℤ C (SpinCoordQ M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
    ∃ (n : ℕ) (u v : Fin n → SpinCoordQ M),
      (∀ i, u i ∈ Comodule.weightSpace ℤ G (SpinCoordQ M) σ) ∧
      (∀ i, v i ∈ Comodule.weightSpace ℤ G (SpinCoordQ M) σ) ∧
      (∑ i, u i * v i) = 1 := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (SpinCoordQ M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  exact SpinMuTwoOddProductWitness.exists_odd_product_sum (SpinCoordQ M)
    (SpinMuTwoGeneralOddProductUnit.spin_one_mem_oddProductSpan M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOddProductWitness.spin_exists_odd_product_sumQ

end CliffAuto.Representability.SpinMuTwoGeneralOddProductWitness
