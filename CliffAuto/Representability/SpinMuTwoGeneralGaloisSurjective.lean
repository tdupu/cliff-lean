import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantWeight
import CliffAuto.Representability.SpinMuTwoGaloisTransport
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap

/-!
# Surjectivity of the generic scalar μ₂ Galois map

For every integral matrix form `CFq M`, the classified scalar Hopf
coaction has a surjective Galois map. The checked coefficient Hopf
isomorphism transports that surjectivity to displayed μ₂ coordinates.
This is an input for quotient representability in
`thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralQuotientComoduleAlgebra
open SpinMuTwoGeneralScalarQuotientHopfIso
open SpinMuTwoGaloisTransport SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoordQ :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoordQ M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (SpinCoordQ M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoordQ M) := Algebra.toModule

/-- Each generic Hopf coinvariant is fixed by the scalar comodule algebra. -/
private theorem coinvariant_memQ (b : (scalarIdealQ M).coinvariants) :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      scalarComoduleAlgebraQ M
    algebraMap (scalarIdealQ M).coinvariants (SpinCoordQ M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoordQ M) (SpinCoordQ M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    scalarComoduleAlgebraQ M
  rw [scalar_coinvariantsQ_eq]
  exact b.property

/-- The generic scalar Galois map is the classified Hopf-ideal
canonical map. -/
theorem scalar_galoisMapQ_eq_canonicalMap :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      scalarComoduleAlgebraQ M
    ComoduleAlgebra.galoisMap (B := (scalarIdealQ M).coinvariants)
      (coinvariant_memQ M) = (scalarIdealQ M).canonicalMap := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    scalarComoduleAlgebraQ M
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [ComoduleAlgebra.galoisMap_tmul,
    TauCeti.HopfIdeal.canonicalMap_tmul]
  rfl

/-- The generic classified scalar-action Galois map is surjective. -/
theorem scalar_galoisMapQ_surjective :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      scalarComoduleAlgebraQ M
    Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdealQ M).coinvariants)
        (coinvariant_memQ M)) := by
  rw [scalar_galoisMapQ_eq_canonicalMap]
  exact TauCeti.HopfIdeal.canonicalMap_surjective (scalarIdealQ M)

set_option maxRecDepth 2048 in
/-- Surjectivity remains true after writing the scalar coefficient
Hopf algebra as the displayed integral μ₂ group algebra. -/
theorem standardScalar_galoisMapQ_surjective :
    letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
      scalarComoduleAlgebraQ M
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
    Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdealQ M).coinvariants)
        (coinvariant_after_corestrict
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M))
          (coinvariant_memQ M))) := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    scalarComoduleAlgebraQ M
  let e : ScalarCoordQ M ≃ₐc[ℤ] MuTwoCoord :=
    CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)
  have hs : Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdealQ M).coinvariants)
        (coinvariant_memQ M)) := scalar_galoisMapQ_surjective M
  exact galoisMap_corestrict_surjective
    (R := ℤ) (C := ScalarCoordQ M) (D := MuTwoCoord)
    (A := SpinCoordQ M) (B := (scalarIdealQ M).coinvariants)
    e (coinvariant_memQ M) hs

#print axioms CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective.scalar_galoisMapQ_eq_canonicalMap
#print axioms CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective.scalar_galoisMapQ_surjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective.standardScalar_galoisMapQ_surjective

end CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective
