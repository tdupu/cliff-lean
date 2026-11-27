import CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra

/-!
# The scalar Hopf–Galois map

For matrix-form `Q` in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the Hopf-ideal canonical map for scalar μ₂ is the
Galois map of the checked scalar comodule algebra. The earlier
surjectivity theorem therefore applies to the ordinary Galois map.
Injectivity and faithful flatness over the coinvariants remain open.
-/

namespace CliffAuto.Representability.SpinMuTwoGaloisMap

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoQuotientComoduleAlgebra
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- Each Hopf coinvariant is fixed by the scalar comodule algebra. -/
private theorem coinvariant_mem (b : (scalarIdeal M).coinvariants) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    algebraMap (scalarIdeal M).coinvariants (SpinCoord M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  rw [scalar_coinvariants_eq]
  exact b.property

/-- The Galois map of the scalar coaction is the Hopf-ideal
canonical map already proved surjective. -/
theorem scalar_galoisMap_eq_canonicalMap :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    ComoduleAlgebra.galoisMap (B := (scalarIdeal M).coinvariants)
      (coinvariant_mem M) = (scalarIdeal M).canonicalMap := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [ComoduleAlgebra.galoisMap_tmul,
    TauCeti.HopfIdeal.canonicalMap_tmul]
  rfl

/-- The scalar-action Galois map is surjective. Injectivity and
faithful flatness over the coinvariants remain separate obligations. -/
theorem scalar_galoisMap_surjective :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdeal M).coinvariants)
        (coinvariant_mem M)) := by
  rw [scalar_galoisMap_eq_canonicalMap]
  exact TauCeti.HopfIdeal.canonicalMap_surjective (scalarIdeal M)

#print axioms CliffAuto.Representability.SpinMuTwoGaloisMap.scalar_galoisMap_eq_canonicalMap
#print axioms CliffAuto.Representability.SpinMuTwoGaloisMap.scalar_galoisMap_surjective

end CliffAuto.Representability.SpinMuTwoGaloisMap
