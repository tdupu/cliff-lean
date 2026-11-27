import CliffAuto.Representability.SpinMuTwoOddProductWitness
import CliffAuto.Representability.SpinMuTwoCoinvariantWeight

/-!
# Decomposing odd Spin coordinates over scalar coinvariants

A finite odd-product decomposition of one expresses every odd-weight
coordinate as a finite sum with even coefficients. In the chosen
matrix-form Spin scalar action, those coefficients lie in the
classified μ₂-invariant coordinate ring. This is the dual-basis
calculation needed for projectivity over the invariant ring.
-/

namespace CliffAuto.Representability.SpinMuTwoOddCoordinateDecomposition

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoRoot
open SpinMuTwoScalarQuotientHopfIso SpinMuTwoScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable (A : Type*) [CommRing A] [Algebra ℤ A]
  [ComoduleAlgebra ℤ C A]

private noncomputable instance : Module ℤ A := Algebra.toModule
private noncomputable instance : Module ℤ C := Algebra.toModule

/-- Every odd weight is a finite sum of odd generators with even
coefficients, given an odd-product decomposition of one. -/
theorem odd_coordinate_decomposition
    {n : ℕ} (u v : Fin n → A)
    (hu : ∀ i, u i ∈ Comodule.weightSpace ℤ G A σ)
    (hv : ∀ i, v i ∈ Comodule.weightSpace ℤ G A σ)
    (hunit : (∑ i, u i * v i) = 1)
    (x : A) (hx : x ∈ Comodule.weightSpace ℤ G A σ) :
    (∀ i, x * u i ∈ Comodule.weightSpace ℤ G A 1) ∧
      x = ∑ i, (x * u i) * v i := by
  constructor
  · intro i
    simpa [σ, TauCeti.ofAdd_one_mul_ofAdd_one] using
      SpinMuTwoWeightTwo.weight_mul A x (u i) hx (hu i)
  · calc
      x = x * (∑ i, u i * v i) := by rw [hunit, mul_one]
      _ = ∑ i, (x * u i) * v i := by simp only [Finset.mul_sum, mul_assoc]

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

set_option maxRecDepth 2048 in
/-- Every odd Spin coordinate is a finite sum of odd coordinates with
coefficients in the classified scalar coinvariant ring. -/
theorem spin_odd_coordinate_decomposition (x : SpinCoord M)
    (hx :
      letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
        SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
      letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
      x ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ) :
    ∃ (n : ℕ) (u v : Fin n → SpinCoord M),
      (∀ i, u i ∈
        (letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
          SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
        letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
          SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
            (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
        Comodule.weightSpace ℤ G (SpinCoord M) σ)) ∧
      (∀ i, v i ∈
        (letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
          SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
        letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
          SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
            (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
        Comodule.weightSpace ℤ G (SpinCoord M) σ)) ∧
      (∀ i, x * u i ∈ (scalarIdeal M).coinvariants) ∧
      x = ∑ i, (x * u i) * v i := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
  obtain ⟨n, u, v, hu, hv, hunit⟩ :=
    SpinMuTwoOddProductWitness.spin_exists_odd_product_sum M
  obtain ⟨heven, hdecomp⟩ :=
    odd_coordinate_decomposition (SpinCoord M) u v hu hv hunit x hx
  refine ⟨n, u, v, hu, hv, ?_, hdecomp⟩
  intro i
  exact (SpinMuTwoCoinvariantWeight.mem_coinvariants_iff_even M (x * u i)).2
    (heven i)

#print axioms CliffAuto.Representability.SpinMuTwoOddCoordinateDecomposition.odd_coordinate_decomposition
#print axioms CliffAuto.Representability.SpinMuTwoOddCoordinateDecomposition.spin_odd_coordinate_decomposition

end CliffAuto.Representability.SpinMuTwoOddCoordinateDecomposition
