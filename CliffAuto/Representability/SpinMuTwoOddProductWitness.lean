import CliffAuto.Representability.SpinMuTwoOddProductEven

/-!
# A finite odd-product witness for the scalar μ₂ action

For the matrix-form route to `thm:short-exact-sequence` (auto-tex
L3594–L3614), the checked odd-product span theorem implies an explicit
finite family of odd coordinates whose paired products sum to one.
This is the algebraic witness needed for an inverse to the μ₂ Galois
map and for projectivity over the invariant ring.
-/

namespace CliffAuto.Representability.SpinMuTwoOddProductWitness

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoRoot
open SpinMuTwoScalarQuotientHopfIso SpinMuTwoScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable (A : Type*) [CommRing A] [Algebra ℤ A]
  [ComoduleAlgebra ℤ C A]

private noncomputable instance : Module ℤ A := Algebra.toModule
private noncomputable instance : Module ℤ C := Algebra.toModule

/-- An element of the odd-product ℤ-span can be written as a finite
sum of products of odd elements. Integer coefficients are absorbed in
the first factor. -/
theorem exists_odd_product_sum
    (hone : (1 : A) ∈ SpinMuTwoStrongGrading.oddProductSpan A) :
    ∃ (n : ℕ) (u v : Fin n → A),
      (∀ i, u i ∈ Comodule.weightSpace ℤ G A σ) ∧
      (∀ i, v i ∈ Comodule.weightSpace ℤ G A σ) ∧
      (∑ i, u i * v i) = 1 := by
  classical
  have hone' : (1 : A) ∈ Submodule.span ℤ
      {x : A | ∃ a b : A,
        a ∈ Comodule.weightSpace ℤ G A σ ∧
          b ∈ Comodule.weightSpace ℤ G A σ ∧ x = a * b} := hone
  obtain ⟨n, f, g, hsum⟩ :=
    (Submodule.mem_span_set' (R := ℤ)).mp hone'
  choose u v hu hv hprod using (fun i : Fin n => (g i).property)
  letI : SMul ℤ A :=
    (Algebra.toModule : Module ℤ A).toDistribMulAction.toDistribSMul.toSMul
  refine ⟨n, (fun i => f i • u i), v, ?_, hv, ?_⟩
  · intro i
    exact (Comodule.weightSpace ℤ G A σ).smul_mem (f i) (hu i)
  · have hsum' : (∑ i, f i • (u i * v i)) = (1 : A) := by
      simpa only [hprod] using hsum
    simpa only [smul_mul_assoc] using hsum'

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

set_option maxRecDepth 2048 in
/-- The chosen matrix-form Spin scalar action has an explicit finite
odd-product decomposition of one. -/
theorem spin_exists_odd_product_sum :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
    letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
    ∃ (n : ℕ) (u v : Fin n → SpinCoord M),
      (∀ i, u i ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ) ∧
      (∀ i, v i ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ) ∧
      (∑ i, u i * v i) = 1 := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
  exact exists_odd_product_sum (SpinCoord M)
    (SpinMuTwoOddProductUnit.spin_one_mem_oddProductSpan M)

#print axioms CliffAuto.Representability.SpinMuTwoOddProductWitness.exists_odd_product_sum
#print axioms CliffAuto.Representability.SpinMuTwoOddProductWitness.spin_exists_odd_product_sum

end CliffAuto.Representability.SpinMuTwoOddProductWitness
