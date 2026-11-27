import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat

/-!
# Balanced tensor normal forms for the scalar action

The finite odd-product witness moves even coefficients across the
tensor product over scalar coinvariants. These pure-tensor identities
are the reconstruction step for injectivity of the generic scalar canonical
map for every integral matrix form in `thm:short-exact-sequence`
(auto-tex L3594–L3614). They do not assert injectivity by themselves.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralBalancedTensorNormalForm

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdealQ M)
private noncomputable abbrev B := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- A tensor with an even right factor can move that factor to the left. -/
theorem even_tmul_eq (a b : SpinCoord M)
    (hb : b ∈ B M) :
    (a ⊗ₜ[B M] b) = (a * b) ⊗ₜ[B M] (1 : SpinCoord M) := by
  let c : B M := ⟨b, hb⟩
  have hc : algebraMap (B M) (SpinCoord M) c = b := rfl
  have h := TensorProduct.tmul_smul (R := B M) (R' := B M)
    c a (1 : SpinCoord M)
  rw [TensorProduct.smul_tmul'] at h
  simpa only [Algebra.smul_def, hc, mul_one, mul_comm] using h

set_option maxRecDepth 2048 in
/-- A tensor with an odd right factor is a finite sum whose left
coefficients absorb the even products with the odd witness. -/
theorem odd_tmul_eq_sum {n : ℕ} (u v : Fin n → SpinCoord M)
    (hu : ∀ i, u i ∈
      (letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
        SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
      letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
      Comodule.weightSpace ℤ G (SpinCoord M) σ))
    (hv : ∀ i, v i ∈
      (letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
        SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
      letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
      Comodule.weightSpace ℤ G (SpinCoord M) σ))
    (hunit : (∑ i, u i * v i) = 1)
    (a b : SpinCoord M)
    (hb :
      letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
        SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
      letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
      b ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ) :
    (a ⊗ₜ[B M] b) = ∑ i, (a * (b * u i)) ⊗ₜ[B M] v i := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  obtain ⟨heven, hdecomp⟩ :=
    SpinMuTwoOddCoordinateDecomposition.odd_coordinate_decomposition
      (SpinCoord M) u v hu hv hunit b hb
  calc
    a ⊗ₜ[B M] b = a ⊗ₜ[B M] (∑ i, (b * u i) * v i) :=
      congrArg (fun x : SpinCoord M => a ⊗ₜ[B M] x) hdecomp
    _ = ∑ i, a ⊗ₜ[B M] ((b * u i) * v i) := by rw [TensorProduct.tmul_sum]
    _ = ∑ i, (a * (b * u i)) ⊗ₜ[B M] v i := by
      apply Finset.sum_congr rfl
      intro i _
      let c : B M := ⟨b * u i,
        (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M (b * u i)).2
          (heven i)⟩
      have hc : algebraMap (B M) (SpinCoord M) c = b * u i := rfl
      have h := TensorProduct.tmul_smul (R := B M) (R' := B M) c a (v i)
      rw [TensorProduct.smul_tmul'] at h
      simpa only [Algebra.smul_def, hc, mul_comm] using h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBalancedTensorNormalForm.even_tmul_eq
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBalancedTensorNormalForm.odd_tmul_eq_sum

end CliffAuto.Representability.SpinMuTwoGeneralBalancedTensorNormalForm
