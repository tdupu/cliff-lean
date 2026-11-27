import CliffAuto.Representability.SpinMuTwoGeneralBalancedTensorNormalForm
import CliffAuto.Representability.SpinMuTwoGeneralOddProductWitness
import CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective
import CliffAuto.Representability.SpinMuTwoGaloisTransport

/-!
# Injectivity route for the scalar μ₂ canonical map

For every integral matrix form in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the finite odd-product witness and balanced tensor
normal forms supply the reconstruction formula for the canonical map.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev A := (spinHopfObjQ M).unop
private noncomputable abbrev B := (scalarIdealQ M).coinvariants.toSubring
private noncomputable abbrev H := (scalarIdealQ M).coinvariants
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (A M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (A M) := Algebra.toModule
private noncomputable instance : Module ℤ (C) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The subalgebra and underlying-subring descriptions of the
coinvariants give the same balanced tensor product. -/
theorem tensorBase_eq :
    (A M ⊗[B M] A M) = (A M ⊗[H M] A M) := rfl

private theorem old_coinvariant_mem (b : H M) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
      SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
    algebraMap (H M) (A M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (A M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  rw [SpinMuTwoGeneralQuotientComoduleAlgebra.scalar_coinvariantsQ_eq]
  exact b.property

private theorem standard_coinvariant_mem (b : H M) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
      SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
    letI : ComoduleAlgebra ℤ C (A M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
    algebraMap (H M) (A M) b ∈
      ComoduleAlgebra.coinvariants ℤ C (A M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  exact SpinMuTwoGaloisTransport.coinvariant_after_corestrict
    (R := ℤ) (C := ScalarCoord M) (D := C)
    (A := A M) (B := H M)
    (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M))
    (old_coinvariant_mem M) b

private noncomputable def coeff (g : G) :
    (A M ⊗[ℤ] C) →ₗ[ℤ] A M :=
  LinearMap.tensorComponent (R := ℤ) (M := A M)
    (Comodule.monoidCoeff ℤ G g)

private noncomputable def β : (A M ⊗[H M] A M) →ₐ[A M]
    (A M ⊗[ℤ] C) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (A M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  exact ComoduleAlgebra.galoisMap (B := H M)
    (standard_coinvariant_mem M)

private theorem coeff_galois_tmul (g : G) (a b : A M) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
      SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
    letI : ComoduleAlgebra ℤ C (A M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
    coeff M g (ComoduleAlgebra.galoisMap (B := H M)
      (standard_coinvariant_mem M) (a ⊗ₜ[H M] b)) =
      a * Comodule.weightProj ℤ G (A M) g b := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (A M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  rw [ComoduleAlgebra.galoisMap_tmul]
  rw [SpinMuTwoWeightTwo.galoisTerm_two_weight (A M) a b]
  rcases (show g = 1 ∨ g = σ by revert g; decide) with rfl | rfl
  · simp [coeff, Comodule.monoidCoeff_apply, MonoidAlgebra.one_def,
      TauCeti.one_ne_ofAdd_one]
    letI : MulAction ℤ (A M) :=
      (inferInstance : Module ℤ (A M)).toDistribMulAction.toMulAction
    simp only [Module.zero_smul, one_smul, add_zero]
  · simp [coeff, Comodule.monoidCoeff_apply, MonoidAlgebra.one_def,
      σ, TauCeti.one_ne_ofAdd_one]
    letI : MulAction ℤ (A M) :=
      (inferInstance : Module ℤ (A M)).toDistribMulAction.toMulAction
    simp only [Module.zero_smul, one_smul, zero_add]

private theorem coeff_β_tmul (g : G) (a b : A M) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
      SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
    letI : ComoduleAlgebra ℤ C (A M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
    coeff M g (β M (a ⊗ₜ[H M] b)) =
      a * Comodule.weightProj ℤ G (A M) g b := by
  exact coeff_galois_tmul M g a b

set_option maxRecDepth 2048 in
private theorem reconstruct_given {n : ℕ} (u v : Fin n → A M)
    (hu :
      letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
        SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
      letI : ComoduleAlgebra ℤ C (A M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
      ∀ i, u i ∈ Comodule.weightSpace ℤ G (A M) σ)
    (hv :
      letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
        SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
      letI : ComoduleAlgebra ℤ C (A M) :=
        SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
          (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
      ∀ i, v i ∈ Comodule.weightSpace ℤ G (A M) σ)
    (hunit : (∑ i, u i * v i) = 1)
    (t : A M ⊗[H M] A M) :
    t = (coeff M 1 (β M t)) ⊗ₜ[H M] (1 : A M) +
      ∑ i, (coeff M σ (β M t) * u i) ⊗ₜ[H M] v i := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (A M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  let R : (A M ⊗[ℤ] C) → (A M ⊗[H M] A M) :=
    fun z => (coeff M 1 z) ⊗ₜ[H M] (1 : A M) +
      ∑ i, (coeff M σ z * u i) ⊗ₜ[H M] v i
  have hRadd (z w : A M ⊗[ℤ] C) : R (z + w) = R z + R w := by
    simp only [R, map_add, add_mul, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
    abel
  change t = R (β M t)
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      change (a ⊗ₜ[H M] b) =
        (coeff M 1 (β M (a ⊗ₜ[H M] b))) ⊗ₜ[H M] (1 : A M) +
          ∑ i, (coeff M σ (β M (a ⊗ₜ[H M] b)) * u i) ⊗ₜ[H M] v i
      rw [coeff_β_tmul M 1 a b, coeff_β_tmul M σ a b]
      have heven : Comodule.weightProj ℤ G (A M) 1 b ∈ B M :=
        (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M _).2
          (Comodule.weightProj_mem_weightSpace 1 b)
      have hodd : Comodule.weightProj ℤ G (A M) σ b ∈
          Comodule.weightSpace ℤ G (A M) σ :=
        Comodule.weightProj_mem_weightSpace σ b
      have he := SpinMuTwoGeneralBalancedTensorNormalForm.even_tmul_eq
        M a (Comodule.weightProj ℤ G (A M) 1 b) heven
      have ho := SpinMuTwoGeneralBalancedTensorNormalForm.odd_tmul_eq_sum
        M u v hu hv hunit a (Comodule.weightProj ℤ G (A M) σ b) hodd
      change (a ⊗ₜ[H M] (Comodule.weightProj ℤ G (A M) 1 b)) =
        (a * Comodule.weightProj ℤ G (A M) 1 b) ⊗ₜ[H M] (1 : A M) at he
      change (a ⊗ₜ[H M] (Comodule.weightProj ℤ G (A M) σ b)) =
        ∑ i, (a * (Comodule.weightProj ℤ G (A M) σ b * u i)) ⊗ₜ[H M] v i at ho
      calc
        a ⊗ₜ[H M] b = a ⊗ₜ[H M]
            (Comodule.weightProj ℤ G (A M) 1 b +
              Comodule.weightProj ℤ G (A M) σ b) := by
                rw [SpinMuTwoWeightTwo.even_add_odd (A M) b]
        _ = a ⊗ₜ[H M] (Comodule.weightProj ℤ G (A M) 1 b) +
            a ⊗ₜ[H M] (Comodule.weightProj ℤ G (A M) σ b) := by
              rw [TensorProduct.tmul_add]
        _ = _ := by
              rw [he, ho]
              simp only [mul_assoc]
  | add x y hx hy =>
      calc
        x + y = R (β M x) + R (β M y) := congrArg₂ (· + ·) hx hy
        _ = R (β M (x + y)) := by rw [map_add, hRadd]

/-- The displayed μ₂ Galois map has a left inverse reconstructed from
its two character coefficients and a finite odd-product witness. -/
theorem standard_galoisMap_injective : Function.Injective (β M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (A M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  obtain ⟨n, u, v, hu, hv, hunit⟩ :=
    SpinMuTwoGeneralOddProductWitness.spin_exists_odd_product_sumQ M
  intro x y hxy
  have hx := reconstruct_given M u v hu hv hunit x
  have hy := reconstruct_given M u v hu hv hunit y
  calc
    x = (coeff M 1 (β M x)) ⊗ₜ[H M] (1 : A M) +
        ∑ i, (coeff M σ (β M x) * u i) ⊗ₜ[H M] v i := hx
    _ = (coeff M 1 (β M y)) ⊗ₜ[H M] (1 : A M) +
        ∑ i, (coeff M σ (β M y) * u i) ⊗ₜ[H M] v i := by rw [hxy]
    _ = y := hy.symm

set_option maxRecDepth 2048

/-- For every integral matrix-form Spin presentation, the Hopf-ideal
canonical map for the scalar μ₂ quotient is injective. This is the
injectivity half of the algebraic torsor criterion; it does not assert
affine quotient representability or fppf exactness. -/
theorem scalar_canonicalMap_injective :
    Function.Injective (scalarIdealQ M).canonicalMap := by
  letI : SMul ℤ (A M) := Algebra.toSMul
  letI : IsScalarTower ℤ ℤ (A M) :=
    IsScalarTower.of_algebraMap_eq' (by rfl)
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (A M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  let e : ScalarCoord M ≃ₐc[ℤ] C :=
    CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)
  have hcompat (t : A M ⊗[H M] A M) :
      β M t =
        (Algebra.TensorProduct.map (AlgHom.id ℤ (A M))
          e.toAlgEquiv.toAlgHom) ((scalarIdealQ M).canonicalMap t) := by
    have h := SpinMuTwoGaloisTransport.galoisMap_corestrict_apply
      (R := ℤ) (C := ScalarCoord M) (D := C)
      (A := A M) (B := H M) e (old_coinvariant_mem M) t
    change β M t =
      (Algebra.TensorProduct.map (AlgHom.id ℤ (A M))
        e.toAlgEquiv.toAlgHom)
        (ComoduleAlgebra.galoisMap (B := H M)
          (old_coinvariant_mem M) t) at h
    rw [SpinMuTwoGeneralGaloisSurjective.scalar_galoisMapQ_eq_canonicalMap M] at h
    exact h
  intro x y hxy
  apply standard_galoisMap_injective M
  rw [hcompat x, hcompat y, hxy]

/-- The scalar Hopf-ideal canonical map is bijective for every integral
matrix-form Spin presentation. -/
theorem scalar_canonicalMap_bijective :
    Function.Bijective (scalarIdealQ M).canonicalMap :=
  ⟨scalar_canonicalMap_injective M,
    TauCeti.HopfIdeal.canonicalMap_surjective (scalarIdealQ M)⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.tensorBase_eq
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.coeff_β_tmul
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.reconstruct_given
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.standard_galoisMap_injective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.scalar_canonicalMap_injective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective.scalar_canonicalMap_bijective

end CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective
