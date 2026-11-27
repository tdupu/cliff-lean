import CliffAuto.Representability.SpinMuTwoComoduleTransport
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra

/-!
# The Galois map under a Hopf-coordinate change

For the scalar μ₂ quotient in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the classified and displayed coefficient Hopf
algebras are isomorphic. This module proves that changing coefficients
along a bialgebra equivalence preserves the Galois map and its
surjectivity. It does not assert injectivity or quotient representability.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGaloisTransport

open TauCeti SpinMuTwoComoduleTransport

variable {R C D A B : Type*}
  [CommRing R] [CommRing C] [Bialgebra R C]
  [CommRing D] [Bialgebra R D]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R C A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- A base algebra acting by coinvariants remains invariant after
changing the coefficient bialgebra. -/
theorem coinvariant_after_corestrict (e : C ≃ₐc[R] D)
    (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R C A)
    (b : B) :
    letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
    algebraMap B A b ∈ ComoduleAlgebra.coinvariants R D A := by
  letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
  rw [ComoduleAlgebra.mem_coinvariants]
  change TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      e.toBialgHom.toCoalgHom.toLinearMap
        (Comodule.coact (R := R) (C := C) (algebraMap B A b)) = _
  rw [(ComoduleAlgebra.mem_coinvariants).mp (hB b)]
  change (algebraMap B A b) ⊗ₜ[R] e (1 : C) = _
  rw [map_one]

/-- On every balanced tensor, the transported Galois map is the
original Galois map followed by the coefficient equivalence. -/
theorem galoisMap_corestrict_apply (e : C ≃ₐc[R] D)
    (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R C A)
    (t : A ⊗[B] A) :
    letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
    ComoduleAlgebra.galoisMap (B := B) (coinvariant_after_corestrict e hB) t =
      Algebra.TensorProduct.map (AlgHom.id R A) e.toAlgEquiv.toAlgHom
        (ComoduleAlgebra.galoisMap (B := B) hB t) := by
  letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      rw [ComoduleAlgebra.galoisMap_tmul, ComoduleAlgebra.galoisMap_tmul]
      change (a ⊗ₜ[R] (1 : D)) *
          (Algebra.TensorProduct.map (AlgHom.id R A) e.toAlgEquiv.toAlgHom)
            (Comodule.coact (R := R) (C := C) b) = _
      rw [map_mul]
      simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- A surjective Galois map stays surjective after a Hopf-coordinate
equivalence on its coefficient factor. -/
theorem galoisMap_corestrict_surjective (e : C ≃ₐc[R] D)
    (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R C A)
    (hsurj : Function.Surjective (ComoduleAlgebra.galoisMap (B := B) hB)) :
    letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
    Function.Surjective
      (ComoduleAlgebra.galoisMap (B := B) (coinvariant_after_corestrict e hB)) := by
  letI : ComoduleAlgebra R D A := corestrictComoduleAlgebra e.toBialgHom
  have hmap : Function.Surjective
      (Algebra.TensorProduct.map (AlgHom.id R A) e.toAlgEquiv.toAlgHom) :=
    TensorProduct.map_surjective
      (g := (AlgHom.id R A).toLinearMap)
      (g' := e.toAlgEquiv.toAlgHom.toLinearMap)
      Function.surjective_id e.surjective
  intro y
  obtain ⟨x, hx⟩ := hmap y
  obtain ⟨t, ht⟩ := hsurj x
  refine ⟨t, ?_⟩
  rw [galoisMap_corestrict_apply e hB, ht, hx]

#print axioms CliffAuto.Representability.SpinMuTwoGaloisTransport.coinvariant_after_corestrict
#print axioms CliffAuto.Representability.SpinMuTwoGaloisTransport.galoisMap_corestrict_apply
#print axioms CliffAuto.Representability.SpinMuTwoGaloisTransport.galoisMap_corestrict_surjective

end CliffAuto.Representability.SpinMuTwoGaloisTransport
