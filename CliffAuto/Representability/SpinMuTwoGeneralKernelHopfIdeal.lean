import CliffAuto.Representability.SpinMuTwoGeneralOriginalHopfProjection
import CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient

/-!
# The scheme-theoretic kernel of the scalar coinvariant projection

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the first
step toward identifying the kernel of the represented quotient is to
compare its kernel Hopf ideal with the classified scalar subgroup ideal.
This comparison is over `ℤ`, without passing to a field.
-/

open CategoryTheory
open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralOriginalHopfProjection SpinMuTwoGeneralCandidateHopf
open SpinMuTwoGeneralCanonicalInjective

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev I := scalarIdealQ M
private noncomputable abbrev J :=
  TauCeti.CommHopfAlgCat.kernelHopfIdeal (candidateHopfToSpin M)

private noncomputable instance : SMul ℤ (H M) := Algebra.toSMul
private noncomputable instance : IsScalarTower ℤ ℤ (H M) :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

/-- The scalar subgroup lies in the scheme-theoretic kernel of the
coinvariant projection. -/
theorem kernelHopfIdeal_le_scalarIdealQ :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (candidateHopfToSpin M) ≤
      scalarIdealQ M := by
  apply (TauCeti.HopfIdeal.forall_hom_mem_coinvariants_iff
    (I := scalarIdealQ M) (candidateHopfToSpin M)).mp
  intro x
  exact x.property

/-- The comparison from the coordinate algebra of the actual kernel
to the coordinate algebra of the scalar subgroup. -/
noncomputable def kernelToScalarQuotient :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal (candidateHopfToSpin M)) ⟶
      TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M) :=
  TauCeti.CommHopfAlgCat.quotientMapOfLe (spinHopfObjQ M).unop
    (kernelHopfIdeal_le_scalarIdealQ M)

/-- The generic kernel-pair tensor equivalence specializes to the
candidate projection over the displayed coinvariant subalgebra. -/
noncomputable def candidateKernelPairTensorEquiv :
    (spinHopfObjQ M).unop ⊗[(scalarIdealQ M).coinvariants]
        (spinHopfObjQ M).unop ≃ₐ[(spinHopfObjQ M).unop]
      (spinHopfObjQ M).unop ⊗[ℤ]
        ((spinHopfObjQ M).unop ⧸
          (TauCeti.CommHopfAlgCat.kernelHopfIdeal
            (candidateHopfToSpin M)).toIdeal) := by
  exact TauCeti.CommHopfAlgCat.kernelPairTensorEquiv (candidateHopfToSpin M)

private theorem candidateKernelPairTensorEquiv_tmul (x y : H M) :
    candidateKernelPairTensorEquiv M (x ⊗ₜ[(I M).coinvariants] y) =
      (x ⊗ₜ[ℤ] (1 : H M ⧸ (J M).toIdeal)) *
        Algebra.TensorProduct.map (AlgHom.id ℤ (H M))
          (Ideal.Quotient.mkₐ ℤ (J M).toIdeal)
          (Coalgebra.comul (R := ℤ) y) := by
  exact TauCeti.CommHopfAlgCat.kernelPairTensorEquiv_tmul
    (candidateHopfToSpin M) x y

private noncomputable def kernelTensorMap :
    H M ⊗[ℤ] (H M ⧸ (J M).toIdeal) →ₐ[H M]
      H M ⊗[ℤ] (H M ⧸ (I M).toIdeal) where
  toRingHom := (Algebra.TensorProduct.map (AlgHom.id ℤ (H M))
    (kernelToScalarQuotient M).hom.toAlgHom).toRingHom
  commutes' x := by simp

private theorem kernelTensorMap_tmul (x : H M)
    (y : H M ⧸ (J M).toIdeal) :
    kernelTensorMap M (x ⊗ₜ[ℤ] y) =
      x ⊗ₜ[ℤ] (kernelToScalarQuotient M).hom y := by
  simp [kernelTensorMap]

/-- The scalar canonical map factors through the actual kernel-pair
comparison, then the map from the kernel coordinates to scalar μ₂
coordinates. This is the integral version of the forward implication
in Tau Ceti's field-only coinvariant kernel criterion. -/
theorem scalarCanonicalMap_factor :
    (I M).canonicalMap = (kernelTensorMap M).comp
      (candidateKernelPairTensorEquiv M).toAlgHom := by
  have hmap (t : H M ⊗[ℤ] H M) : kernelTensorMap M
      (Algebra.TensorProduct.map (AlgHom.id ℤ (H M))
        (Ideal.Quotient.mkₐ ℤ (J M).toIdeal) t) =
      Algebra.TensorProduct.map (AlgHom.id ℤ (H M))
        (Ideal.Quotient.mkₐ ℤ (I M).toIdeal) t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, kernelTensorMap_tmul]
      exact congrArg (a ⊗ₜ[ℤ] ·)
        (TauCeti.CommHopfAlgCat.quotientMapOfLe_mk (H M)
          (kernelHopfIdeal_le_scalarIdealQ M) b)
    | add a b ha hb => simp only [map_add, ha, hb]
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [TauCeti.HopfIdeal.canonicalMap_tmul, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply]
  rw [candidateKernelPairTensorEquiv_tmul M x y]
  rw [map_mul, kernelTensorMap_tmul, map_one, hmap]

/-- The scheme-theoretic kernel of the coinvariant projection is exactly
the classified scalar μ₂ subgroup. The reverse inclusion follows from
injectivity of the integral scalar canonical map, using the counit to
see that tensoring with Spin coordinates detects injectivity. -/
theorem kernelHopfIdeal_eq_scalarIdealQ : J M = I M := by
  have htensor : Function.Injective (kernelTensorMap M) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (candidateKernelPairTensorEquiv M).surjective a
    obtain ⟨b, rfl⟩ := (candidateKernelPairTensorEquiv M).surjective b
    exact congrArg (candidateKernelPairTensorEquiv M)
      (scalar_canonicalMap_injective M (by
        rw [scalarCanonicalMap_factor M]
        exact hab))
  have hinclude : Function.Injective
      (fun y : H M ⧸ (J M).toIdeal => (1 : H M) ⊗ₜ[ℤ] y) := by
    intro x y hxy
    have h := congrArg
      (fun t : H M ⊗[ℤ] (H M ⧸ (J M).toIdeal) =>
        TensorProduct.lid ℤ _
          (TensorProduct.map (Coalgebra.counit (R := ℤ) (A := H M))
            LinearMap.id t)) hxy
    simpa [TensorProduct.map_tmul, TensorProduct.lid_tmul,
      Bialgebra.counit_one, Algebra.smul_def] using h
  have hq : Function.Injective (kernelToScalarQuotient M).hom := by
    intro x y hxy
    apply hinclude
    apply htensor
    simpa only [kernelTensorMap_tmul] using
      congrArg (fun z => (1 : H M) ⊗ₜ[ℤ] z) hxy
  exact (TauCeti.CommHopfAlgCat.quotientMapOfLe_injective_iff
    (H M) (kernelHopfIdeal_le_scalarIdealQ M)).mp hq

#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal.kernelHopfIdeal_le_scalarIdealQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal.kernelToScalarQuotient
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal.candidateKernelPairTensorEquiv
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal.scalarCanonicalMap_factor
#print axioms CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal.kernelHopfIdeal_eq_scalarIdealQ

end CliffAuto.Representability.SpinMuTwoGeneralKernelHopfIdeal
