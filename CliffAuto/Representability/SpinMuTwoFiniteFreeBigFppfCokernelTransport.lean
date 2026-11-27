import CliffAuto.Representability.SpinMuTwoGeneralBigFppfCokernel
import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfKernelTransport

/-!
# Finite-free scalar quotient on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form group-sheaf quotient universal property transports
through the checked chosen-basis Spin group-sheaf isomorphism.
This gives the quotient for any finite-free integral quadratic form
equipped with a basis and a describing matrix. Orthogonal and GSpin
comparisons and the Picard/point clause are separate obligations.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfCokernelTransport

open SpinMuTwoGeneralBigFppfCokernel
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoFiniteFreeBigFppfProjection
open SpinMuTwoFiniteFreeBigFppfScalarTriangle
open SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The chosen finite-free Spin projection is the categorical
cokernel of scalar μ₂ in big-fppf group sheaves. -/
noncomputable def finiteFreeScalarBigFppf_isCokernel
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    IsColimit (CokernelCofork.ofπ
      (finiteFreeCandidateBigFppfProjection b q M hM)
      (finiteFreeScalarBigFppfMap_comp_projection b q M hM)) := by
  let eSpin := finiteFreeSpinChosenHopfBigFppfIso b q M hM
  letI : Epi (finiteFreeCandidateBigFppfProjection b q M hM) :=
    finiteFreeCandidateBigFppfProjection_epi b q M hM
  apply CokernelCofork.IsColimit.ofπ'
  intro T f hf
  have hfOld : chosenScalarBigFppfMap M ≫ (eSpin.inv ≫ f) = 0 := by
    simpa only [finiteFreeScalarBigFppfMap, Category.assoc] using hf
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc'
    (chosenScalarBigFppf_isCokernel M) (eSpin.inv ≫ f) hfOld
  refine ⟨d, ?_⟩
  change candidateBigFppfProjection M ≫ d = eSpin.inv ≫ f at hd
  change (eSpin.hom ≫ candidateBigFppfProjection M) ≫ d = f
  rw [Category.assoc, hd, ← Category.assoc, eSpin.hom_inv_id, Category.id_comp]

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfCokernelTransport.finiteFreeScalarBigFppf_isCokernel

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfCokernelTransport
