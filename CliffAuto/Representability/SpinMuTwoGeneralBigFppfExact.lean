import CliffAuto.Representability.SpinMuTwoGeneralBigFppfGroupEffectiveEpi

/-!
# Matrix-form scalar sequence on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this assembles
the zero triangle, categorical μ₂ kernel, and epimorphic projection
for the represented group sheaves attached to an integral matrix form.
It does not identify the candidate with the sheafification of the
group-valued coset functor, or remove the chosen matrix presentation.
-/

open CategoryTheory CategoryTheory.Limits

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfExact

open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralBigFppfKernel

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The matrix-form scalar sequence has zero composite, μ₂ as its
categorical kernel, and an epimorphic quotient map in group sheaves
on the big fppf site. This is the exact-sequence clause of
`thm:short-exact-sequence` (auto-tex L3594–L3614) in the chosen
matrix presentation. -/
theorem scalarSequence_bigFppf_exact :
    (chosenScalarBigFppfMap M ≫ candidateBigFppfProjection M = 0) ∧
      (∃ e : chosenMuTwoBigFppfGroup ≅
          kernel (candidateBigFppfProjection M),
        e.hom ≫ kernel.ι (candidateBigFppfProjection M) =
          chosenScalarBigFppfMap M) ∧
      Epi (candidateBigFppfProjection M) := by
  refine ⟨chosenScalarBigFppfMap_comp_projection M, ?_,
    candidateBigFppfProjection_epi M⟩
  exact ⟨scalarKernelBigFppfIso M,
    scalarKernelBigFppfIso_hom_comp_ι M⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfExact.scalarSequence_bigFppf_exact

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfExact
