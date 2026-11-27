import CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar
import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection

/-!
# Finite-free scalar triangle on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a chosen
basis and describing matrix transport the checked matrix-form scalar
map to the finite-free Spin group sheaf. The scalar inclusion composes
trivially with the represented candidate projection. The categorical
kernel, quotient property, basis independence, and the Orthogonal,
GSpin, and Picard clauses are separate obligations.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfScalarTriangle

open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoFiniteFreeBigFppfProjection SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The scalar inclusion into the finite-free Spin sheaf, expressed
through the chosen matrix-form comparison. -/
noncomputable def finiteFreeScalarBigFppfMap
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    chosenMuTwoBigFppfGroup ⟶ finiteFreeSpinBigFppfGroup b q M hM :=
  chosenScalarBigFppfMap M ≫
    (finiteFreeSpinChosenHopfBigFppfIso b q M hM).inv

/-- The scalar map composes trivially with the candidate projection. -/
theorem finiteFreeScalarBigFppfMap_comp_projection
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeScalarBigFppfMap b q M hM ≫
      finiteFreeCandidateBigFppfProjection b q M hM = 0 := by
  calc
    _ = chosenScalarBigFppfMap M ≫ candidateBigFppfProjection M := by
      simp [finiteFreeScalarBigFppfMap, finiteFreeCandidateBigFppfProjection,
        Category.assoc]
    _ = 0 := chosenScalarBigFppfMap_comp_projection M

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfScalarTriangle.finiteFreeScalarBigFppfMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfScalarTriangle.finiteFreeScalarBigFppfMap_comp_projection

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfScalarTriangle
