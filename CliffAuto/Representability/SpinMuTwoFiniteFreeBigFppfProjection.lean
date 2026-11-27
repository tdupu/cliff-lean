import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup
import CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso
import CliffAuto.Representability.SpinMuTwoFiniteFreeGroupYoneda

/-!
# The finite-free scalar quotient projection on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a chosen basis
identifies the Spin functor of a finite-free integral quadratic form with
the matrix-model group scheme on all test schemes; see
`finiteFreeSpinGroupYonedaIso`. Its universe-lifted big-fppf group sheaf
therefore inherits the checked epimorphic projection to the represented
scalar coinvariant candidate. This does not identify the scalar kernel
or prove the full quotient, Orthogonal, GSpin, and Picard clauses.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection

open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralChosenGroupIso SpinMuTwoGeneralFunctor
open SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- Big-fppf Spin group sheaf of a finite-free form, presented by a
chosen integral matrix. The representing comparison is
`finiteFreeSpinGroupYonedaIso`. -/
noncomputable def finiteFreeSpinBigFppfGroup
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (_hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  bigFppfYonedaGroup.obj (spinGrpQ M)

/-- The chosen Hopf Spin and finite-free Spin models agree as
big-fppf group sheaves. -/
noncomputable def finiteFreeSpinChosenHopfBigFppfIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinBigFppfGroup b q M hM ≅ spinBigFppfGroup M :=
  bigFppfYonedaGroup.mapIso (chosenHopfToSpinGrpQIso M).symm

/-- Projection of finite-free Spin onto the represented scalar
coinvariant group sheaf on the big fppf site. -/
noncomputable def finiteFreeCandidateBigFppfProjection
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinBigFppfGroup b q M hM ⟶ candidateBigFppfGroup M :=
  (finiteFreeSpinChosenHopfBigFppfIso b q M hM).hom ≫
    candidateBigFppfProjection M

/-- The finite-free big-fppf scalar quotient projection is epi. -/
theorem finiteFreeCandidateBigFppfProjection_epi
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Epi (finiteFreeCandidateBigFppfProjection b q M hM) := by
  unfold finiteFreeCandidateBigFppfProjection
  letI : Epi (candidateBigFppfProjection M) := candidateBigFppfProjection_epi M
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection.finiteFreeSpinBigFppfGroup
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection.finiteFreeSpinChosenHopfBigFppfIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection.finiteFreeCandidateBigFppfProjection
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection.finiteFreeCandidateBigFppfProjection_epi

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection
