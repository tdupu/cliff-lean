import CliffAuto.Representability.SpinMuTwoGeneralNormalCoset
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Affine group object represented by scalar coinvariants

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
normal scalar fppf quotient of integral matrix-form Spin has an
affine representative. The group law on its represented sheaf
reflects through the fully faithful affine-site Yoneda embedding
to a group object in the opposite category of commutative
`ℤ`-algebras. This is the affine group-scheme/Hopf-coordinate
object for every integral matrix form. It does not address the big
fppf site, arbitrary finite-free forms, or the other clauses.
-/

open CategoryTheory Opposite CategoryTheory.Limits

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineGroup

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralNormalCoset

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev Coinvariants :=
  (scalarIdealQ M).coinvariants.toSubring

/-- The affine object whose coordinate ring is the classified scalar
coinvariant subring of generic Spin coordinates. -/
noncomputable def candidateAffineObject : (CommAlgCat ℤ)ᵒᵖ :=
  op (CommAlgCat.of ℤ (Coinvariants M))

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ

/-- The coinvariant candidate is the affine-site Yoneda sheaf of its
coordinate object. -/
theorem candidateSheaf_eq_uliftYoneda :
    candidateSheaf M = (J.uliftYoneda.{1}).obj (candidateAffineObject M) := by
  rfl

/-- The scalar coinvariant affine object carries the group law
represented by the normal fppf quotient. -/
noncomputable def candidateAffineGrpObj :
    GrpObj (candidateAffineObject M) := by
  let F := J.uliftYoneda.{1}
  letI : GrpObj (F.obj (candidateAffineObject M)) := by
    rw [← candidateSheaf_eq_uliftYoneda M]
    exact candidateSheafGrpObj M
  letI : PreservesFiniteProducts F :=
    ⟨fun _ => inferInstance⟩
  let hF : F.FullyFaithful := J.fullyFaithfulUliftYoneda.{1}
  exact @Functor.FullyFaithful.grpObj _ _ _ _ _ _ F
    (Functor.Monoidal.ofChosenFiniteProducts F) hF
    (candidateAffineObject M) inferInstance

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineGroup.candidateSheaf_eq_uliftYoneda
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineGroup.candidateAffineGrpObj

end CliffAuto.Representability.SpinMuTwoGeneralCandidateAffineGroup
