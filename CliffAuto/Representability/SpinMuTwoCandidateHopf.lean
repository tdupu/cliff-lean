import CliffAuto.Representability.SpinMuTwoCandidateAffineGroup
import Mathlib.Algebra.Category.CommHopfAlgCat

/-!
# Hopf coordinates for the chosen matrix-form scalar quotient

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
affine group object previously reflected from the normal fppf
quotient determines a commutative Hopf `ℤ`-algebra on the
classified scalar coinvariant coordinate ring. This is an
existence/transport construction for chosen matrix-form `Q`;
explicit comultiplication and compatibility with the displayed
Spin coordinate maps are separate obligations.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoCandidateHopf

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateAffineGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev Coinvariants :=
  (scalarIdeal M).coinvariants.toSubring

/-- The transported normal quotient group law yields a Hopf algebra
with the classified scalar coinvariant ring as carrier. -/
noncomputable def candidateHopfObj : CommHopfAlgCat ℤ := by
  letI : GrpObj (candidateAffineObject M) := candidateAffineGrpObj M
  exact (commHopfAlgCatEquivCogrpCommAlgCat ℤ).inverse.obj
    (op (Grp.mk (candidateAffineObject M)))

/-- The Hopf coordinate algebra has the intended underlying
`ℤ`-algebra of scalar coinvariants. -/
noncomputable def candidateHopfAlgEquiv :
    candidateHopfObj M ≃ₐ[ℤ] Coinvariants M :=
  AlgEquiv.refl

#print axioms CliffAuto.Representability.SpinMuTwoCandidateHopf.candidateHopfObj
#print axioms CliffAuto.Representability.SpinMuTwoCandidateHopf.candidateHopfAlgEquiv

end CliffAuto.Representability.SpinMuTwoCandidateHopf
