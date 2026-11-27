import CliffAuto.Representability.SpinMuTwoGeneralCandidateHopf
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType

/-!
# Finite-type group scheme for the integral matrix-form scalar quotient

The quotient-induced Hopf algebra gives an affine group scheme over `Spec ℤ`.
Its coordinate algebra is of finite type. These statements concern the
integral matrix-form scalar quotient on the affine fppf site; they do not
identify the group-scheme quotient on the big fppf site.
-/

open CategoryTheory Opposite AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateHopf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev Coinvariants :=
  (scalarIdealQ M).coinvariants.toSubring

/-- The affine group scheme associated to the quotient-induced Hopf algebra. -/
noncomputable def candidateGroupScheme :
    TauCeti.AffineGroupSchemeCat (CommRingCat.of ℤ) :=
  (TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat
    (CommRingCat.of ℤ)).functor.obj (op (candidateHopfObj M))

/-- The candidate's Hopf coordinate algebra is finitely generated over `ℤ`. -/
theorem candidateHopfFiniteType :
    Algebra.FiniteType ℤ (candidateHopfObj M) := by
  change Algebra.FiniteType ℤ (Coinvariants M)
  exact SpinMuTwoGeneralCoinvariantPresentation.finiteType_coinvariantsQ M

/-- Its Hopf spectrum has a locally finite-type structural morphism. -/
theorem candidateHopfSpecFiniteType :
    LocallyOfFiniteType
      (((AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj
        (op (candidateHopfObj M))).X.hom) :=
  (TauCeti.algebraFiniteType_iff_locallyOfFiniteType_hopfSpec
    ℤ (candidateHopfObj M)).mp (candidateHopfFiniteType M)

/-- The packaged affine group scheme itself is of finite type over `Spec ℤ`. -/
theorem candidateGroupSchemeFiniteType :
    TauCeti.finiteTypeAffineGroupSchemeProperty (CommRingCat.of ℤ)
      (candidateGroupScheme M) := by
  change ((TauCeti.finiteTypeAffineGroupSchemeProperty (CommRingCat.of ℤ)).inverseImage
    (TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of ℤ)).functor) (op (candidateHopfObj M))
  rw [TauCeti.finiteTypeAffineGroupSchemeProperty_inverseImage]
  change Algebra.FiniteType ℤ (candidateHopfObj M)
  exact candidateHopfFiniteType M

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme.candidateGroupScheme
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme.candidateHopfFiniteType
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme.candidateHopfSpecFiniteType
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme.candidateGroupSchemeFiniteType

end CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupScheme
