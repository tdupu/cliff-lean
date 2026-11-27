import CliffAuto.Representability.SpinMuTwoStandardGroupIso

/-!
# The chosen and displayed integral μ₂ Hopf algebras

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen Hopf
presentation of the manuscript's scalar group scheme is identified with
the displayed integral group algebra as a Hopf algebra, by reflecting
the checked relative group-scheme isomorphism through the fully
faithful Hopf-spectrum functor.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoChosenHopfIso

open SpinMuTwoRoot SpinMuTwoHopfPresentation SpinMuTwoStandardGroupIso

/-- The chosen scalar Hopf presentation and the standard displayed μ₂
Hopf algebra are isomorphic in the opposite coordinate category. -/
noncomputable def chosenToDisplayedHopfOp :
    muTwoHopfObj ≅ op (CommHopfAlgCat.of ℤ MuTwoCoord) :=
  (hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimageIso
    (muTwoHopfIso ≪≫ relativeGroupIso)

/-- The displayed integral μ₂ group algebra is isomorphic to the chosen
scalar Hopf-coordinate presentation. -/
noncomputable def displayedToChosenHopfIso :
    CommHopfAlgCat.of ℤ MuTwoCoord ≅ muTwoHopfObj.unop :=
  chosenToDisplayedHopfOp.unop

#print axioms CliffAuto.Representability.SpinMuTwoChosenHopfIso.chosenToDisplayedHopfOp
#print axioms CliffAuto.Representability.SpinMuTwoChosenHopfIso.displayedToChosenHopfIso

end CliffAuto.Representability.SpinMuTwoChosenHopfIso
