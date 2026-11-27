import CliffAuto.Representability.SpinMuTwoChosenHopfIso
import CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso

/-!
# The classified scalar quotient has the displayed μ₂ Hopf structure

For the matrix-form route to `thm:short-exact-sequence` (auto-tex
L3594–L3614), the classified scalar Hopf ideal's coordinate quotient is
identified with the displayed integral group algebra as a Hopf algebra.
This is the coefficient comparison needed to transport the two-weight
comodule formulas to the actual scalar action on Spin coordinates.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoScalarQuotientHopfIso

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealQuotientIso SpinMuTwoChosenHopfIso SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The coordinate quotient of the classified scalar subgroup is the
standard integral μ₂ group algebra in the category of Hopf algebras. -/
noncomputable def scalarQuotientDisplayedHopfIso :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M) ≅
      CommHopfAlgCat.of ℤ MuTwoCoord :=
  scalarIdealQuotientIso M ≪≫ displayedToChosenHopfIso.symm

#print axioms CliffAuto.Representability.SpinMuTwoScalarQuotientHopfIso.scalarQuotientDisplayedHopfIso

end CliffAuto.Representability.SpinMuTwoScalarQuotientHopfIso
