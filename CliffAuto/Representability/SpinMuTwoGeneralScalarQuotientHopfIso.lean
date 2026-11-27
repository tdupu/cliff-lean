import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso
import CliffAuto.Representability.SpinMuTwoChosenHopfIso

/-!
# Displayed μ₂ Hopf coordinates for arbitrary integral matrix forms

The coordinate quotient by the classified scalar subgroup ideal of
`CFq M` Spin is the standard integral μ₂ group algebra as a Hopf
algebra. This is a coefficient comparison for the scalar action; it
is not the group quotient `Spin/μ₂`.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientHopfIso

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealQuotientIso SpinMuTwoChosenHopfIso
open SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The classified scalar subgroup's coordinate Hopf algebra is the
displayed μ₂ group algebra for every integral matrix form. -/
noncomputable def scalarQuotientQDisplayedHopfIso :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M) ≅
      CommHopfAlgCat.of ℤ MuTwoCoord :=
  scalarIdealQQuotientIso M ≪≫ displayedToChosenHopfIso.symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientHopfIso.scalarQuotientQDisplayedHopfIso

end CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientHopfIso
