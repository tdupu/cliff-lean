import CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientHopfIso
import CliffAuto.Representability.SpinMuTwoChosenCoordIso

/-!
# Finite free scalar subgroup coordinates for arbitrary forms

The classified scalar subgroup of every `CFq M` has the displayed
rank-two finite free integral coordinates. This is a module input for
the finite locally free action relation, not quotient representability.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealQuotientIso SpinMuTwoChosenCoordIso SpinMuTwoRoot
open SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The classified scalar subgroup's coordinate algebra is the
displayed μ₂ group algebra as an `ℤ`-algebra. -/
noncomputable def scalarQuotientQAlgEquiv :
    MuTwoCoord ≃ₐ[ℤ]
      TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M) :=
  chosenAlgEquiv.trans
    ((CommHopfAlgCat.ofIso (scalarIdealQQuotientIso M)).toAlgEquiv.symm)

/-- The classified scalar coordinate quotient is a free `ℤ`-module. -/
theorem moduleFree_scalarQuotientQ :
    Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) := by
  letI : Module.Free ℤ MuTwoCoord := SpinMuTwoFiniteFlat.moduleFree_muTwoCoord
  letI algMod : Module ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) :=
    Algebra.toModule
  have h : Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) :=
    Module.Free.of_equiv (scalarQuotientQAlgEquiv M).toLinearEquiv
  have hmod : algMod = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ h

/-- The classified scalar coordinate quotient is a finite `ℤ`-module. -/
theorem moduleFinite_scalarQuotientQ :
    Module.Finite ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) := by
  letI : Module.Finite ℤ MuTwoCoord := SpinMuTwoFiniteFlat.moduleFinite_muTwoCoord
  letI algMod : Module ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) :=
    Algebra.toModule
  have h : Module.Finite ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) :=
    Module.Finite.equiv (scalarQuotientQAlgEquiv M).toLinearEquiv
  have hmod : algMod = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ h

/-- The classified scalar coordinate quotient is projective over `ℤ`. -/
theorem moduleProjective_scalarQuotientQ :
    Module.Projective ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) := by
  letI : Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) :=
    moduleFree_scalarQuotientQ M
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree.scalarQuotientQAlgEquiv
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree.moduleFree_scalarQuotientQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree.moduleFinite_scalarQuotientQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree.moduleProjective_scalarQuotientQ

end CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree
