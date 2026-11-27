import CliffAuto.Representability.SpinMuTwoChosenCoordIso
import CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso

/-!
# Finite free coordinates of the classified scalar subgroup

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the classified scalar Hopf quotient
has the displayed finite free rank-two integral coordinates as an
underlying algebra. This is a module input for the finite locally
free scalar action relation, not its affine quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoScalarQuotientFree

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealQuotientIso SpinMuTwoChosenCoordIso SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The classified scalar subgroup's coordinate algebra is the
displayed integral group algebra as an `ℤ`-algebra. -/
noncomputable def scalarQuotientAlgEquiv :
    MuTwoCoord ≃ₐ[ℤ]
      TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M) :=
  chosenAlgEquiv.trans
    ((CommHopfAlgCat.ofIso (scalarIdealQuotientIso M)).toAlgEquiv.symm)

/-- The classified scalar coordinate quotient is a free `ℤ`-module. -/
theorem moduleFree_scalarQuotient :
    Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) := by
  letI : Module.Free ℤ MuTwoCoord := SpinMuTwoFiniteFlat.moduleFree_muTwoCoord
  letI algMod : Module ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) :=
    Algebra.toModule
  have h : Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) :=
    Module.Free.of_equiv (scalarQuotientAlgEquiv M).toLinearEquiv
  have hmod : algMod = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ h

/-- The classified scalar coordinate quotient is a finite `ℤ`-module. -/
theorem moduleFinite_scalarQuotient :
    Module.Finite ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) := by
  letI : Module.Finite ℤ MuTwoCoord := SpinMuTwoFiniteFlat.moduleFinite_muTwoCoord
  letI algMod : Module ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) :=
    Algebra.toModule
  have h : Module.Finite ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) :=
    Module.Finite.equiv (scalarQuotientAlgEquiv M).toLinearEquiv
  have hmod : algMod = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ h

/-- The classified scalar coordinate quotient is projective over `ℤ`. -/
theorem moduleProjective_scalarQuotient :
    Module.Projective ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) := by
  letI : Module.Free ℤ
      (TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) :=
    moduleFree_scalarQuotient M
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoScalarQuotientFree.scalarQuotientAlgEquiv
#print axioms CliffAuto.Representability.SpinMuTwoScalarQuotientFree.moduleFree_scalarQuotient
#print axioms CliffAuto.Representability.SpinMuTwoScalarQuotientFree.moduleFinite_scalarQuotient
#print axioms CliffAuto.Representability.SpinMuTwoScalarQuotientFree.moduleProjective_scalarQuotient

end CliffAuto.Representability.SpinMuTwoScalarQuotientFree
