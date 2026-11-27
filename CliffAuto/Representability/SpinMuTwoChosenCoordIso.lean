import CliffAuto.Representability.SpinMuTwoChosenFiniteFlat

/-!
# Underlying coordinates of the chosen μ₂ Hopf presentation

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
abstract Hopf-spectrum presentation of the scalar group is isomorphic
over `Spec ℤ` to the explicit relative μ₂ scheme. Taking underlying
schemes and reflecting the isomorphism through fully faithful `Spec`
identifies the chosen Hopf algebra's **underlying commutative ring** with
`ℤ[Multiplicative (ZMod 2)]`. Compatibility with the Hopf structures is a
separate obligation.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoChosenCoordIso

open SpinMuTwoHopfPresentation SpinMuTwoRelative SpinMuTwoRoot

/-- The chosen Hopf spectrum and explicit μ₂ spectrum are isomorphic as
underlying schemes. -/
noncomputable def chosenSpecIso :
    Spec (CommRingCat.of muTwoHopfObj.unop) ≅
      Spec (CommRingCat.of MuTwoCoord) := by
  let e := (Over.forget (Spec (CommRingCat.of ℤ))).mapIso
    ((Grp.forget (Over (Spec (CommRingCat.of ℤ)))).mapIso muTwoHopfIso)
  exact e

/-- The chosen μ₂ Hopf algebra has the displayed group algebra as its
underlying commutative ring. -/
noncomputable def chosenRingIso :
    CommRingCat.of MuTwoCoord ≅ CommRingCat.of muTwoHopfObj.unop :=
  (Spec.fullyFaithful.preimageIso chosenSpecIso).unop

/-- The same comparison as a ring equivalence. -/
noncomputable def chosenRingEquiv :
    MuTwoCoord ≃+* muTwoHopfObj.unop :=
  chosenRingIso.commRingCatIsoToRingEquiv

/-- Over the initial ring `ℤ`, the ring equivalence automatically
preserves the coordinate algebras' scalar maps. -/
noncomputable def chosenAlgEquiv :
    MuTwoCoord ≃ₐ[ℤ] muTwoHopfObj.unop :=
  { chosenRingEquiv with
    commutes' := by
      intro z
      simp }

#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordIso.chosenSpecIso
#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordIso.chosenRingIso
#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordIso.chosenRingEquiv
#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordIso.chosenAlgEquiv

end CliffAuto.Representability.SpinMuTwoChosenCoordIso
