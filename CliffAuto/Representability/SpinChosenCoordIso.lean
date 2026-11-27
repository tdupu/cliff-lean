import CliffAuto.Representability.SpinMuTwoChosenCoordIso

/-!
# Underlying coordinates of the chosen Spin Hopf presentation

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-spectrum presentation of matrix-form `Spin_Q` is isomorphic over
`Spec ℤ` to the represented Spin scheme. Reflecting the underlying
scheme isomorphism through fully faithful `Spec` compares its coordinate
algebra with the displayed `coordRing` presentation. Compatibility with
the Hopf structures and scalar inclusion is separate.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinChosenCoordIso

open SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev spinCoord : CommRingCat :=
  coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)

/-- The chosen Hopf-spectrum Spin scheme is isomorphic to the explicit
matrix-form Spin coordinate scheme. -/
noncomputable def chosenSpinSpecIso :
    Spec (CommRingCat.of (spinHopfObj M).unop) ≅ Spec (spinCoord M) := by
  let e := (Over.forget (Spec (CommRingCat.of ℤ))).mapIso
    ((Grp.forget (Over (Spec (CommRingCat.of ℤ)))).mapIso (spinHopfIso M))
  exact e

/-- The chosen Spin Hopf algebra's underlying coordinate ring is the
displayed matrix-form Spin coordinate ring. -/
noncomputable def chosenSpinRingIso :
    spinCoord M ≅ CommRingCat.of (spinHopfObj M).unop :=
  (Spec.fullyFaithful.preimageIso (chosenSpinSpecIso M)).unop

/-- The same comparison as a ring equivalence. -/
noncomputable def chosenSpinRingEquiv :
    spinCoord M ≃+* (spinHopfObj M).unop :=
  (chosenSpinRingIso M).commRingCatIsoToRingEquiv

/-- The coordinate comparison preserves the maps from `ℤ`, the initial
commutative ring. -/
noncomputable def chosenSpinAlgEquiv :
    spinCoord M ≃ₐ[ℤ] (spinHopfObj M).unop :=
  { chosenSpinRingEquiv M with
    commutes' := by
      intro z
      simp }

#print axioms CliffAuto.Representability.SpinChosenCoordIso.chosenSpinSpecIso
#print axioms CliffAuto.Representability.SpinChosenCoordIso.chosenSpinRingIso
#print axioms CliffAuto.Representability.SpinChosenCoordIso.chosenSpinRingEquiv
#print axioms CliffAuto.Representability.SpinChosenCoordIso.chosenSpinAlgEquiv

end CliffAuto.Representability.SpinChosenCoordIso
