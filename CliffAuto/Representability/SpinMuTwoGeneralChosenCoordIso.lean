import CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation
import CliffAuto.Representability.SpinMuTwoChosenCoordIso

/-!
# Chosen and displayed Spin coordinates for arbitrary integral forms

For each `CFq M`, the chosen Hopf-spectrum Spin scheme is isomorphic
as an underlying affine scheme to its explicit polynomial-coordinate
presentation. This yields a coordinate algebra equivalence; Hopf
compatibility and the scalar map are separate comparisons.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso

open SpinMuTwoGeneralHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev spinCoordQ : CommRingCat :=
  coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)

/-- The chosen Hopf-spectrum Spin scheme is isomorphic to the
displayed `CFq M` Spin coordinate scheme. -/
noncomputable def chosenSpinSpecIsoQ :
    Spec (CommRingCat.of (spinHopfObjQ M).unop) ≅ Spec (spinCoordQ M) := by
  let e := (Over.forget (Spec (CommRingCat.of ℤ))).mapIso
    ((Grp.forget (Over (Spec (CommRingCat.of ℤ)))).mapIso (spinHopfIsoQ M))
  exact e

/-- The chosen Hopf algebra and explicit Spin coordinates have
isomorphic underlying commutative rings. -/
noncomputable def chosenSpinRingIsoQ :
    spinCoordQ M ≅ CommRingCat.of (spinHopfObjQ M).unop :=
  (Spec.fullyFaithful.preimageIso (chosenSpinSpecIsoQ M)).unop

/-- The same comparison as a ring equivalence. -/
noncomputable def chosenSpinRingEquivQ :
    spinCoordQ M ≃+* (spinHopfObjQ M).unop :=
  (chosenSpinRingIsoQ M).commRingCatIsoToRingEquiv

/-- The coordinate comparison preserves the maps from `ℤ`. -/
noncomputable def chosenSpinAlgEquivQ :
    spinCoordQ M ≃ₐ[ℤ] (spinHopfObjQ M).unop :=
  { chosenSpinRingEquivQ M with
    commutes' := by
      intro z
      simp }

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso.chosenSpinSpecIsoQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso.chosenSpinAlgEquivQ

end CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso
