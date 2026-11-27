import CliffAuto.Representability.SpinMuTwoGeneralChosenCoordMap

/-!
# Chosen and displayed scalar coordinate-ring maps for arbitrary forms

Reflecting the checked scheme-coordinate square through fully faithful
`Spec` identifies the arbitrary-form scalar Hopf-coordinate map with
the displayed `CFq M` scalar coordinate map, up to the chosen ring
isomorphisms. Hopf compatibility of these coordinate isomorphisms is
a separate obligation.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenCoordRingMap

open SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoChosenCoordIso SpinMuTwoGeneralChosenCoordIso
open SpinMuTwoGeneralChosenCoordMap SpinMuTwoGeneralCoord

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The displayed generic scalar coordinate map is the chosen Hopf
coordinate map after the underlying ring isomorphisms. -/
theorem scalarRingQ_comm :
    (chosenSpinRingIsoQ M).hom ≫
        CommRingCat.ofHom (scalarHopfQ M).hom.toAlgHom.toRingHom =
      CommRingCat.ofHom (scalarCoordHomCF (CFq M)).hom ≫ chosenRingIso.hom := by
  apply Spec.map_injective
  simp only [Spec.map_comp]
  have hS : Spec.map (chosenSpinRingIsoQ M).hom =
      (chosenSpinSpecIsoQ M).hom := by
    change Spec.map (Spec.fullyFaithful.preimage (chosenSpinSpecIsoQ M).hom).unop = _
    exact Spec.map_preimage_unop _
  have hMu : Spec.map chosenRingIso.hom = chosenSpecIso.hom := by
    simp [chosenRingIso]
  have hH : Spec.map
      (CommRingCat.ofHom (scalarHopfQ M).hom.toAlgHom.toRingHom) =
      (F.map (scalarHopfQ M).op).hom.hom.left := by
    rfl
  rw [hS, hMu, hH]
  change (F.map (scalarHopfQ M).op).hom.hom.left ≫
      (chosenSpinSpecIsoQ M).hom =
    chosenSpecIso.hom ≫ Spec.map (scalarCoordHomCF (CFq M))
  exact (scalarSpecQ_comm M).symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenCoordRingMap.scalarRingQ_comm

end CliffAuto.Representability.SpinMuTwoGeneralChosenCoordRingMap
