import CliffAuto.Representability.SpinMuTwoChosenCoordMap

/-!
# Compare the scalar maps on chosen and displayed coordinate rings

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this reflects
the checked underlying-scheme scalar square through fully faithful `Spec`.
The comparison is at the level of commutative rings. Compatibility of
the two chosen coordinate equivalences with Hopf operations remains open.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoChosenCoordRingMap

open SpinMuTwoHopfPresentation SpinMuTwoChosenCoordIso SpinChosenCoordIso
open SpinMuTwoChosenCoordMap SpinMuTwoCoord

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The displayed scalar coordinate map is the chosen Hopf-coordinate
map after the checked underlying coordinate-ring isomorphisms. -/
theorem scalarRing_comm :
    (chosenSpinRingIso M).hom ≫
        CommRingCat.ofHom (scalarHopf M).hom.toAlgHom.toRingHom =
      CommRingCat.ofHom (scalarCoordHom M).hom ≫ chosenRingIso.hom := by
  apply Spec.map_injective
  simp only [Spec.map_comp]
  have hS : Spec.map (chosenSpinRingIso M).hom =
      (chosenSpinSpecIso M).hom := by
    change Spec.map (Spec.fullyFaithful.preimage (chosenSpinSpecIso M).hom).unop = _
    exact Spec.map_preimage_unop _
  have hMu : Spec.map chosenRingIso.hom = chosenSpecIso.hom := by
    simp [chosenRingIso]
  have hH : Spec.map
      (CommRingCat.ofHom (scalarHopf M).hom.toAlgHom.toRingHom) =
      (F.map (scalarHopf M).op).hom.hom.left := by
    rfl
  rw [hS, hMu, hH]
  change (F.map (scalarHopf M).op).hom.hom.left ≫
      (chosenSpinSpecIso M).hom =
    chosenSpecIso.hom ≫ Spec.map (scalarCoordHom M)
  exact (scalarSpec_comm M).symm

#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordRingMap.scalarRing_comm

end CliffAuto.Representability.SpinMuTwoChosenCoordRingMap
