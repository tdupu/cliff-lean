import CliffAuto.Representability.SpinHopf
import CliffAuto.Representability.SpinSequence
import CliffAuto.Representability.SpinMuTwoRoot

/-!
# The scalar μ₂ point in the Spin coordinate scheme

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the already
proved pointwise map `CliffFamily.muTwo` gives a morphism from the Spin
coordinate ring to the group algebra representing μ₂. This is the
underlying coordinate-ring map only. Its compatibility with the Hopf
structures, closed immersion, quotient, and Picard clause remain open.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv

namespace CliffAuto.Representability.SpinMuTwoCoord

open CliffAuto.Representability

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The group algebra used as a coordinate model for μ₂. -/
abbrev MuTwoCoord := SpinMuTwoRoot.MuTwoCoord

/-- The universal μ₂-point of its coordinate group algebra. -/
noncomputable abbrev universalRoot : rootsOfUnity 2 MuTwoCoord :=
  SpinMuTwoRoot.universalRoot

/-- The coordinate-ring map underlying scalar inclusion `μ₂ → Spin_Q`. -/
noncomputable def scalarCoordHom :
    coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem) ⟶
      CommRingCat.of MuTwoCoord :=
  ((CFQ M).spinIso.inv.app (CommRingCat.of MuTwoCoord))
    ((CFQ M).muTwo MuTwoCoord universalRoot)

/-- The coordinate map evaluates at the universal μ₂-point to the scalar
point of `Spin_Q`. -/
theorem scalarCoordHom_universal :
    ((CFQ M).spinIso.hom.app (CommRingCat.of MuTwoCoord)) (scalarCoordHom M) =
      (CFQ M).muTwo MuTwoCoord universalRoot := by
  let e := ((CFQ M).spinIso.app (CommRingCat.of MuTwoCoord)).toEquiv
  change e (e.symm ((CFQ M).muTwo MuTwoCoord universalRoot)) = _
  exact e.apply_symm_apply _

/-- Evaluation of the scalar coordinate map after a ring change is the
base change of the universal scalar point. -/
theorem scalarCoordHom_baseChange {R : Type} [CommRing R]
    (f : MuTwoCoord →+* R) :
    ((CFQ M).spinIso.hom.app (CommRingCat.of R))
      (scalarCoordHom M ≫ CommRingCat.ofHom f) =
      (CFQ M).spinMap f ((CFQ M).muTwo MuTwoCoord universalRoot) := by
  let F : CommRingCat.of MuTwoCoord ⟶ CommRingCat.of R := CommRingCat.ofHom f
  have h := ConcreteCategory.congr_hom ((CFQ M).spinIso.hom.naturality F)
    (scalarCoordHom M)
  simp [F] at h
  rw [scalarCoordHom_universal M] at h
  exact h

#print axioms CliffAuto.Representability.SpinMuTwoCoord.universalRoot
#print axioms CliffAuto.Representability.SpinMuTwoCoord.scalarCoordHom
#print axioms CliffAuto.Representability.SpinMuTwoCoord.scalarCoordHom_universal
#print axioms CliffAuto.Representability.SpinMuTwoCoord.scalarCoordHom_baseChange

end CliffAuto.Representability.SpinMuTwoCoord
