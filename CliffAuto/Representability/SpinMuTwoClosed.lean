import CliffAuto.Representability.SpinMuTwoScalar
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot

/-!
# The scalar μ₂ subgroup on coordinates

This module works toward the closed-immersion clause of
`thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Polynomial

namespace CliffAuto.Representability.SpinMuTwoClosed

open SpinMuTwoCoord

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable def E := (CFQ.{0} M).spinPolys (CFQ.{0} M).idElem

/-- The empty blade coordinate evaluates to the universal scalar root. -/
theorem scalarCoordHom_empty :
    (scalarCoordHom M).hom
      (ULift.up (Ideal.Quotient.mk (zeroIdeal (E M)) (MvPolynomial.X ∅))) =
      (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) := by
  have h := congrArg (fun x => (CFQ M).coord MuTwoCoord x.1 ∅)
    (scalarCoordHom_universal M)
  have hcoord : (CFQ M).coord MuTwoCoord
      (((CFQ M).spinIso.hom.app (CommRingCat.of MuTwoCoord)) (scalarCoordHom M)).1 ∅ =
      (scalarCoordHom M).hom
        (ULift.up (Ideal.Quotient.mk (zeroIdeal (E M)) (MvPolynomial.X ∅))) := by
    let e := zeroLocusEquiv (E M) (X := (CFQ M).spinSub MuTwoCoord)
      (fun x => (CFQ M).coord MuTwoCoord x.1)
      (fun x y h => Subtype.ext ((CFQ M).coord_injective MuTwoCoord h))
      (fun x => ((CFQ M).mem_glgSpin_iff_coord x.1).1 x.2)
      (fun c hc => ⟨⟨(CFQ M).elt MuTwoCoord c, by
        change (CFQ M).elt MuTwoCoord c ∈ glgSpin ((CFQ M).Q MuTwoCoord)
        rw [(CFQ M).mem_glgSpin_iff_coord, (CFQ M).coord_elt]
        exact hc⟩, (CFQ M).coord_elt MuTwoCoord c⟩)
    let z := homEquiv (E M) MuTwoCoord (scalarCoordHom M).hom
    change (e (e.symm z)).1 ∅ = z.1 ∅
    exact congrArg (fun x => x.1 ∅) (e.apply_symm_apply z)
  rw [hcoord] at h
  change _ = (CFQ M).coord MuTwoCoord
    (algebraMap MuTwoCoord ((CFQ M).C MuTwoCoord)
      (((universalRoot : MuTwoCoordˣ) : MuTwoCoord))) ∅ at h
  simpa [(CFQ M).coord_algebraMap] using h

#print axioms CliffAuto.Representability.SpinMuTwoClosed.scalarCoordHom_empty

end CliffAuto.Representability.SpinMuTwoClosed
