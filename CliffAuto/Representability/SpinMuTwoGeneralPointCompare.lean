import CliffAuto.Representability.SpinMuTwoGeneralCoord
import CliffAuto.Representability.SpinMuTwoPointNat

/-!
# Compare generic scalar μ₂ points with the coordinate map

For every finite free Clifford family, the scalar point map agrees with the
represented scalar coordinate map on every commutative-ring point.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralPointCompare

open CliffAuto.Representability
open SpinMuTwoCoord SpinMuTwoEval SpinMuTwoPointNat
open SpinMuTwoGeneralCoord SpinMuTwoGeneralFunctor

/-- Evaluating the generic scalar coordinate map at a μ₂-point returns
the scalar Spin point. -/
theorem scalarCoordHomCF_at_root (CF : CliffFamily.{0})
    {R : Type} [CommRing R] (ζ : rootsOfUnity 2 R) :
    (CF.spinIso.hom.app (CommRingCat.of R))
      (scalarCoordHomCF CF ≫ CommRingCat.ofHom (pointOfRoot ζ).toRingHom) =
        CF.muTwo R ζ := by
  rw [scalarCoordHomCF_baseChange CF (pointOfRoot ζ).toRingHom]
  apply Subtype.ext
  rw [CF.muTwo_natural]
  change algebraMap R _
      ((pointOfRoot ζ) (((universalRoot : MuTwoCoordˣ) : MuTwoCoord))) =
    algebraMap R _ (((ζ : Rˣ) : R))
  rw [pointOfRoot_universalRoot]

/-- The generic coordinate map induces exactly the natural scalar map
from μ₂-points into Spin-points. -/
theorem scalarCoordHomCF_pointNat (CF : CliffFamily.{0}) :
    rootPointNat ≫ coyoneda.map (scalarCoordHomCF CF).op ≫
      CF.spinIso.hom =
        Functor.whiskerRight (scalarNatCF CF) (forget GrpCat) := by
  ext R ζ
  exact scalarCoordHomCF_at_root CF ζ

#print axioms CliffAuto.Representability.SpinMuTwoGeneralPointCompare.scalarCoordHomCF_at_root
#print axioms CliffAuto.Representability.SpinMuTwoGeneralPointCompare.scalarCoordHomCF_pointNat

end CliffAuto.Representability.SpinMuTwoGeneralPointCompare
