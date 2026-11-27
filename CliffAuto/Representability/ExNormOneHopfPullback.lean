import CliffAuto.Representability.ExNormOneHopfComparison

/-!
# Canonical Hopf group scheme and its pullback

For `L8290-example` (auto tex lines 7991–7996), compare the named
integral group scheme with Mathlib's group object on the spectrum of
its Hopf coordinate algebra.
-/

namespace CliffAuto.Representability.ExNormOneHopfPullback

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneHopfBaseChange
open CliffAuto.Representability.ExNormOneBaseChangeTensor

noncomputable def canonicalIntegralGroupScheme (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℤ))) := by
  letI := integralHopf n
  exact Grp.mk ((Spec (CommRingCat.of (IntegralCoord n))).asOver
    (Spec (CommRingCat.of ℤ)))

theorem canonicalIntegralGroupScheme_eq (n : ℤ) :
    canonicalIntegralGroupScheme n = integralGroupScheme n := by
  rfl

noncomputable def canonicalIntegralBaseChange (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℚ))) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))).mapGrp).obj
    (canonicalIntegralGroupScheme n)

theorem canonicalIntegralBaseChange_eq (n : ℤ) :
    canonicalIntegralBaseChange n = integralGroupSchemeBaseChange n := by
  rfl

noncomputable def canonicalBaseHopfGroupScheme (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℚ))) := by
  letI := baseHopf n
  exact Grp.mk ((Spec (CommRingCat.of (BaseCoord n))).asOver
    (Spec (CommRingCat.of ℚ)))

theorem canonicalBaseHopfGroupScheme_eq (n : ℤ) :
    canonicalBaseHopfGroupScheme n = baseHopfGroupScheme n := by
  rfl

#print axioms canonicalIntegralGroupScheme
#print axioms canonicalIntegralGroupScheme_eq
#print axioms canonicalIntegralBaseChange
#print axioms canonicalIntegralBaseChange_eq
#print axioms canonicalBaseHopfGroupScheme
#print axioms canonicalBaseHopfGroupScheme_eq


end CliffAuto.Representability.ExNormOneHopfPullback
