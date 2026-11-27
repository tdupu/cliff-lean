import CliffAuto.Representability.SpinMuTwoRelativePointCompare
import CliffAuto.Representability.SpinMuTwoHopfPresentation

/-!
# Comparing the represented and standard integral μ₂ group schemes

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the natural
point-group equivalence on every scheme over `Spec ℤ` identifies the
manuscript's represented scalar group scheme with the standard Hopf
spectrum of the displayed integral μ₂ group algebra.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoStandardGroupIso

open SpinMuTwoRoot SpinMuTwoRelative SpinMuTwoRelativePointCompare

/-- The standard Hopf-spectrum group scheme of the displayed μ₂ algebra. -/
noncomputable def standardRelative : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  (hopfSpec (CommRingCat.of ℤ)).obj
    (op (CommHopfAlgCat.of ℤ MuTwoCoord))

/-- The two relative μ₂ group schemes have naturally isomorphic
group-valued point functors. -/
noncomputable def relativePointNatIso :
    (yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).obj muTwoRelative ≅
      (yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).obj standardRelative :=
  NatIso.ofComponents (fun T => (relativePointEquiv T.unop).toGrpIso) (by
    intro T U φ
    ext g
    exact relativePointEquiv_natural φ.unop g)

/-- The scalar μ₂ group scheme represented by roots of unity agrees with
the standard Hopf-spectrum group scheme over `Spec ℤ`. -/
noncomputable def relativeGroupIso : muTwoRelative ≅ standardRelative :=
  (yonedaGrpFullyFaithful (C := Over (Spec (CommRingCat.of ℤ)))).preimageIso
    relativePointNatIso

#print axioms CliffAuto.Representability.SpinMuTwoStandardGroupIso.standardRelative
#print axioms CliffAuto.Representability.SpinMuTwoStandardGroupIso.relativePointNatIso
#print axioms CliffAuto.Representability.SpinMuTwoStandardGroupIso.relativeGroupIso

end CliffAuto.Representability.SpinMuTwoStandardGroupIso
