import CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints

/-!
# Hopf convolution points as relative group-scheme points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), assemble
Mathlib's `Spec.mapMulEquiv` into a natural **group-valued** comparison
between integral Hopf convolution points and the relative group-scheme
Yoneda points on affine test schemes. Tau Ceti's existing comparison
for these objects forgets the group law.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf

open TauCeti

/-- Convolution points of an integral commutative Hopf algebra agree
naturally, as groups, with points of its relative Hopf spectrum on
affine test schemes. -/
noncomputable def hopfGroupPointsPresheafIso (H : _root_.CommHopfAlgCat ℤ) :
    HopfAlgebra.pointsGroupPresheaf H ≅
      (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op ⋙
        (yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).obj
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj (op H)) :=
  NatIso.ofComponents
    (fun A =>
      (AlgebraicGeometry.Spec.mapMulEquiv
        (R := ℤ) (S := H) (T := A.unop.unop)).toGrpIso)
    (by
      intro A B f
      apply GrpCat.hom_ext
      ext p
      exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapValue H f.unop.unop p)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf.hopfGroupPointsPresheafIso

end CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf
