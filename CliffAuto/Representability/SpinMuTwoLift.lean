import CliffAuto.Representability.SpinMuTwoRoot
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.Category.CommHopfAlgCat

/-!
# Comparing the two μ₂ coordinate group algebras

Tau Ceti's `RootsOfUnityGroup.groupScheme ℤ 2` uses the universe-lifted
character group, whereas the scalar Spin coordinate map uses its unlifted
group algebra. This module identifies their coordinate Hopf algebras and
distinguished generators. The scalar map into Spin is a separate obligation.
-/

namespace CliffAuto.Representability.SpinMuTwoLift

open CategoryTheory AlgebraicGeometry Opposite
open SpinMuTwoRoot

/-- The lifted group algebra used as μ₂ coordinates in Tau Ceti. -/
abbrev LiftedMuTwoCoord := MonoidAlgebra ℤ (ULift (Multiplicative (ZMod 2)))

/-- The underlying ℤ-algebra equivalence induced by the universe lift. -/
noncomputable def coordAlgEquiv : MuTwoCoord ≃ₐ[ℤ] LiftedMuTwoCoord :=
  MonoidAlgebra.domCongr ℤ ℤ
    (MulEquiv.ulift : ULift (Multiplicative (ZMod 2)) ≃*
      Multiplicative (ZMod 2)).symm

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), the universe-lift
comparison also preserves the group-algebra bialgebra structures. This
compares the two μ₂ coordinate models, not the scalar map into Spin. -/
noncomputable def coordBialgEquiv : MuTwoCoord ≃ₐc[ℤ] LiftedMuTwoCoord :=
  MonoidAlgebra.domCongrBialgEquiv ℤ ℤ
    (MulEquiv.ulift : ULift (Multiplicative (ZMod 2)) ≃*
      Multiplicative (ZMod 2)).symm

/-- The bialgebra equivalence has the same underlying algebra map as the
previously checked coordinate equivalence. -/
theorem coordBialgEquiv_apply (x : MuTwoCoord) :
    coordBialgEquiv x = coordAlgEquiv x := by
  rfl

/-- The two group algebras are isomorphic as integral coordinate Hopf algebras. -/
noncomputable def coordHopfIso :
    CommHopfAlgCat.of ℤ MuTwoCoord ≅ CommHopfAlgCat.of ℤ LiftedMuTwoCoord :=
  CommHopfAlgCat.isoMk coordBialgEquiv

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), the codomain is
exactly the coordinate Hopf algebra used by Tau Ceti's
`RootsOfUnityGroup.groupScheme ℤ 2`. The Hopf map into Spin remains open. -/
noncomputable def coordHopfIsoTauCeti :
    CommHopfAlgCat.of ℤ MuTwoCoord ≅
      (TauCeti.DiagonalizableGroup.coordinateRing ℤ
        (TauCeti.RootsOfUnityGroup.characterGroup 2)).obj := by
  exact coordHopfIso

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), the group scheme
represented by the unlifted μ₂ group algebra is isomorphic to Tau Ceti's
`RootsOfUnityGroup.groupScheme ℤ 2`. This does not construct its inclusion in
the Spin group scheme. -/
noncomputable def groupSchemeIsoTauCeti :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj
        (Opposite.op (CommHopfAlgCat.of ℤ MuTwoCoord)) ≅
      TauCeti.RootsOfUnityGroup.groupScheme ℤ 2 := by
  exact ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).mapIso
    coordHopfIsoTauCeti.op).symm

/-- The lift sends the standard cyclic generator to the lifted generator. -/
theorem coordAlgEquiv_generator :
    coordAlgEquiv
        (MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) 1) =
      MonoidAlgebra.single (ULift.up (TauCeti.RootsOfUnityGroup.generator 2)) 1 := by
  simp [coordAlgEquiv, MonoidAlgebra.domCongr_single]
  rfl

/-- For the scalar inclusion in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the universe lift sends the universal μ₂-root to Tau Ceti's
lifted standard generator. This is an underlying coordinate-algebra result;
compatibility of the scalar map with Spin's Hopf structure remains open. -/
theorem coordAlgEquiv_universalRoot :
    coordAlgEquiv (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) =
      MonoidAlgebra.single (ULift.up (TauCeti.RootsOfUnityGroup.generator 2)) 1 := by
  rw [universalRoot_eq_generator, coordAlgEquiv_generator]

#print axioms CliffAuto.Representability.SpinMuTwoLift.coordAlgEquiv
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordBialgEquiv
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordBialgEquiv_apply
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordHopfIso
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordHopfIsoTauCeti
#print axioms CliffAuto.Representability.SpinMuTwoLift.groupSchemeIsoTauCeti
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordAlgEquiv_generator
#print axioms CliffAuto.Representability.SpinMuTwoLift.coordAlgEquiv_universalRoot

end CliffAuto.Representability.SpinMuTwoLift
