import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic

/-!
# The universal root in the μ₂ group algebra

This is a coordinate prerequisite for `thm:short-exact-sequence`
(auto-tex L3594–L3614). It isolates the μ₂ calculation from the much
larger Spin coordinate development. It does not assert the source theorem.
-/

open WithConv

namespace CliffAuto.Representability.SpinMuTwoRoot

/-- The unlifted coordinate group algebra used for μ₂. -/
abbrev MuTwoCoord := MonoidAlgebra ℤ (Multiplicative (ZMod 2))

/-- The universal root corresponding to the identity point of the group algebra. -/
noncomputable def universalRoot : rootsOfUnity 2 MuTwoCoord :=
  TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := ℤ) (A := MuTwoCoord) 2
    (toConv (AlgHom.id ℤ MuTwoCoord))

/-- A coordinate prerequisite for `thm:short-exact-sequence` (auto-tex
L3594–L3614): the universal μ₂-root is the cyclic generator in the group
algebra. This proves only the universal-point identity. -/
theorem universalRoot_eq_generator :
    ((universalRoot : MuTwoCoordˣ) : MuTwoCoord) =
      MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) 1 := by
  unfold universalRoot
  rw [TauCeti.RootsOfUnityGroup.pointsMulEquiv_apply]
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoRoot.universalRoot
#print axioms CliffAuto.Representability.SpinMuTwoRoot.universalRoot_eq_generator

end CliffAuto.Representability.SpinMuTwoRoot
