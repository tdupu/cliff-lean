import CliffAuto.Representability.SpinMuTwoRoot

/-!
# Evaluation of the universal μ₂ point

This gives the ring map associated to each root of unity and evaluates the
universal point at it. It is a coordinate prerequisite for
`thm:short-exact-sequence` (auto-tex L3594–L3614), not the quotient theorem.
-/

open WithConv

namespace CliffAuto.Representability.SpinMuTwoEval

open SpinMuTwoRoot

/-- The group-algebra point corresponding to a root of unity. -/
noncomputable def pointOfRoot {R : Type*} [CommRing R]
    (ζ : rootsOfUnity 2 R) : MuTwoCoord →ₐ[ℤ] R :=
  ((TauCeti.RootsOfUnityGroup.pointsMulEquiv (R := ℤ) (A := R) 2).symm ζ).ofConv

/-- A coordinate prerequisite for `thm:short-exact-sequence` (auto-tex
L3594–L3614): every μ₂-point evaluates the universal group-algebra root to
itself. This does not establish the subgroup scheme or quotient. -/
theorem pointOfRoot_universalRoot {R : Type*} [CommRing R]
    (ζ : rootsOfUnity 2 R) :
    pointOfRoot ζ (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) =
      ((ζ : Rˣ) : R) := by
  rw [universalRoot_eq_generator]
  exact TauCeti.RootsOfUnityGroup.pointsMulEquiv_symm_apply_single_generator
    (R := ℤ) (A := R) 2 ζ

#print axioms CliffAuto.Representability.SpinMuTwoEval.pointOfRoot
#print axioms CliffAuto.Representability.SpinMuTwoEval.pointOfRoot_universalRoot

end CliffAuto.Representability.SpinMuTwoEval
