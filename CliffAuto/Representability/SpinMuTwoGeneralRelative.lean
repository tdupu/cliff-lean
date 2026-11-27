import CliffAuto.Representability.SpinMuTwoRelative
import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

/-!
# Relative scalar μ₂ for arbitrary integral matrix forms

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this packages the
checked scalar subgroup map for `CFq M` as a closed subgroup of a group
scheme over `Spec ℤ`. The matrix `M` is arbitrary; this module does not
construct its quotient.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralRelative

open SpinMuTwoRelative SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralGroupMapUnderlying

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The arbitrary matrix-form Spin group, transported over `Spec ℤ`. -/
noncomputable def spinRelativeQ :
    Grp (Over (Spec (CommRingCat.of ℤ))) :=
  relativeGrpFunctor.obj (spinGrpQ M)

/-- The scalar μ₂ map as a relative group-scheme morphism. -/
noncomputable def scalarRelativeQ : muTwoRelative ⟶ spinRelativeQ M :=
  relativeGrpFunctor.map (scalarGrpHomQ M)

/-- The scalar map remains a closed immersion over the terminal scheme. -/
theorem scalarRelativeQ_isClosedImmersion :
    IsClosedImmersion (scalarRelativeQ M).hom.hom.left := by
  change IsClosedImmersion (scalarGrpHomQ M).hom.hom
  exact scalarGrpHomQ_isClosedImmersion M

/-- The scalar μ₂ subgroup of the arbitrary matrix-form relative Spin group. -/
noncomputable def scalarClosedSubgroupQ :
    TauCeti.ClosedSubgroupScheme (spinRelativeQ M) := by
  letI : IsClosedImmersion (scalarRelativeQ M).hom.hom.left :=
    scalarRelativeQ_isClosedImmersion M
  exact TauCeti.ClosedSubgroupScheme.mk (scalarRelativeQ M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralRelative.scalarRelativeQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralRelative.scalarRelativeQ_isClosedImmersion
#print axioms CliffAuto.Representability.SpinMuTwoGeneralRelative.scalarClosedSubgroupQ

end CliffAuto.Representability.SpinMuTwoGeneralRelative
