import CliffAuto.Representability.SpinMuTwoGroupMapUnderlying
import CliffAuto.Representability.SpinHopf
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic

/-!
# Scalar μ₂ as a relative group-scheme morphism

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the already
constructed morphism of group schemes is transported to group objects over
`Spec ℤ`. This is a prerequisite for using the affine group-scheme/Hopf-algebra
equivalence. It does not yet construct the coordinate Hopf map or quotient.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoRelative

open SpinMuTwoGroupMap

/-- Transport a group scheme over the terminal scheme `Spec ℤ` to a relative
group scheme. -/
noncomputable def relativeGrpFunctor :
    Grp Scheme ⥤ Grp (Over (Spec (CommRingCat.of ℤ))) :=
  (Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal).inverse.mapGrp

/-- The scalar μ₂ group scheme over `Spec ℤ`. -/
noncomputable def muTwoRelative : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  relativeGrpFunctor.obj muTwoGrp

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented Spin group scheme over `Spec ℤ`. -/
noncomputable def spinRelative : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  relativeGrpFunctor.obj (spinGrp M)

/-- The scalar group-scheme inclusion as a morphism over `Spec ℤ`. -/
noncomputable def scalarRelative : muTwoRelative ⟶ spinRelative M :=
  relativeGrpFunctor.map (scalarGrpHom M)

/-- The underlying scheme map remains a closed immersion after transport
over the terminal scheme. -/
theorem scalarRelative_isClosedImmersion :
    IsClosedImmersion (scalarRelative M).hom.hom.left := by
  change IsClosedImmersion (scalarGrpHom M).hom.hom
  exact SpinMuTwoGroupMapUnderlying.scalarGrpHom_isClosedImmersion M

/-- The scalar μ₂ subgroup as a closed subobject of the relative Spin group
scheme. This is the input for the Hopf-ideal classification. -/
noncomputable def scalarClosedSubgroup :
    TauCeti.ClosedSubgroupScheme (spinRelative M) := by
  letI : IsClosedImmersion (scalarRelative M).hom.hom.left :=
    scalarRelative_isClosedImmersion M
  exact TauCeti.ClosedSubgroupScheme.mk (scalarRelative M)

#print axioms CliffAuto.Representability.SpinMuTwoRelative.scalarRelative
#print axioms CliffAuto.Representability.SpinMuTwoRelative.scalarRelative_isClosedImmersion
#print axioms CliffAuto.Representability.SpinMuTwoRelative.scalarClosedSubgroup

end CliffAuto.Representability.SpinMuTwoRelative
