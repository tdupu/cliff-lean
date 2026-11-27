import CliffAuto.Representability.SpinMuTwoStandardSchemePoints
import CliffAuto.Representability.SpinMuTwoRelative

/-!
# Points of the represented scalar group over the terminal base

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this transports
the root-of-unity point description of the manuscript's scalar group
object from schemes to schemes over the terminal base `Spec ℤ`.
The standard Hopf-spectrum group law is compared separately.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoRootRelativePoints

open SpinMuTwoRelative SpinMuTwoGroupScheme SpinMuTwoFunctor SpinMuTwoRoot
open SpinMuTwoGroupMap

/-- Points of the represented scalar group on a relative test scheme
are roots of unity in its absolute global sections. -/
noncomputable def rootRelativePointEquiv
    (T : Over (Spec (CommRingCat.of ℤ))) :
    (T ⟶ muTwoRelative.X) ≃*
      rootsOfUnity 2 (Scheme.Γ.obj (op T.left)) := by
  let E := Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
  let e : E.functor.mapGrp.obj muTwoRelative ≅ muTwoGrp :=
    (E.mapGrp).counitIso.app muTwoGrp
  let e0 : (E.functor.mapGrp.obj muTwoRelative).X ≅ muTwoGrp.X :=
    (Grp.forget Scheme).mapIso e
  letI := muTwoGroupScheme
  letI : GrpObj (E.functor.obj muTwoRelative.X) :=
    (E.functor.mapGrp.obj muTwoRelative).grp
  letI : IsMonHom e0.hom := by
    change IsMonHom e.hom.hom.hom
    infer_instance
  exact (E.fullyFaithfulFunctor.homMulEquiv
      (X := T) (M := muTwoRelative.X)).trans
    ((Hom.mulEquivCongrRight e0 T.left).trans
      ((yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of MuTwoCoord))
        (Scheme.Γ ⋙ rootsFunctor)
        (specRepresentableBy _ _ rootPointIso)).app (op T.left)).groupIsoToMulEquiv)

/-- The transported group point is the original representing equivalence
applied to the underlying absolute scheme map. -/
theorem rootRelativePointEquiv_apply
    (T : Over (Spec (CommRingCat.of ℤ))) (g : T ⟶ muTwoRelative.X) :
    rootRelativePointEquiv T g =
      (specRepresentableBy _ _ rootPointIso).homEquiv g.left := by
  rfl

/-- The manuscript scalar group's point comparison is natural under
precomposition of relative test schemes. -/
theorem rootRelativePointEquiv_natural
    {S T : Over (Spec (CommRingCat.of ℤ))} (φ : S ⟶ T)
    (g : T ⟶ muTwoRelative.X) :
    rootRelativePointEquiv S (φ ≫ g) =
      (rootsFunctor.map (Scheme.Γ.map φ.left.op))
        (rootRelativePointEquiv T g) := by
  rw [rootRelativePointEquiv_apply, rootRelativePointEquiv_apply]
  change (specRepresentableBy _ _ rootPointIso).homEquiv (φ.left ≫ g.left) = _
  exact (specRepresentableBy _ _ rootPointIso).homEquiv_comp φ.left g.left

#print axioms CliffAuto.Representability.SpinMuTwoRootRelativePoints.rootRelativePointEquiv
#print axioms CliffAuto.Representability.SpinMuTwoRootRelativePoints.rootRelativePointEquiv_apply
#print axioms CliffAuto.Representability.SpinMuTwoRootRelativePoints.rootRelativePointEquiv_natural

end CliffAuto.Representability.SpinMuTwoRootRelativePoints
