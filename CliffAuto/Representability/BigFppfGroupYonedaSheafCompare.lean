import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup
import TauCeti.Algebra.AlgebraicGroup.Fppf.GroupObject
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# Group-valued Yoneda and big-fppf sheafification

For the matrix-form Spin group scheme, sheafifying its universe-lifted group-valued Yoneda
presheaf agrees with the group object carried by the big-fppf representable
sheaf. This comparison is used to transport the source group functor of
`thm:short-exact-sequence` (auto-tex L3594–L3614) through a chosen basis.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.BigFppfGroupYonedaSheafCompare

open SpinMuTwoGeneralFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev G := spinGrpQ M

private noncomputable abbrev J : GrothendieckTopology Scheme.{0} :=
  Scheme.fppfTopology
private noncomputable abbrev F := J.uliftYoneda.{1}
private noncomputable abbrev U := sheafToPresheaf J (Type 1)
private noncomputable abbrev S := presheafToSheaf J (Type 1)

private noncomputable instance : PreservesFiniteProducts F :=
  ⟨fun _ => inferInstance⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted group-valued Yoneda presheaf of a group scheme is the
underlying presheaf of its represented big-fppf group sheaf. -/
theorem groupPresheaf_eq :
    TauCeti.CommHopfAlgCat.groupFunctorGrp
        ((yonedaGrp.obj (G M)) ⋙ GrpCat.uliftFunctor.{1, 0}) =
      U.mapGrp.obj (F.mapGrp.obj (G M)) := by
  unfold TauCeti.CommHopfAlgCat.groupFunctorGrp
  dsimp [Functor.mapGrp]
  congr 1
  apply GrpObj.ext
  apply MonObj.ext
  unfold MonObj.mul
  unfold GrpObj.toMonObj Functor.grpObjObj Functor.monObjObj
  ext A p
  rcases p with ⟨x, y⟩
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  simp only [sheafToPresheaf_μ, Category.id_comp]
  dsimp [U]
  let z :=
    (ConcreteCategory.hom ((Functor.LaxMonoidal.μ F (G M).X (G M).X).hom.app A))
      ({ down := x }, { down := y })
  have hfst : z.down ≫ CartesianMonoidalCategory.fst (G M).X (G M).X = x := by
    have h := Functor.Monoidal.μ_fst F (G M).X (G M).X
    have h' := congrArg
      (fun (f : MonoidalCategoryStruct.tensorObj (F.obj (G M).X) (F.obj (G M).X) ⟶
          F.obj ((G M).X)) =>
        (ConcreteCategory.hom (f.hom.app A)) ({ down := x }, { down := y })) h
    have h'' := congrArg ULift.down h'
    change z.down ≫ CartesianMonoidalCategory.fst (G M).X (G M).X = x at h''
    exact h''
  have hsnd : z.down ≫ CartesianMonoidalCategory.snd (G M).X (G M).X = y := by
    have h := Functor.Monoidal.μ_snd F (G M).X (G M).X
    have h' := congrArg
      (fun (f : MonoidalCategoryStruct.tensorObj (F.obj (G M).X) (F.obj (G M).X) ⟶
          F.obj ((G M).X)) =>
        (ConcreteCategory.hom (f.hom.app A)) ({ down := x }, { down := y })) h
    have h'' := congrArg ULift.down h'
    change z.down ≫ CartesianMonoidalCategory.snd (G M).X (G M).X = y at h''
    exact h''
  have hz : z.down = CartesianMonoidalCategory.lift x y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [hfst]
    · simp [hsnd]
  apply ULift.down_injective
  change (CartesianMonoidalCategory.lift x y ≫ μ) = z.down ≫ μ
  rw [hz]

set_option backward.isDefEq.respectTransparency false in
/-- Big-fppf group sheafification of represented group-valued points
recovers the Yoneda group sheaf. -/
noncomputable def groupSheafIso :
    S.mapGrp.obj
        (TauCeti.CommHopfAlgCat.groupFunctorGrp
          ((yonedaGrp.obj (G M)) ⋙ GrpCat.uliftFunctor.{1, 0})) ≅
      F.mapGrp.obj (G M) := by
  rw [groupPresheaf_eq M]
  change ((U.mapGrp ⋙ S.mapGrp).obj (F.mapGrp.obj (G M))) ≅
    F.mapGrp.obj (G M)
  exact asIso (((sheafificationAdjunction J (Type 1)).mapGrp).counit.app
    (F.mapGrp.obj (G M)))

#print axioms CliffAuto.Representability.BigFppfGroupYonedaSheafCompare.groupPresheaf_eq
#print axioms CliffAuto.Representability.BigFppfGroupYonedaSheafCompare.groupSheafIso

end CliffAuto.Representability.BigFppfGroupYonedaSheafCompare
