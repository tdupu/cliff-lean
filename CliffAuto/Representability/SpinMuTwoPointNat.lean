import CliffAuto.Representability.SpinMuTwoFunctor
import CliffAuto.Representability.SpinMuTwoEval

/-!
# Natural μ₂ coordinate points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this identifies
postcomposition of a μ₂ coordinate point with base change of its root of
unity. It is a prerequisite for comparing the scalar group-valued natural
transformation with the chosen affine scheme map.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoPointNat

open SpinMuTwoCoord SpinMuTwoEval SpinMuTwoRoot

/-- The coordinate point attached to a root commutes with base change. -/
theorem pointOfRoot_natural {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (ζ : rootsOfUnity 2 R) :
    f.toIntAlgHom.comp (pointOfRoot ζ) =
      pointOfRoot (restrictRootsOfUnity f 2 ζ) := by
  apply TauCeti.RootsOfUnityGroup.algHom_ext 2
  rw [← universalRoot_eq_generator]
  rw [AlgHom.comp_apply, pointOfRoot_universalRoot, pointOfRoot_universalRoot]
  simp [restrictRootsOfUnity_coe_apply]

/-- The inverse μ₂ point correspondence, as a natural transformation into
the functor represented by the unlifted coordinate ring. -/
noncomputable def rootPointNat :
    (SpinMuTwoFunctor.rootsFunctor ⋙ (forget GrpCat : GrpCat.{0} ⥤ Type)) ⟶
      (coyoneda.obj (Opposite.op (CommRingCat.of SpinMuTwoCoord.MuTwoCoord)) :
        CommRingCat.{0} ⥤ Type) where
  app R := by
    dsimp [SpinMuTwoFunctor.rootsFunctor, coyoneda]
    exact TypeCat.ofHom (fun ζ : rootsOfUnity 2 R =>
      CommRingCat.ofHom (pointOfRoot ζ).toRingHom)
  naturality := by
    intro R S f
    apply ConcreteCategory.hom_ext
    intro ζ
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom (pointOfRoot_natural f.hom ζ).symm

#print axioms CliffAuto.Representability.SpinMuTwoPointNat.pointOfRoot_natural
#print axioms CliffAuto.Representability.SpinMuTwoPointNat.rootPointNat

end CliffAuto.Representability.SpinMuTwoPointNat
