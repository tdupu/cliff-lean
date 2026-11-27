import CliffAuto.Representability.SpinMuTwoSurj
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Natural scalar map on μ₂-valued points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this packages the
pointwise scalar monoid homomorphisms as a natural transformation of group-valued
functors. The comparison with the group schemes is a separate obligation.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoFunctor

/-- The group-valued functor of square roots of unity on commutative rings. -/
def rootsFunctor : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id R := by
    apply GrpCat.hom_ext
    ext ζ : 1
    apply Subtype.ext
    apply Units.ext
    simp [restrictRootsOfUnity_coe_apply]
  map_comp f g := by
    apply GrpCat.hom_ext
    ext ζ : 1
    apply Subtype.ext
    apply Units.ext
    simp [restrictRootsOfUnity_coe_apply]

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar μ₂-point inclusion is natural in the coefficient ring, as a
group-valued transformation for `thm:short-exact-sequence`
(auto-tex L3594–L3614). This does not yet identify the resulting map with a
homomorphism of the chosen affine group-scheme structures. -/
noncomputable def scalarNat : rootsFunctor ⟶ (CFQ.{0} M).spinFunctor where
  app R := ConcreteCategory.ofHom (C := GrpCat) ((CFQ M).muTwo R)
  naturality := by
    intro R S f
    apply GrpCat.hom_ext
    ext ζ : 1
    apply Subtype.ext
    change
      (algebraMap S ((CFQ M).C S)
        (((restrictRootsOfUnity f.hom 2 ζ : rootsOfUnity 2 S) : Sˣ) : S)) =
      (((CFQ M).spinMap f.hom ((CFQ M).muTwo R ζ)) : (CFQ M).C S)
    rw [((CFQ M).muTwo_natural f.hom ζ)]
    let ζ₀ : rootsOfUnity 2 R := ζ
    change algebraMap S ((CFQ M).C S)
        (((restrictRootsOfUnity f.hom 2 ζ₀ : rootsOfUnity 2 S) : Sˣ) : S) =
      algebraMap S ((CFQ M).C S) (f.hom (((ζ₀ : Rˣ) : R)))
    congr 1

#print axioms CliffAuto.Representability.SpinMuTwoFunctor.rootsFunctor
#print axioms CliffAuto.Representability.SpinMuTwoFunctor.scalarNat

end CliffAuto.Representability.SpinMuTwoFunctor
