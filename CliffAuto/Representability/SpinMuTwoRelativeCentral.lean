import CliffAuto.Representability.SpinMuTwoGroupMapCentral
import CliffAuto.Representability.SpinMuTwoRelative

/-!
# Centrality after transport to the relative group scheme

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this transports the
already checked scalar centrality statement to group schemes over `Spec ℤ`.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoRelativeCentral

open SpinMuTwoRelative SpinMuTwoGroupMap SpinMuTwoGroupMapCentral

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar inclusion commutes with every matrix-form Spin point over
every test scheme relative to `Spec ℤ`. -/
theorem scalarRelative_central
    (T : Over (Spec (CommRingCat.of ℤ)))
    (ζ : T ⟶ (muTwoRelative).X)
    (x : T ⟶ (spinRelative M).X) :
    Commute (ζ ≫ (scalarRelative M).hom.hom) x := by
  let E := Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  let eS : E.functor.mapGrp.obj (spinRelative M) ≅ spinGrp M :=
    (E.mapGrp).counitIso.app (spinGrp M)
  let ζ0 : T.left ⟶ muTwoGrp.X := ζ.left
  let x0 : T.left ⟶ (spinGrp M).X := x.left
  rw [commute_iff_eq]
  apply Over.OverMorphism.ext
  change (Over.forget _).map ((ζ ≫ (scalarRelative M).hom.hom) * x) =
    (Over.forget _).map (x * (ζ ≫ (scalarRelative M).hom.hom))
  rw [Functor.map_mul, Functor.map_mul]
  apply (cancel_mono eS.hom.hom.hom).1
  let a : T.left ⟶ (E.functor.mapGrp.obj (spinRelative M)).X :=
    E.functor.map (ζ ≫ (scalarRelative M).hom.hom)
  let b : T.left ⟶ (E.functor.mapGrp.obj (spinRelative M)).X := E.functor.map x
  change (a * b) ≫ eS.hom.hom.hom = (b * a) ≫ eS.hom.hom.hom
  rw [MonObj.mul_comp, MonObj.mul_comp]
  change (ζ0 ≫ (scalarGrpHom M).hom.hom) * x0 =
    x0 * (ζ0 ≫ (scalarGrpHom M).hom.hom)
  exact scalarGrpHom_central M T.left ζ0 x0

#print axioms CliffAuto.Representability.SpinMuTwoRelativeCentral.scalarRelative_central

end CliffAuto.Representability.SpinMuTwoRelativeCentral
