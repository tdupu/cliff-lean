import CliffAuto.Representability.SpinMuTwoGeneralCentral
import CliffAuto.Representability.SpinMuTwoGeneralRelative

/-!
# Relative centrality for arbitrary integral matrix forms

The scalar μ₂ map into `CFq M` Spin commutes with every point after
transport to group schemes over `Spec ℤ`.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralRelativeCentral

open SpinMuTwoRelative SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralRelative SpinMuTwoGeneralCentral

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The arbitrary matrix-form scalar inclusion is central on every
relative test scheme over `Spec ℤ`. -/
theorem scalarRelativeQ_central
    (T : Over (Spec (CommRingCat.of ℤ)))
    (ζ : T ⟶ muTwoRelative.X)
    (x : T ⟶ (spinRelativeQ M).X) :
    Commute (ζ ≫ (scalarRelativeQ M).hom.hom) x := by
  let E := Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  let eS : E.functor.mapGrp.obj (spinRelativeQ M) ≅ spinGrpQ M :=
    (E.mapGrp).counitIso.app (spinGrpQ M)
  let ζ0 : T.left ⟶ SpinMuTwoGroupMap.muTwoGrp.X := ζ.left
  let x0 : T.left ⟶ (spinGrpQ M).X := x.left
  rw [commute_iff_eq]
  apply Over.OverMorphism.ext
  change (Over.forget _).map ((ζ ≫ (scalarRelativeQ M).hom.hom) * x) =
    (Over.forget _).map (x * (ζ ≫ (scalarRelativeQ M).hom.hom))
  rw [Functor.map_mul, Functor.map_mul]
  apply (cancel_mono eS.hom.hom.hom).1
  let a : T.left ⟶ (E.functor.mapGrp.obj (spinRelativeQ M)).X :=
    E.functor.map (ζ ≫ (scalarRelativeQ M).hom.hom)
  let b : T.left ⟶ (E.functor.mapGrp.obj (spinRelativeQ M)).X := E.functor.map x
  change (a * b) ≫ eS.hom.hom.hom = (b * a) ≫ eS.hom.hom.hom
  rw [MonObj.mul_comp, MonObj.mul_comp]
  change (ζ0 ≫ (scalarGrpHomQ M).hom.hom) * x0 =
    x0 * (ζ0 ≫ (scalarGrpHomQ M).hom.hom)
  exact scalarGrpHomQ_central M T.left ζ0 x0

#print axioms CliffAuto.Representability.SpinMuTwoGeneralRelativeCentral.scalarRelativeQ_central

end CliffAuto.Representability.SpinMuTwoGeneralRelativeCentral
