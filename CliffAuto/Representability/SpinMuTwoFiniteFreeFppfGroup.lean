import CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapYoneda
import TauCeti.Algebra.AlgebraicGroup.Fppf.GroupObject

/-!
# Finite-free Spin as a group object on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a chosen basis
identifies the arbitrary finite-free Spin group functor with the matrix-form
functor. We carry this isomorphism through universe lift and affine-fppf
sheafification, retaining the group law. The quotient sequence and big-site
statement are separate obligations.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup

open TauCeti SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinFunctorIso

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)
noncomputable abbrev ringOfAffineSite :=
  unopUnop (CommAlgCat ℤ) ⋙ forget₂ (CommAlgCat ℤ) CommRingCat

/-- The finite-free form's Spin group-valued affine presheaf agrees with
its chosen matrix model, including the group law. -/
noncomputable def finiteFreeSpinAffineGroupPresheafIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    ((ringOfAffineSite ⋙ (finiteFreeFamily b q M hM).spinFunctor) ⋙
      GrpCat.uliftFunctor.{1, 0}) ≅
    ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
      GrpCat.uliftFunctor.{1, 0}) :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft ringOfAffineSite
      (spinFunctorIso b q M hM)) GrpCat.uliftFunctor.{1, 0}

/-- Affine-fppf group sheaf of the finite-free Spin point functor. -/
noncomputable def finiteFreeSpinFppfGroup
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Grp (Sheaf J (Type 1)) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.obj
    (CommHopfAlgCat.groupFunctorGrp
      ((ringOfAffineSite ⋙ (finiteFreeFamily b q M hM).spinFunctor) ⋙
        GrpCat.uliftFunctor.{1, 0}))

/-- The chosen-basis group comparison remains an isomorphism after
affine-fppf sheafification. -/
noncomputable def finiteFreeSpinFppfGroupIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinFppfGroup b q M hM ≅
      S.mapGrp.obj
        (CommHopfAlgCat.groupFunctorGrp
          ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
            GrpCat.uliftFunctor.{1, 0})) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.mapIso
    (CommHopfAlgCat.groupFunctorGrpIso
      (finiteFreeSpinAffineGroupPresheafIso b q M hM))

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup.finiteFreeSpinAffineGroupPresheafIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup.finiteFreeSpinFppfGroup
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup.finiteFreeSpinFppfGroupIso

end CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup
