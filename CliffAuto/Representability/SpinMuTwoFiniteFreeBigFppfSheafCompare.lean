import CliffAuto.Representability.BigFppfGroupYonedaSheafCompare
import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfProjection

/-!
# The finite-free Spin group functor on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the original
finite-free Spin group functor on schemes becomes, after universe lift
and big-fppf sheafification, the represented group sheaf used for the
checked scalar quotient projection. The comparison uses the chosen
basis and matching matrix through `finiteFreeSpinGroupYonedaIso`.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare

open TauCeti SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeGroupYoneda
open SpinMuTwoFiniteFreeBigFppfProjection
open BigFppfGroupYonedaSheafCompare

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private noncomputable abbrev J : GrothendieckTopology Scheme.{0} :=
  Scheme.fppfTopology
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- The original finite-free Spin group functor, lifted to the big
presheaf category of types. -/
noncomputable def finiteFreeSpinBigPresheafGroup
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Grp (Scheme.{0}ᵒᵖ ⥤ Type 1) :=
  CommHopfAlgCat.groupFunctorGrp
    ((Scheme.Γ ⋙ (finiteFreeFamily b q M hM).spinFunctor) ⋙
      GrpCat.uliftFunctor.{1, 0})

/-- Sheafification of the original finite-free Spin group functor. -/
noncomputable def finiteFreeSpinBigFppfSheafGroup
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Grp (Sheaf J (Type 1)) :=
  S.mapGrp.obj (finiteFreeSpinBigPresheafGroup b q M hM)

/-- The big-fppf sheafification of the original finite-free Spin
functor is the represented matrix-model Spin group sheaf. -/
noncomputable def finiteFreeSpinBigFppfSheafIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinBigFppfSheafGroup b q M hM ≅
      finiteFreeSpinBigFppfGroup b q M hM := by
  let e := finiteFreeSpinGroupYonedaIso b q M hM
  let e' := Functor.isoWhiskerRight e.symm GrpCat.uliftFunctor.{1, 0}
  exact S.mapGrp.mapIso (CommHopfAlgCat.groupFunctorGrpIso e') ≪≫
    groupSheafIso M

/-- The original finite-free Spin group functor, after big-fppf
sheafification, maps to the represented scalar coinvariant candidate. -/
noncomputable def finiteFreeSheafCandidateProjection
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeSpinBigFppfSheafGroup b q M hM ⟶
      SpinMuTwoGeneralCandidateBigFppfGroup.candidateBigFppfGroup M :=
  (finiteFreeSpinBigFppfSheafIso b q M hM).hom ≫
    finiteFreeCandidateBigFppfProjection b q M hM

/-- The original finite-free Spin group's big-fppf scalar quotient
projection is epimorphic. -/
theorem finiteFreeSheafCandidateProjection_epi
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    Epi (finiteFreeSheafCandidateProjection b q M hM) := by
  unfold finiteFreeSheafCandidateProjection
  letI : Epi (finiteFreeCandidateBigFppfProjection b q M hM) :=
    finiteFreeCandidateBigFppfProjection_epi b q M hM
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare.finiteFreeSpinBigPresheafGroup
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare.finiteFreeSpinBigFppfSheafGroup
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare.finiteFreeSpinBigFppfSheafIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare.finiteFreeSheafCandidateProjection
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare.finiteFreeSheafCandidateProjection_epi

end CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfSheafCompare
