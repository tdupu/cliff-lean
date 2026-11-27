import CliffAuto.Representability.SpinMuTwoGeneralOriginalHopfProjection
import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedCoequalizer
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The represented scalar quotient as a big-fppf group sheaf

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the checked
Hopf-coordinate quotient projection is a morphism of absolute group
schemes after forgetting the terminal base `Spec ℤ`. The big-fppf
Yoneda functor transports these group schemes and their projection
to group objects in sheaves. Comparison with the displayed scalar
action and finite-free source form remains separate.
-/

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateHopf
open SpinMuTwoGeneralOriginalHopfProjection

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev F :=
  AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
private noncomputable abbrev J : GrothendieckTopology Scheme.{0} :=
  Scheme.fppfTopology

/-- The chosen Hopf-coordinate Spin group as an absolute group scheme. -/
noncomputable def spinAbsoluteGroup : Grp Scheme.{0} :=
  E.functor.mapGrp.obj (F.obj (spinHopfObjQ M))

/-- The scalar coinvariant Hopf group as an absolute group scheme. -/
noncomputable def candidateAbsoluteGroup : Grp Scheme.{0} :=
  E.functor.mapGrp.obj (F.obj (op (candidateHopfObj M)))

/-- The checked Hopf-coordinate inclusion induces a group-scheme
projection from Spin to the coinvariant candidate. -/
noncomputable def candidateAbsoluteProjection :
    spinAbsoluteGroup M ⟶ candidateAbsoluteGroup M :=
  E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op)

/-- Big-fppf representable sheaves preserve the relevant finite
products, so they transport group schemes to group sheaves. -/
noncomputable def bigFppfYonedaGroup :
    Grp Scheme.{0} ⥤ Grp (Sheaf J (Type 1)) := by
  let Y := J.uliftYoneda.{1}
  letI : PreservesFiniteProducts Y := ⟨fun _ => inferInstance⟩
  letI : Y.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Y
  exact Y.mapGrp

/-- Matrix-form Spin as a big-fppf group sheaf. -/
noncomputable def spinBigFppfGroup : Grp (Sheaf J (Type 1)) :=
  bigFppfYonedaGroup.obj (spinAbsoluteGroup M)

/-- The scalar coinvariant candidate as a big-fppf group sheaf. -/
noncomputable def candidateBigFppfGroup : Grp (Sheaf J (Type 1)) :=
  bigFppfYonedaGroup.obj (candidateAbsoluteGroup M)

/-- The represented quotient projection as a big-fppf group-sheaf map. -/
noncomputable def candidateBigFppfProjection :
    spinBigFppfGroup M ⟶ candidateBigFppfGroup M :=
  bigFppfYonedaGroup.map (candidateAbsoluteProjection M)

/-- The absolute group-scheme projection has the displayed scalar
coinvariant inclusion as its coordinate map. -/
theorem candidateAbsoluteProjection_underlying :
    (candidateAbsoluteProjection M).hom.hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap (CoinvariantsQ M) (SpinCoordQ M))) := by
  change Spec.map (CommRingCat.ofHom
      (candidateHopfToSpin M).hom.toAlgHom.toRingHom) = _
  rw [candidateHopfToSpin_toAlgHom_eq]
  rfl

/-- The big-fppf group projection's underlying sheaf map is the
represented coinvariant projection used by the coequalizer proof. -/
theorem candidateBigFppfProjection_underlying :
    (candidateBigFppfProjection M).hom.hom =
      (Scheme.fppfTopology).uliftYoneda.{1}.map
        (Spec.map (CommRingCat.ofHom
          (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
  change (Scheme.fppfTopology).uliftYoneda.{1}.map
    (candidateAbsoluteProjection M).hom.hom = _
  rw [candidateAbsoluteProjection_underlying]
  rfl

/-- The represented scalar quotient projection is epimorphic as a
map of big-fppf group sheaves. -/
theorem candidateBigFppfProjection_epi :
    Epi (candidateBigFppfProjection M) := by
  letI : Epi ((Grp.forget _).map (candidateBigFppfProjection M)) := by
    change Epi (candidateBigFppfProjection M).hom.hom
    rw [candidateBigFppfProjection_underlying]
    exact SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_epi M
  exact (Grp.forget _).epi_of_epi_map inferInstance

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.spinAbsoluteGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateAbsoluteGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateAbsoluteProjection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.bigFppfYonedaGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateBigFppfProjection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateAbsoluteProjection_underlying
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateBigFppfProjection_underlying
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup.candidateBigFppfProjection_epi

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup
