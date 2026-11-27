import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfGroup
import CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare
import CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial

/-!
# The scalar subgroup map on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-coordinate scalar μ₂ subgroup map and the original represented
scalar map induce the same morphism of big-fppf group sheaves under
the checked group-scheme comparisons. Identification as the kernel
of the quotient projection is a separate obligation.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralChosenScalarSquare
open SpinMuTwoGeneralChosenGroupIso SpinMuTwoGeneralFunctor
open SpinMuTwoGroupMap SpinMuTwoHopfPresentation
open SpinMuTwoGeneralOriginalHopfProjection
open SpinMuTwoGeneralCandidateHopf
open SpinMuTwoGeneralScalarCoinvariantTrivial
open SpinMuTwoGeneralCandidateBigFppfGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F :=
  AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- The chosen Hopf μ₂ as an absolute group scheme. -/
noncomputable def chosenMuTwoAbsoluteGroup : Grp Scheme.{0} :=
  E.functor.mapGrp.obj (F.obj muTwoHopfObj)

/-- The chosen Hopf μ₂ inclusion into Spin as an absolute group-scheme map. -/
noncomputable def chosenScalarAbsoluteMap :
    chosenMuTwoAbsoluteGroup ⟶ spinAbsoluteGroup M :=
  E.functor.mapGrp.map (F.map (scalarHopfQ M).op)

/-- The chosen scalar inclusion composes trivially with the
coinvariant candidate projection as a group-scheme morphism. -/
theorem chosenScalarAbsoluteMap_comp_projection :
    chosenScalarAbsoluteMap M ≫ candidateAbsoluteProjection M = 0 := by
  change E.functor.mapGrp.map (F.map (scalarHopfQ M).op) ≫
    E.functor.mapGrp.map (F.map (candidateHopfToSpin M).op) = 0
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp,
    candidateHopfToSpin_comp_scalarHopfQ M]
  have hzero : F.map
      (CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom ℤ muTwoHopfObj.unop).comp
          (Bialgebra.counitBialgHom ℤ (candidateHopfObj M)))).op = 0 := by
    apply (Grp.forget _).map_injective
    apply (Over.forget _).map_injective
    change Spec.map (CommRingCat.ofHom
        ((Bialgebra.unitBialgHom ℤ muTwoHopfObj.unop).comp
          (Bialgebra.counitBialgHom ℤ (candidateHopfObj M))).toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ muTwoHopfObj.unop)) ≫
        Spec.map (CommRingCat.ofHom
          (Bialgebra.counitAlgHom ℤ (candidateHopfObj M)).toRingHom)
    rw [← Spec.map_comp]
    rfl
  rw [hzero]
  simp

/-- The chosen μ₂ represented group sheaf on the big fppf site. -/
noncomputable def chosenMuTwoBigFppfGroup :=
  bigFppfYonedaGroup.obj chosenMuTwoAbsoluteGroup

/-- The chosen scalar subgroup map on big-fppf group sheaves. -/
noncomputable def chosenScalarBigFppfMap :
    chosenMuTwoBigFppfGroup ⟶ spinBigFppfGroup M :=
  bigFppfYonedaGroup.map (chosenScalarAbsoluteMap M)

/-- The chosen scalar μ₂ inclusion composes trivially with the
candidate projection on the big fppf site. -/
theorem chosenScalarBigFppfMap_comp_projection :
    chosenScalarBigFppfMap M ≫ candidateBigFppfProjection M = 0 := by
  change bigFppfYonedaGroup.map (chosenScalarAbsoluteMap M) ≫
    bigFppfYonedaGroup.map (candidateAbsoluteProjection M) = 0
  rw [← Functor.map_comp, chosenScalarAbsoluteMap_comp_projection M]
  letI : (bigFppfYonedaGroup).Full := by
    unfold bigFppfYonedaGroup
    infer_instance
  exact (bigFppfYonedaGroup).map_zero _ _

/-- The original represented μ₂ group sheaf on the big fppf site. -/
noncomputable def originalMuTwoBigFppfGroup :=
  bigFppfYonedaGroup.obj muTwoGrp

/-- The original matrix-form Spin group sheaf on the big fppf site. -/
noncomputable def originalSpinBigFppfGroup :=
  bigFppfYonedaGroup.obj (spinGrpQ M)

/-- The original represented scalar inclusion as a big-fppf group-sheaf map. -/
noncomputable def originalScalarBigFppfMap :
    originalMuTwoBigFppfGroup ⟶ originalSpinBigFppfGroup M :=
  bigFppfYonedaGroup.map (scalarGrpHomQ M)

/-- The chosen and original scalar maps agree as big-fppf group-sheaf
morphisms under the checked group-scheme isomorphisms. -/
theorem scalarBigFppfSquare :
    chosenScalarBigFppfMap M ≫
        (bigFppfYonedaGroup.mapIso (chosenHopfToSpinGrpQIso M)).hom =
      (bigFppfYonedaGroup.mapIso chosenHopfMuTwoToMuTwoGrpIso).hom ≫
        originalScalarBigFppfMap M := by
  change bigFppfYonedaGroup.map
      (E.functor.mapGrp.map (F.map (scalarHopfQ M).op)) ≫
        bigFppfYonedaGroup.map (chosenHopfToSpinGrpQIso M).hom =
      bigFppfYonedaGroup.map chosenHopfMuTwoToMuTwoGrpIso.hom ≫
        bigFppfYonedaGroup.map (scalarGrpHomQ M)
  rw [← Functor.map_comp, ← Functor.map_comp, chosenScalarSquare M]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenMuTwoAbsoluteGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenScalarAbsoluteMap
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenScalarAbsoluteMap_comp_projection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenMuTwoBigFppfGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenScalarBigFppfMap
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.chosenScalarBigFppfMap_comp_projection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.originalScalarBigFppfMap
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar.scalarBigFppfSquare

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar
