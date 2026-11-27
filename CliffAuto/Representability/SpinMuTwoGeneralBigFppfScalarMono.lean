import CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalar
import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The scalar inclusion is monic on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the original
scalar μ₂ morphism is a monomorphism of big-fppf group sheaves. This
follows from its checked closed immersion of group schemes. The
chosen-coordinate transfer uses the checked comparison square.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalarMono

open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralGroupMapUnderlying
open SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralChosenScalarSquare
open SpinMuTwoGeneralChosenGroupIso

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The original scalar closed immersion induces a monomorphism of
big-fppf group sheaves. -/
theorem originalScalarBigFppfMap_mono :
    Mono (originalScalarBigFppfMap M) := by
  have hclosed : IsClosedImmersion (scalarGrpHomQ M).hom.hom :=
    scalarGrpHomQ_isClosedImmersion M
  letI : Mono (scalarGrpHomQ M).hom.hom :=
    ((IsClosedImmersion.iff_isFinite_and_mono _).mp hclosed).2
  letI : Mono ((Scheme.fppfTopology).uliftYoneda.{1}.map
      (scalarGrpHomQ M).hom.hom) := inferInstance
  apply (Grp.forget _).mono_of_mono_map
  change Mono ((Scheme.fppfTopology).uliftYoneda.{1}.map
    (scalarGrpHomQ M).hom.hom)
  infer_instance

/-- The chosen Hopf-coordinate scalar inclusion is monic on the big fppf site. -/
theorem chosenScalarBigFppfMap_mono :
    Mono (chosenScalarBigFppfMap M) := by
  let eSpin := bigFppfYonedaGroup.mapIso (chosenHopfToSpinGrpQIso M)
  let eMu := bigFppfYonedaGroup.mapIso chosenHopfMuTwoToMuTwoGrpIso
  have hmu : Mono eMu.hom := by
    letI : IsIso eMu.hom := eMu.isIso_hom
    infer_instance
  have hcomp : Mono (chosenScalarBigFppfMap M ≫ eSpin.hom) := by
    change Mono (chosenScalarBigFppfMap M ≫
      (bigFppfYonedaGroup.mapIso (chosenHopfToSpinGrpQIso M)).hom)
    rw [scalarBigFppfSquare M]
    change Mono (eMu.hom ≫ originalScalarBigFppfMap M)
    exact mono_comp' hmu (originalScalarBigFppfMap_mono M)
  letI : Mono (chosenScalarBigFppfMap M ≫ eSpin.hom) := hcomp
  exact mono_of_mono (chosenScalarBigFppfMap M) eSpin.hom

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalarMono.originalScalarBigFppfMap_mono
#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalarMono.chosenScalarBigFppfMap_mono

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfScalarMono
