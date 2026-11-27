import CliffAuto.Arithmeticity.ProperDiscontinuity
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The homogeneous-space part of the arithmetic proper-discontinuity corollary

Target: the unlabelled corollary after `thm:borel-harish-chandra`, auto-tex
L4391–4396. A compact subgroup `K` makes `H → H/K` proper. The left action
of `H` on `H/K` is then proper, and a subgroup discrete in `H` acts properly
discontinuously. Borel–Harish-Chandra supplies discreteness as an external
input at the arithmetic application; no theorem from it is declared as an axiom.

Divergence: `H` is a Hausdorff topological group and `K` is any compact
subgroup. The manuscript assumes a semisimple Lie group and maximal compact
`K`, but these stronger assumptions are not used in the topological step.
-/

open Topology

namespace CliffAuto.Arithmeticity.ProperDiscontinuityQuotient

variable {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H]

/-- For a compact subgroup, the quotient map to right cosets is proper. -/
theorem quotientMk_isProperMap (K : Subgroup H) (hK : IsCompact (K : Set H)) :
    IsProperMap (QuotientGroup.mk : H → H ⧸ K) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, ?_, ?_⟩
  · intro s hs
    apply (QuotientGroup.isQuotientMap_mk K).isCoinducing.isClosed_preimage.mp
    rw [QuotientGroup.preimage_image_mk_eq_mul K s]
    exact hs.mul_right_of_isCompact hK
  · intro y
    refine Quotient.inductionOn y ?_
    intro h
    have hsingle : ({QuotientGroup.mk h} : Set (H ⧸ K)) =
        (QuotientGroup.mk : H → H ⧸ K) '' {h} := by simp
    rw [hsingle, QuotientGroup.preimage_image_mk_eq_mul K]
    simpa [Set.singleton_mul] using
      hK.image (continuous_const_mul h)

/-- The left `H`-action on `H/K` is proper when `K` is compact. -/
theorem quotient_properSMul (K : Subgroup H) (hK : IsCompact (K : Set H)) :
    ProperSMul H (H ⧸ K) := by
  have hq := quotientMk_isProperMap K hK
  have hOrbit : (fun h : H => h • (QuotientGroup.mk (1 : H) : H ⧸ K)) =
      (QuotientGroup.mk : H → H ⧸ K) := by
    funext h
    simp
  rw [← hOrbit] at hq
  exact MulAction.properSMul_of_proper_orbitMap hq

/-- A subgroup discrete in `H` acts properly discontinuously on `H/K`
for compact `K`. This is the second conclusion of the unlabelled
corollary after `thm:borel-harish-chandra` (auto-tex L4391–4393),
given the theorem's discreteness output. -/
theorem quotient_properlyDiscontinuous_of_discrete (Γ K : Subgroup H)
    (hΓ : IsDiscrete (Γ : Set H)) (hK : IsCompact (K : Set H)) :
    ProperlyDiscontinuousSMul Γ (H ⧸ K) := by
  letI : IsClosed (Γ : Set H) := Γ.isClosed_of_isDiscrete hΓ
  letI : ProperSMul H (H ⧸ K) := quotient_properSMul K hK
  letI : DiscreteTopology Γ := isDiscrete_iff_discreteTopology.mp hΓ
  letI : ProperSMul Γ (H ⧸ K) := inferInstance
  refine ⟨?_⟩
  intro A B hA hB
  exact (ProperSMul.isCompact_setOfPred_inter_nonempty hA hB).finite_of_discrete

/-- Arithmetic form of the `H/K` clause, with the discreteness conclusion
of Borel–Harish-Chandra supplied as `hBHC_discrete`. -/
theorem arithmetic_quotient_properlyDiscontinuous (Γ K : Subgroup H)
    (hBHC_discrete : IsArithmetic H Γ → IsDiscrete (Γ : Set H))
    (hArithmetic : IsArithmetic H Γ) (hK : IsCompact (K : Set H)) :
    ProperlyDiscontinuousSMul Γ (H ⧸ K) := by
  exact quotient_properlyDiscontinuous_of_discrete Γ K (hBHC_discrete hArithmetic) hK

/-- Both clauses of `L4581-corollary`, the unlabelled corollary after
`thm:borel-harish-chandra` (auto-tex L4391–4394), conditional on its cited theorem's discreteness
conclusion. A maximal compact subgroup in the source supplies `hK`; the
topological proof only uses compactness. -/
theorem arithmetic_properlyDiscontinuous (Γ K : Subgroup H)
    (hBHC_discrete : IsArithmetic H Γ → IsDiscrete (Γ : Set H))
    (hArithmetic : IsArithmetic H Γ) (hK : IsCompact (K : Set H)) :
    ProperlyDiscontinuousSMul Γ H ∧
      ProperlyDiscontinuousSMul Γ (H ⧸ K) := by
  exact ⟨ProperDiscontinuity.arithmetic_left_properlyDiscontinuous
      Γ hBHC_discrete hArithmetic,
    arithmetic_quotient_properlyDiscontinuous Γ K hBHC_discrete hArithmetic hK⟩

#print axioms CliffAuto.Arithmeticity.ProperDiscontinuityQuotient.quotientMk_isProperMap
#print axioms CliffAuto.Arithmeticity.ProperDiscontinuityQuotient.quotient_properSMul
#print axioms CliffAuto.Arithmeticity.ProperDiscontinuityQuotient.quotient_properlyDiscontinuous_of_discrete
#print axioms CliffAuto.Arithmeticity.ProperDiscontinuityQuotient.arithmetic_quotient_properlyDiscontinuous
#print axioms CliffAuto.Arithmeticity.ProperDiscontinuityQuotient.arithmetic_properlyDiscontinuous

end CliffAuto.Arithmeticity.ProperDiscontinuityQuotient
