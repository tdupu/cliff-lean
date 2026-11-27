import CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPointFibers
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic

/-!
# Descending the scalar coinvariant candidate to cosets

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the affine-point map to the scalar
coinvariant candidate is invariant under the classified scalar
subgroup. It therefore descends to the affine fppf quotient sheaf.
This does not establish that the descended map is an isomorphism.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetDescent

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralCoinvariantPointFibers

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule

private noncomputable def candidateInclusion :
    Coinvariants M →ₐ[ℤ] SpinCoord M :=
  { toRingHom := algebraMap (Coinvariants M) (SpinCoord M)
    commutes' := by intro r; simp }

/-- The candidate point map is constant on right scalar cosets. -/
theorem candidateProjection_invariant
    (A : ((CommAlgCat.{0} ℤ)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := ℤ) (H := SpinCoord M) A.unop.unop)
    (n : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (spinHopfObjQ M).unop (scalarIdealQ M) A.unop.unop) :
    (candidateProjection M).app A (ULift.up (g * n.val)) =
      (candidateProjection M).app A (ULift.up g) := by
  obtain ⟨k, hk⟩ := n.property
  have hring := (eq_coinvariants_iff_exists_scalar M A.unop.unop g (g * n.val)).mpr
    ⟨k, by rw [hk]⟩
  have halg : (g * n.val).ofConv.comp (candidateInclusion M) =
      g.ofConv.comp (candidateInclusion M) := by
    apply AlgHom.ext
    intro z
    exact congrArg (fun f : (scalarIdealQ M).coinvariants →+* A.unop.unop => f z)
      hring.symm
  change ULift.up (CommAlgCat.ofHom
      ((g * n.val).ofConv.comp (candidateInclusion M))).op =
    ULift.up (CommAlgCat.ofHom (g.ofConv.comp (candidateInclusion M))).op
  exact congrArg (fun φ => ULift.up (CommAlgCat.ofHom φ).op) halg

/-- The candidate sheaf receives a map from the scalar fppf coset sheaf. -/
noncomputable def quotientToCandidate :
    CommHopfAlgCat.fppfHomogeneousQuotient
        (spinHopfObjQ M).unop (scalarIdealQ M) ⟶
      candidateSheaf M :=
  (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv
    (spinHopfObjQ M).unop (scalarIdealQ M) (candidateSheaf M)).symm
      ⟨candidateProjection M, candidateProjection_invariant M⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetDescent.candidateProjection_invariant
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetDescent.quotientToCandidate

end CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetDescent
