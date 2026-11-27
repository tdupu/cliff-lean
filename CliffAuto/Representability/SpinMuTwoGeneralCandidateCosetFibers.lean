import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetSurjective
import CliffAuto.Representability.SpinMuTwoGeneralPointwiseQuotientFibers

/-!
# Fibers of the candidate projection and scalar cosets

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), equality under the represented
coinvariant candidate's affine-point projection is equivalent to
equality under the scalar coset presheaf projection. This is a
pointwise comparison, before sheafification.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetFibers

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateSheaf SpinMuTwoGeneralCandidateCosetDescent
open SpinMuTwoGeneralPointwiseQuotientFibers

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule

private noncomputable def candidateInclusion :
    Coinvariants M →ₐ[ℤ] SpinCoord M :=
  { toRingHom := algebraMap (Coinvariants M) (SpinCoord M)
    commutes' := by intro r; simp }

/-- The candidate map and scalar-coset projection have the same
fibers on affine Spin points. -/
theorem candidateProjection_eq_iff_cosetProjection_eq
    (A : ((CommAlgCat.{0} ℤ)ᵒᵖ)ᵒᵖ)
    (g h : HopfAlgebra.points (R := ℤ) (H := SpinCoord M) A.unop.unop) :
    (candidateProjection M).app A (ULift.up g) =
        (candidateProjection M).app A (ULift.up h) ↔
      (CommHopfAlgCat.homogeneousQuotientPresheafProjection
        (spinHopfObjQ M).unop (scalarIdealQ M)).app A (ULift.up g) =
      (CommHopfAlgCat.homogeneousQuotientPresheafProjection
        (spinHopfObjQ M).unop (scalarIdealQ M)).app A (ULift.up h) := by
  have hcoin := eq_coinvariants_iff_eq_quotient M A.unop.unop g h
  constructor
  · intro hc
    change ULift.up (CommAlgCat.ofHom (g.ofConv.comp (candidateInclusion M))).op =
      ULift.up (CommAlgCat.ofHom (h.ofConv.comp (candidateInclusion M))).op at hc
    have hφ : g.ofConv.comp (candidateInclusion M) =
        h.ofConv.comp (candidateInclusion M) := by
      have h1 := ULift.up_inj.mp hc
      have h2 := congrArg Quiver.Hom.unop h1
      exact congrArg CommAlgCat.Hom.hom h2
    have hring :
        g.ofConv.toRingHom.comp
            (algebraMap (scalarIdealQ M).coinvariants (SpinCoord M)) =
          h.ofConv.toRingHom.comp
            (algebraMap (scalarIdealQ M).coinvariants (SpinCoord M)) :=
      congrArg AlgHom.toRingHom hφ
    have hq := hcoin.mp hring
    change ULift.up (QuotientGroup.mk g) = ULift.up (QuotientGroup.mk h)
    exact congrArg ULift.up hq
  · intro hc
    change ULift.up (QuotientGroup.mk g) = ULift.up (QuotientGroup.mk h) at hc
    have hring := hcoin.mpr (ULift.up_inj.mp hc)
    have hφ : g.ofConv.comp (candidateInclusion M) =
        h.ofConv.comp (candidateInclusion M) := by
      apply AlgHom.ext
      intro z
      exact congrArg
        (fun f : (scalarIdealQ M).coinvariants →+* A.unop.unop => f z) hring
    change ULift.up (CommAlgCat.ofHom (g.ofConv.comp (candidateInclusion M))).op =
      ULift.up (CommAlgCat.ofHom (h.ofConv.comp (candidateInclusion M))).op
    exact congrArg (fun φ => ULift.up (CommAlgCat.ofHom φ).op) hφ

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetFibers.candidateProjection_eq_iff_cosetProjection_eq

end CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetFibers
