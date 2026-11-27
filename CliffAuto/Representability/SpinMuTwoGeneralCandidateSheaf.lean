import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantLocalLift
import TauCeti.Algebra.AlgebraicGroup.Fppf.Basic

/-!
# Affine fppf points of the scalar coinvariant candidate

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the coinvariant affine candidate represents
an fppf sheaf on the affine site. Its point map from Spin is locally
surjective, using the checked faithfully flat finite-presentation
base-change lift. The remaining comparison with the scalar quotient
sheaf requires pointwise kernel-pair identification.
-/

open CategoryTheory Opposite WithConv

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCoinvariantLocalLift

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule

private noncomputable def candidateInclusion :
    Coinvariants M →ₐ[ℤ] SpinCoord M :=
  { toRingHom := algebraMap (Coinvariants M) (SpinCoord M)
    commutes' := by intro r; simp }

/-- The sheaf represented by the affine scalar coinvariant candidate. -/
noncomputable def candidateSheaf (M : Matrix (Fin m) (Fin m) ℤ) :
    Sheaf (CommAlgCat.fppfTopology ℤ) (Type 1) :=
  ⟨yoneda.obj (op (CommAlgCat.of ℤ (Coinvariants M))) ⋙ uliftFunctor.{1, 0},
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_comp_uliftFunctor _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))⟩

/-- The map on affine fppf points induced by the candidate projection. -/
noncomputable def candidateProjection :
    HopfAlgebra.pointsPresheaf (spinHopfObjQ M).unop ⋙ uliftFunctor.{1, 0} ⟶
      (candidateSheaf M).obj where
  app A := ↾fun x => ULift.up
    (CommAlgCat.ofHom (x.down.ofConv.comp (candidateInclusion M))).op
  naturality := by
    intro A B f
    ext x
    rfl

/-- Every affine point of the coinvariant candidate lifts fppf-locally
to a matrix-form Spin point. -/
theorem candidateProjection_isLocallySurjective :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology ℤ)
      (candidateProjection M) := by
  constructor
  intro U ⟨s⟩
  obtain ⟨B, φ, z, hflat, hfp, hz⟩ :=
    exists_fppf_local_spin_lift M s.unop.hom
  refine (CommAlgCat.fppfTopology ℤ).superset_covering ?_
    (CommAlgCat.generate_singleton_op_mem_fppfTopology φ hflat hfp)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  refine ⟨ULift.up (toConv z), ?_⟩
  exact congrArg (fun f : Coinvariants M →ₐ[ℤ] B =>
    ULift.up (CommAlgCat.ofHom f).op) hz

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf.candidateSheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf.candidateProjection
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf.candidateProjection_isLocallySurjective

end CliffAuto.Representability.SpinMuTwoGeneralCandidateSheaf
