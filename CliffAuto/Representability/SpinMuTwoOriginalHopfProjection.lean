import CliffAuto.Representability.SpinMuTwoOriginalAffineGroupReflection
import CliffAuto.Representability.SpinMuTwoCandidateHopf
import CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover

/-!
# Hopf-coordinate projection for the chosen matrix-form scalar quotient

The checked affine group projection from the original Spin Hopf group to the
scalar-coinvariant candidate induces a morphism of commutative Hopf algebras
in the opposite direction.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoOriginalHopfProjection

open SpinMuTwoHopfPresentation
open SpinMuTwoHopfIdeal
open SpinMuTwoCandidateAffineGroup SpinMuTwoCandidateYonedaProjection
open SpinMuTwoCandidateHopf SpinMuTwoOriginalAffineGroupReflection
open SpinMuTwoCoinvariantFppfCover

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev Coinvariants :=
  (scalarIdeal M).coinvariants.toSubring

/-- The affine group projection induces a Hopf-coordinate morphism from the
scalar coinvariant candidate to the original chosen Spin coordinate algebra. -/
noncomputable def candidateHopfToSpin : candidateHopfObj M ⟶ H M := by
  letI : GrpObj (G M) := inferInstance
  letI : GrpObj (candidateAffineObject M) := candidateAffineGrpObj M
  letI : MonObj (G M) := (inferInstance : GrpObj (G M)).toMonObj
  letI : MonObj (candidateAffineObject M) :=
    (candidateAffineGrpObj M).toMonObj
  letI : IsMonHom (affineProjection M) := affineProjection_isMonHom_original M
  exact (commHopfAlgCatEquivCogrpCommAlgCat ℤ).inverse.map
    (op (Grp.ofHom (affineProjection M))) ≫
    (commHopfAlgCatEquivCogrpCommAlgCat ℤ).unitIso.inv.app (H M)

/-- The resulting Hopf morphism is the displayed inclusion of scalar
coinvariant coordinates into the original Spin coordinate ring. -/
theorem candidateHopfToSpin_toAlgHom_eq :
    (candidateHopfToSpin M).hom.toAlgHom =
      ({ toRingHom := algebraMap (Coinvariants M) (H M)
         commutes' := by intro r; simp } : Coinvariants M →ₐ[ℤ] H M) := by
  rfl

/-- The quotient Hopf coordinates embed into the original Spin Hopf
coordinates as the classified scalar coinvariant subring. -/
theorem candidateHopfToSpin_injective :
    Function.Injective (candidateHopfToSpin M).hom := by
  intro x y h
  change (candidateHopfToSpin M).hom.toAlgHom x =
    (candidateHopfToSpin M).hom.toAlgHom y at h
  rw [candidateHopfToSpin_toAlgHom_eq] at h
  exact Subtype.val_injective h

/-- The original Spin Hopf-coordinate projection is faithfully flat and
finitely presented, so its affine spectrum map is an fppf cover. -/
theorem candidateHopfToSpin_fppf :
    (candidateHopfToSpin M).hom.toAlgHom.toRingHom.FaithfullyFlat ∧
      (candidateHopfToSpin M).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [candidateHopfToSpin_toAlgHom_eq]
  exact coinvariantMap_fppf M

#print axioms CliffAuto.Representability.SpinMuTwoOriginalHopfProjection.candidateHopfToSpin
#print axioms CliffAuto.Representability.SpinMuTwoOriginalHopfProjection.candidateHopfToSpin_toAlgHom_eq
#print axioms CliffAuto.Representability.SpinMuTwoOriginalHopfProjection.candidateHopfToSpin_injective
#print axioms CliffAuto.Representability.SpinMuTwoOriginalHopfProjection.candidateHopfToSpin_fppf

end CliffAuto.Representability.SpinMuTwoOriginalHopfProjection
