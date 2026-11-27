import CliffAuto.Representability.SpinMuTwoAffineUniversal
import CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover

/-!
# Affine coequalizer of the scalar action relation

For matrix-form `Q` in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the affine spectrum of the scalar coinvariant ring
coequalizes the two maps of the scalar action relation. Its universal
property holds for affine scheme targets. This does not by itself
identify the candidate with the fppf quotient sheaf, whose points
include descent data over nonaffine test schemes.
-/

open AlgebraicGeometry CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoAffineCoequalizer

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionCoinvariants
open SpinMuTwoAffineUniversal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants.toSubring

/-- The coordinate map of the affine quotient candidate. -/
noncomputable def projection :
    Spec (CommRingCat.of (SpinCoord M)) ⟶ Spec (CommRingCat.of (Coinvariants M)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Coinvariants M) (SpinCoord M)))

/-- The scalar source and target agree after projection to the affine
coinvariant candidate. -/
theorem projection_equalizes :
    Spec.map (CommRingCat.ofHom (actionSource M)) ≫ projection M =
      Spec.map (CommRingCat.ofHom (actionTarget M)) ≫ projection M := by
  simp only [projection, ← Spec.map_comp]
  apply Spec.map_inj.mpr
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro b
  have hb : (b : SpinCoord M) ∈
      (actionSource M).eqLocus (actionTarget M) := by
    rw [actionEqLocus_eq_coinvariants M]
    exact b.property
  change (actionSource M) (b : SpinCoord M) =
    (actionTarget M) (b : SpinCoord M)
  exact RingHom.mem_eqLocus.mp hb

/-- Every invariant map from matrix-form Spin to an affine scheme
factors uniquely through the affine coinvariant candidate. -/
theorem existsUnique_affineFactor (T : CommRingCat)
    (f : Spec (CommRingCat.of (SpinCoord M)) ⟶ Spec T)
    (hf : Spec.map (CommRingCat.ofHom (actionSource M)) ≫ f =
      Spec.map (CommRingCat.ofHom (actionTarget M)) ≫ f) :
    ∃! g : Spec (CommRingCat.of (Coinvariants M)) ⟶ Spec T,
      projection M ≫ g = f := by
  obtain ⟨r, rfl⟩ := Spec.map_surjective f
  have hrr : r ≫ CommRingCat.ofHom (actionSource M) =
      r ≫ CommRingCat.ofHom (actionTarget M) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp] using hf
  have hr : (actionSource M).comp r.hom = (actionTarget M).comp r.hom :=
    congrArg CommRingCat.Hom.hom hrr
  obtain ⟨s, hs, huniq⟩ := existsUnique_coinvariantFactor M r.hom hr
  refine ⟨Spec.map (CommRingCat.ofHom s), ?_, ?_⟩
  · simp only [projection, ← Spec.map_comp]
    apply Spec.map_inj.mpr
    apply CommRingCat.Hom.ext
    exact hs
  · intro g hg
    obtain ⟨t, rfl⟩ := Spec.map_surjective g
    apply congrArg Spec.map
    apply CommRingCat.Hom.ext
    apply huniq
    have htr : t ≫ CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M)) = r := by
      apply Spec.map_injective
      simpa only [projection, Spec.map_comp] using hg
    exact congrArg CommRingCat.Hom.hom htr

#print axioms CliffAuto.Representability.SpinMuTwoAffineCoequalizer.projection_equalizes
#print axioms CliffAuto.Representability.SpinMuTwoAffineCoequalizer.existsUnique_affineFactor

end CliffAuto.Representability.SpinMuTwoAffineCoequalizer
