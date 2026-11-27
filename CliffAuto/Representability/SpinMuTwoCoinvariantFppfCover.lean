import CliffAuto.Representability.SpinMuTwoCoinvariantFaithfullyFlat
import CliffAuto.Representability.SpinMuTwoCoinvariantPresentation

/-!
# The affine coinvariant candidate is covered fppf by Spin

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the coordinate inclusion from the
classified scalar coinvariants into Spin is faithfully flat and
finitely presented. Its affine spectrum map is therefore an fppf
cover. Representability of the quotient sheaf still needs a
compatible quotient group structure and descent comparison.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants.toSubring

/-- The coordinate map of the candidate affine quotient is an fppf
covering ring map. -/
theorem coinvariantMap_fppf :
    (algebraMap (Coinvariants M) (SpinCoord M)).FaithfullyFlat ∧
      (algebraMap (Coinvariants M) (SpinCoord M)).FinitePresentation :=
  ⟨SpinMuTwoCoinvariantFaithfullyFlat.spin_faithfullyFlat_coinvariants M,
    SpinMuTwoCoinvariantPresentation.coinvariantMap_finitePresentation M⟩

/-- The candidate projection from Spin to the affine spectrum of the
scalar coinvariant ring is surjective, flat, and locally finitely
presented. -/
theorem projection_fppfCover :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) ∧
    Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  have h := coinvariantMap_fppf M
  have hflat :
      Flat (Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M)))) ∧
      Surjective (Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M)))) := by
    rw [flat_and_surjective_SpecMap_iff]
    exact h.1
  exact ⟨hflat.2, hflat.1,
    SpinMuTwoCoinvariantPresentation.projection_locallyOfFinitePresentation M⟩

#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover.coinvariantMap_fppf
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover.projection_fppfCover

end CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover
