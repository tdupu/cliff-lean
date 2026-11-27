import CliffAuto.Representability.SpinMuTwoCoinvariantProjection

/-!
# Affine-target universal property of the scalar coinvariants

For matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the coordinate ring of the candidate
affine quotient is the equalizer of the scalar action source and
target. Every invariant map to an affine target therefore factors
uniquely through it. This does not assert the fppf sheaf quotient
or descent for arbitrary scheme targets.
-/

namespace CliffAuto.Representability.SpinMuTwoAffineUniversal

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionCoinvariants

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants.toSubring

/-- A coordinate map to Spin that is invariant under the chosen scalar
action factors uniquely through the coinvariant subring. -/
theorem existsUnique_coinvariantFactor {T : Type*} [CommRing T]
    (f : T →+* SpinCoord M)
    (hf : (actionSource M).comp f = (actionTarget M).comp f) :
    ∃! g : T →+* Coinvariants M,
      (algebraMap (Coinvariants M) (SpinCoord M)).comp g = f := by
  have hmem (x : T) : f x ∈ Coinvariants M := by
    change f x ∈ (scalarIdeal M).coinvariants.toSubring
    rw [← actionEqLocus_eq_coinvariants M, RingHom.mem_eqLocus]
    simpa only [RingHom.comp_apply] using congrArg (fun k : T →+* actionCoord M => k x) hf
  let g : T →+* Coinvariants M := f.codRestrict (Coinvariants M) hmem
  refine ⟨g, ?_, ?_⟩
  · ext x
    rfl
  · intro h hh
    ext x
    simpa only [RingHom.comp_apply, Algebra.algebraMap_ofSubsemiring_apply, g,
      RingHom.codRestrict_apply] using
      congrArg (fun k : T →+* SpinCoord M => k x) hh

#print axioms CliffAuto.Representability.SpinMuTwoAffineUniversal.existsUnique_coinvariantFactor

end CliffAuto.Representability.SpinMuTwoAffineUniversal
