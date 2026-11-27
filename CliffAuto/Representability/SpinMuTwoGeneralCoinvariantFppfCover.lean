import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation

/-!
# The generic affine coinvariant candidate is covered fppf by Spin

For every integral matrix form `CFq M`, the coordinate inclusion from
classified scalar coinvariants into Spin is faithfully flat and
finitely presented. Its affine spectrum map is therefore an fppf
cover. Identifying the candidate with the quotient sheaf in
`thm:short-exact-sequence` (auto-tex L3594–L3614) remains separate.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

/-- The coordinate map of the generic candidate affine quotient is
an fppf covering ring map. -/
theorem coinvariantMapQ_fppf :
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)).FaithfullyFlat ∧
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)).FinitePresentation :=
  ⟨SpinMuTwoGeneralCoinvariantFaithfullyFlat.spin_faithfullyFlat_coinvariants M,
    SpinMuTwoGeneralCoinvariantPresentation.coinvariantMapQ_finitePresentation M⟩

/-- The generic candidate projection from Spin to the spectrum of
scalar coinvariants is surjective, flat, and locally finitely presented. -/
theorem projectionQ_fppfCover :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) ∧
    Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
  have h := coinvariantMapQ_fppf M
  have hflat :
      Flat (Spec.map (CommRingCat.ofHom
        (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) ∧
      Surjective (Spec.map (CommRingCat.ofHom
        (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
    rw [flat_and_surjective_SpecMap_iff]
    exact h.1
  exact ⟨hflat.2, hflat.1,
    SpinMuTwoGeneralCoinvariantPresentation.projectionQ_locallyOfFinitePresentation M⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover.coinvariantMapQ_fppf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover.projectionQ_fppfCover

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover
