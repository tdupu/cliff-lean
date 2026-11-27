import CliffAuto.Representability.SpinMuTwoGeneralActionTarget
import CliffAuto.Representability.SpinMuTwoGeneralGaloisSurjective
import CliffAuto.Representability.SpinMuTwoGeneralCanonicalInjective
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois

/-!
# The scalar quotient candidate coequalizes the action among all schemes

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the scalar Hopf–Galois canonical map is
bijective and Spin coordinates are faithfully flat over their scalar
coinvariants. Tau Ceti's Hopf–Galois descent theorem therefore makes
the affine coinvariant spectrum a categorical quotient of the scalar
action relation in the full category of schemes, not only for affine
targets. This does not yet identify the fppf quotient *sheaf* or equip
the quotient candidate with a group-scheme structure.
-/

open AlgebraicGeometry CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralSchemeCoequalizer

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralQuotientComoduleAlgebra
open SpinMuTwoGeneralCanonicalInjective SpinMuTwoGeneralGaloisSurjective

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdealQ M)
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The candidate quotient projection is a regular and hence effective
epimorphism in schemes, using its checked fppf cover property. -/
theorem projection_regularEpi :
    IsRegularEpi (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  have h := SpinMuTwoGeneralCoinvariantFppfCover.projectionQ_fppfCover M
  letI : Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := h.1
  letI : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := h.2.1
  exact isRegularEpi_of_flat_of_surjective_of_isAffine _

/-- The fppf candidate projection is an effective epimorphism of schemes. -/
theorem projection_effectiveEpi :
    EffectiveEpi (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  letI : IsRegularEpi (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := projection_regularEpi M
  exact (IsRegularEpi.getStruct _).effectiveEpi

private theorem coinvariant_mem (b : Coinvariants M) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebraQ M
    algebraMap (Coinvariants M) (SpinCoord M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebraQ M
  rw [scalar_coinvariantsQ_eq]
  exact b.property

/-- Every scalar-invariant morphism from the integral matrix-form Spin
scheme to an arbitrary scheme factors uniquely through the affine
coinvariant candidate. The source theorem's full fppf sheaf and
arbitrary-form conclusions remain separate obligations. -/
theorem existsUnique_schemeFactor {Z : Scheme}
    (f : Spec (CommRingCat.of (SpinCoord M)) ⟶ Z)
    (hf : Spec.map (CommRingCat.ofHom (actionTargetQ M)) ≫ f =
      Spec.map (CommRingCat.ofHom (actionSourceQ M)) ≫ f) :
    ∃! g : Spec (CommRingCat.of (Coinvariants M)) ⟶ Z,
      Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M))) ≫ g = f := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebraQ M
  letI : Module.FaithfullyFlat (Coinvariants M) (SpinCoord M) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact SpinMuTwoGeneralCoinvariantFaithfullyFlat.spin_faithfullyFlat_coinvariants M
  have hbij : Function.Bijective
      (ComoduleAlgebra.galoisMap (B := Coinvariants M) (coinvariant_mem M)) := by
    rw [scalar_galoisMapQ_eq_canonicalMap]
    exact scalar_canonicalMap_bijective M
  have hact :
      Spec.map (CommRingCat.ofHom
        (ComoduleAlgebra.coactAlgHom ℤ (ScalarCoord M) (SpinCoord M)).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f := by
    have ht :
        (ComoduleAlgebra.coactAlgHom ℤ (ScalarCoord M) (SpinCoord M)).toRingHom =
          actionTargetQ M := by
      ext x
      change SpinMuTwoGeneralActionTarget.mapQuotQ M
        (SpinMuTwoGeneralActionTarget.comulMapQ M x) = (actionTargetQ M) x
      rw [SpinMuTwoGeneralActionTarget.actionTargetQ_eq]
      rfl
    rw [ht]
    exact hf
  exact TauCeti.ComoduleAlgebra.existsUnique_SpecMap_comp_eq
    (coinvariant_mem M) hbij f hact

#print axioms CliffAuto.Representability.SpinMuTwoGeneralSchemeCoequalizer.existsUnique_schemeFactor
#print axioms CliffAuto.Representability.SpinMuTwoGeneralSchemeCoequalizer.projection_regularEpi
#print axioms CliffAuto.Representability.SpinMuTwoGeneralSchemeCoequalizer.projection_effectiveEpi

end CliffAuto.Representability.SpinMuTwoGeneralSchemeCoequalizer
