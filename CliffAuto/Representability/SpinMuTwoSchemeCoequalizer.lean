import CliffAuto.Representability.SpinMuTwoAffineCoequalizer
import CliffAuto.Representability.SpinMuTwoGaloisMap
import CliffAuto.Representability.SpinMuTwoCanonicalInjective
import CliffAuto.Representability.SpinMuTwoCoinvariantFppfCover
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois

/-!
# The scalar quotient candidate coequalizes the action among all schemes

For the chosen matrix-form `Q` model of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the scalar Hopf–Galois canonical map is
bijective and Spin coordinates are faithfully flat over their scalar
coinvariants. Tau Ceti's Hopf–Galois descent theorem therefore makes
the affine coinvariant spectrum a categorical quotient of the scalar
action relation in the full category of schemes, not only for affine
targets. This does not yet identify the fppf quotient *sheaf* or equip
the quotient candidate with a group-scheme structure.
-/

open AlgebraicGeometry CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoSchemeCoequalizer

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoQuotientComoduleAlgebra
open SpinMuTwoCanonicalInjective SpinMuTwoGaloisMap

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The candidate quotient projection is a regular and hence effective
epimorphism in schemes, using its checked fppf cover property. -/
theorem projection_regularEpi :
    IsRegularEpi (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  have h := SpinMuTwoCoinvariantFppfCover.projection_fppfCover M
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
      scalarComoduleAlgebra M
    algebraMap (Coinvariants M) (SpinCoord M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  rw [scalar_coinvariants_eq]
  exact b.property

/-- Every scalar-invariant morphism from the chosen matrix-form Spin
scheme to an arbitrary scheme factors uniquely through the affine
coinvariant candidate. The source theorem's full fppf sheaf and
arbitrary-form conclusions remain separate obligations. -/
theorem existsUnique_schemeFactor {Z : Scheme}
    (f : Spec (CommRingCat.of (SpinCoord M)) ⟶ Z)
    (hf : Spec.map (CommRingCat.ofHom (actionTarget M)) ≫ f =
      Spec.map (CommRingCat.ofHom (actionSource M)) ≫ f) :
    ∃! g : Spec (CommRingCat.of (Coinvariants M)) ⟶ Z,
      Spec.map (CommRingCat.ofHom
        (algebraMap (Coinvariants M) (SpinCoord M))) ≫ g = f := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  letI : Module.FaithfullyFlat (Coinvariants M) (SpinCoord M) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact SpinMuTwoCoinvariantFaithfullyFlat.spin_faithfullyFlat_coinvariants M
  have hbij : Function.Bijective
      (ComoduleAlgebra.galoisMap (B := Coinvariants M) (coinvariant_mem M)) := by
    rw [scalar_galoisMap_eq_canonicalMap]
    exact scalar_canonicalMap_bijective M
  have hact :
      Spec.map (CommRingCat.ofHom
        (ComoduleAlgebra.coactAlgHom ℤ (ScalarCoord M) (SpinCoord M)).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f := by
    have ht :
        (ComoduleAlgebra.coactAlgHom ℤ (ScalarCoord M) (SpinCoord M)).toRingHom =
          actionTarget M := by
      ext x
      change SpinMuTwoActionTarget.mapQuot M
        (SpinMuTwoActionTarget.comulMap M x) = (actionTarget M) x
      rw [SpinMuTwoActionTarget.actionTarget_eq]
      rfl
    rw [ht]
    exact hf
  exact TauCeti.ComoduleAlgebra.existsUnique_SpecMap_comp_eq
    (coinvariant_mem M) hbij f hact

#print axioms CliffAuto.Representability.SpinMuTwoSchemeCoequalizer.existsUnique_schemeFactor
#print axioms CliffAuto.Representability.SpinMuTwoSchemeCoequalizer.projection_regularEpi
#print axioms CliffAuto.Representability.SpinMuTwoSchemeCoequalizer.projection_effectiveEpi

end CliffAuto.Representability.SpinMuTwoSchemeCoequalizer
