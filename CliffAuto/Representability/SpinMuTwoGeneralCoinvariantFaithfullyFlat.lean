import CliffAuto.Representability.SpinMuTwoGeneralOddWeightProjective
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Faithful flatness of the generic matrix-form scalar quotient candidate

For every integral matrix form, the even and odd scalar weights split chosen Spin coordinates
over its classified coinvariants. The odd weight is finite projective,
so the whole coordinate ring is projective and flat. Its already
checked integral surjection on prime spectra then gives faithful
flatness. This concerns the candidate affine projection for
`thm:short-exact-sequence` (auto-tex L3594–L3614); it does not yet
identify the affine fppf quotient with that candidate.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdealQ M)
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring
private noncomputable abbrev Odd := SpinMuTwoGeneralOddWeightProjective.oddSubmodule M

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- A subring plus a projective complementary submodule gives a
projective module over the subring. -/
private theorem projective_of_additive_split {A : Type*} [CommRing A]
    (B : Subring A) (P : Submodule B A)
    [Module.Projective B P]
    (hsplit : ∀ a : A, ∃ b : B, ∃ p : P, a = (b : A) + (p : A))
    (hdisjoint : ∀ b : B, ∀ p : P, (b : A) + (p : A) = 0 → b = 0 ∧ p = 0) :
    Module.Projective B A := by
  let g : (B × P) →ₗ[B] A :=
    { toFun := fun x => (x.1 : A) + (x.2 : A)
      map_add' := by
        intro x y
        change ((x.1 + y.1 : B) : A) + ((x.2 + y.2 : P) : A) =
          ((x.1 : A) + (x.2 : A)) + ((y.1 : A) + (y.2 : A))
        simp only [Subring.coe_add, Submodule.coe_add]
        abel
      map_smul' := by
        intro r x
        change ((r • x.1 : B) : A) + ((r • x.2 : P) : A) =
          r • ((x.1 : A) + (x.2 : A))
        simp only [Subring.coe_mul, Submodule.coe_smul, Subring.smul_def,
          smul_eq_mul, mul_add] }
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, p, ha⟩ := hsplit a
    exact ⟨(b, p), ha.symm⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have hz : (((x.1 - y.1 : B) : A) + (((x.2 - y.2 : P) : A))) = 0 := by
      change (x.1 : A) + (x.2 : A) = (y.1 : A) + (y.2 : A) at hxy
      change ((x.1 : A) - (y.1 : A)) + ((x.2 : A) - (y.2 : A)) = 0
      calc
        ((x.1 : A) - (y.1 : A)) + ((x.2 : A) - (y.2 : A)) =
            ((x.1 : A) + (x.2 : A)) - ((y.1 : A) + (y.2 : A)) := by abel
        _ = 0 := sub_eq_zero.mpr hxy
    obtain ⟨hb, hp⟩ := hdisjoint (x.1 - y.1) (x.2 - y.2) hz
    exact Prod.ext (sub_eq_zero.mp hb) (sub_eq_zero.mp hp)
  letI : Module.Projective B (B × P) := inferInstance
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)

set_option maxRecDepth 2048 in
/-- Generic matrix-form Spin coordinates are projective over the
classified scalar μ₂ coinvariant ring. -/
theorem spin_projective_coinvariants :
    Module.Projective (Coinvariants M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  letI : Module.Projective (Coinvariants M) (Odd M) :=
    (SpinMuTwoGeneralOddWeightProjective.spin_odd_finite_projective M).2
  apply projective_of_additive_split (Coinvariants M) (Odd M)
  · intro a
    let e := Comodule.weightProj ℤ G (SpinCoord M) 1 a
    let o := Comodule.weightProj ℤ G (SpinCoord M) σ a
    have he : e ∈ Coinvariants M :=
      (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M e).2
        (Comodule.weightProj_mem_weightSpace 1 a)
    have ho : o ∈ Odd M := by
      change o ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ
      exact Comodule.weightProj_mem_weightSpace σ a
    exact ⟨⟨e, he⟩, ⟨o, ho⟩,
      (SpinMuTwoWeightTwo.even_add_odd (SpinCoord M) a).symm⟩
  · intro b p hbp
    have hb : (b : SpinCoord M) ∈ Comodule.weightSpace ℤ G (SpinCoord M) 1 :=
      (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M (b : SpinCoord M)).1
        b.property
    have hp : (p : SpinCoord M) ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ := by
      change (p : SpinCoord M) ∈ Odd M
      exact p.property
    have hproj := congrArg (Comodule.weightProj ℤ G (SpinCoord M) 1) hbp
    have hbzero : (b : SpinCoord M) = 0 := by
      simpa only [map_add, Comodule.weightProj_of_mem hb,
        Comodule.weightProj_of_mem_of_ne TauCeti.one_ne_ofAdd_one hp,
        add_zero, map_zero] using hproj
    have bzero : b = 0 := Subtype.ext hbzero
    have hpzero : (p : SpinCoord M) = 0 := by simpa [bzero] using hbp
    exact ⟨bzero, Subtype.ext hpzero⟩

set_option maxRecDepth 2048 in
/-- The candidate affine scalar quotient projection is finite and
faithfully flat on coordinate rings. -/
theorem spin_faithfullyFlat_coinvariants :
    (algebraMap (Coinvariants M) (SpinCoord M)).FaithfullyFlat := by
  letI : Module.Projective (Coinvariants M) (SpinCoord M) :=
    spin_projective_coinvariants M
  letI : Module.Flat (Coinvariants M) (SpinCoord M) := inferInstance
  letI : Algebra.IsIntegral (Coinvariants M) (SpinCoord M) :=
    SpinMuTwoGeneralActionCoinvariants.spinIntegralQ_coinvariants M
  have hinj : Function.Injective (algebraMap (Coinvariants M) (SpinCoord M)) := by
    intro x y h
    exact Subtype.ext h
  letI : FaithfulSMul (Coinvariants M) (SpinCoord M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.of_comap_surjective
    (Algebra.IsIntegral.comap_surjective _ _)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat.spin_projective_coinvariants
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat.spin_faithfullyFlat_coinvariants

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFaithfullyFlat
