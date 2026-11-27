import CliffAuto.Representability.SpinMuTwoGeneralFunctor
import CliffAuto.Representability.SpinMuTwoCoord
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Scalar μ₂ coordinates for a general finite free Clifford family

The natural scalar point of an arbitrary `CliffFamily` determines its
coordinate-ring map into the standard μ₂ coordinate algebra. Applying this
to `CFq M` covers arbitrary integral matrix forms on finite free modules.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Polynomial

namespace CliffAuto.Representability.SpinMuTwoGeneralCoord

open CliffAuto.Representability
open SpinMuTwoCoord

/-- The scalar coordinate map for the represented Spin group of any finite
free Clifford family. -/
noncomputable def scalarCoordHomCF (CF : CliffFamily.{0}) :
    coordRing (CF.spinPolys CF.idElem) ⟶ CommRingCat.of MuTwoCoord :=
  (CF.spinIso.inv.app (CommRingCat.of MuTwoCoord))
    (CF.muTwo MuTwoCoord universalRoot)

/-- Evaluation of the generic scalar coordinate map at the universal μ₂
point recovers the scalar Spin point. -/
theorem scalarCoordHomCF_universal (CF : CliffFamily.{0}) :
    (CF.spinIso.hom.app (CommRingCat.of MuTwoCoord))
      (scalarCoordHomCF CF) = CF.muTwo MuTwoCoord universalRoot := by
  let e := (CF.spinIso.app (CommRingCat.of MuTwoCoord)).toEquiv
  change e (e.symm (CF.muTwo MuTwoCoord universalRoot)) = _
  exact e.apply_symm_apply _

/-- Base change of the universal scalar point gives the generic scalar
coordinate map on any coefficient ring. -/
theorem scalarCoordHomCF_baseChange (CF : CliffFamily.{0})
    {R : Type} [CommRing R] (f : MuTwoCoord →+* R) :
    (CF.spinIso.hom.app (CommRingCat.of R))
      (scalarCoordHomCF CF ≫ CommRingCat.ofHom f) =
        CF.spinMap f (CF.muTwo MuTwoCoord universalRoot) := by
  let F : CommRingCat.of MuTwoCoord ⟶ CommRingCat.of R := CommRingCat.ofHom f
  have h := ConcreteCategory.congr_hom (CF.spinIso.hom.naturality F)
    (scalarCoordHomCF CF)
  simp [F] at h
  rw [scalarCoordHomCF_universal CF] at h
  exact h

private noncomputable def E (CF : CliffFamily.{0}) := CF.spinPolys CF.idElem

/-- The empty blade coordinate maps to the universal root of unity for any
finite free Clifford family. -/
theorem scalarCoordHomCF_empty (CF : CliffFamily.{0}) :
    (scalarCoordHomCF CF).hom
      (ULift.up (Ideal.Quotient.mk (zeroIdeal (E CF)) (MvPolynomial.X ∅))) =
      (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) := by
  have h := congrArg (fun x => CF.coord MuTwoCoord x.1 ∅)
    (scalarCoordHomCF_universal CF)
  have hcoord : CF.coord MuTwoCoord
      ((CF.spinIso.hom.app (CommRingCat.of MuTwoCoord))
        (scalarCoordHomCF CF)).1 ∅ =
      (scalarCoordHomCF CF).hom
        (ULift.up (Ideal.Quotient.mk (zeroIdeal (E CF)) (MvPolynomial.X ∅))) := by
    let e := zeroLocusEquiv (E CF) (X := CF.spinSub MuTwoCoord)
      (fun x => CF.coord MuTwoCoord x.1)
      (fun x y h => Subtype.ext (CF.coord_injective MuTwoCoord h))
      (fun x => (CF.mem_glgSpin_iff_coord x.1).1 x.2)
      (fun c hc => ⟨⟨CF.elt MuTwoCoord c, by
        change CF.elt MuTwoCoord c ∈ glgSpin (CF.Q MuTwoCoord)
        rw [CF.mem_glgSpin_iff_coord, CF.coord_elt]
        exact hc⟩, CF.coord_elt MuTwoCoord c⟩)
    let z := homEquiv (E CF) MuTwoCoord (scalarCoordHomCF CF).hom
    change (e (e.symm z)).1 ∅ = z.1 ∅
    exact congrArg (fun x => x.1 ∅) (e.apply_symm_apply z)
  rw [hcoord] at h
  change _ = CF.coord MuTwoCoord
    (algebraMap MuTwoCoord (CF.C MuTwoCoord)
      (((universalRoot : MuTwoCoordˣ) : MuTwoCoord))) ∅ at h
  simpa [CF.coord_algebraMap] using h

set_option maxHeartbeats 1000000 in
/-- The scalar μ₂ coordinate map is surjective for every finite free
Clifford family, including the family of any integral matrix form. -/
theorem scalarCoordHomCF_surjective (CF : CliffFamily.{0}) :
    Function.Surjective (scalarCoordHomCF CF).hom := by
  let e := TauCeti.RootsOfUnityGroup.adjoinRootEquiv (R := ℤ) 2
  have hgen : Algebra.adjoin ℤ
      ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
        Set MuTwoCoord) = ⊤ := by
    calc
      Algebra.adjoin ℤ
          ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
            Set MuTwoCoord) =
          (Algebra.adjoin ℤ {AdjoinRoot.root (Polynomial.X ^ 2 - 1 : ℤ[X])}).map
            e.toAlgHom := by
        rw [AlgHom.map_adjoin_singleton]
        change _ = Algebra.adjoin ℤ
          {e (AdjoinRoot.root (X ^ 2 - 1 : ℤ[X]))}
        rw [TauCeti.RootsOfUnityGroup.adjoinRootEquiv_root]
      _ = ⊤ := by
        rw [AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top]
        exact (AlgHom.range_eq_top e.toAlgHom).2 e.surjective
  let f : (coordRing (CF.spinPolys CF.idElem) : Type) →ₐ[ℤ] MuTwoCoord :=
    { (scalarCoordHomCF CF).hom with
      commutes' := by
        intro n
        exact map_intCast (scalarCoordHomCF CF).hom n }
  have hf : Function.Surjective f := by
    apply (AlgHom.range_eq_top f).1
    have hroot : ∃ x, (scalarCoordHomCF CF).hom x =
        (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) :=
      ⟨_, scalarCoordHomCF_empty CF⟩
    have hle : Algebra.adjoin ℤ
        ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
          Set MuTwoCoord) ≤ f.range := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      obtain ⟨x, hx⟩ := hroot
      refine ⟨x, ?_⟩
      change (scalarCoordHomCF CF).hom x =
        MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)
      rw [hx]
      exact SpinMuTwoRoot.universalRoot_eq_generator
    rw [hgen] at hle
    exact le_antisymm le_top hle
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, hx⟩

/-- The underlying scalar μ₂ scheme map is a closed immersion for any
finite free Clifford family. -/
theorem scalarSpecMapCF_isClosedImmersion (CF : CliffFamily.{0}) :
    IsClosedImmersion (Spec.map (scalarCoordHomCF CF)) :=
  IsClosedImmersion.spec_of_surjective _ (scalarCoordHomCF_surjective CF)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarCoordHomCF
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarCoordHomCF_universal
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarCoordHomCF_baseChange
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarCoordHomCF_empty
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarCoordHomCF_surjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoord.scalarSpecMapCF_isClosedImmersion

end CliffAuto.Representability.SpinMuTwoGeneralCoord
