import CliffAuto.Representability.SpinMuTwoGroupMap

/-!
# Scalar μ₂ on a general finite free Clifford family

This is an unverified draft. It generalizes the checked chosen-big-form
natural transformation to an arbitrary `CliffFamily`, and uses it to produce
the represented scalar subgroup map for `CFq M`, an arbitrary integral
quadratic form on `ℤ^m`.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralFunctor

open SpinMuTwoFunctor
open SpinMuTwoGroupScheme SpinMuTwoGroupMap
open CliffAuto.Representability

/-- The scalar μ₂-point inclusion is natural for any finite free Clifford
family over commutative rings. -/
noncomputable def scalarNatCF (CF : CliffAuto.Representability.CliffFamily.{0}) :
    rootsFunctor ⟶ CF.spinFunctor where
  app R := ConcreteCategory.ofHom (C := GrpCat) (CF.muTwo R)
  naturality := by
    intro R S f
    apply GrpCat.hom_ext
    ext ζ : 1
    apply Subtype.ext
    change
      (algebraMap S (CF.C S)
        (((restrictRootsOfUnity f.hom 2 ζ : rootsOfUnity 2 S) : Sˣ) : S)) =
      (((CF.spinMap f.hom (CF.muTwo R ζ)) : CF.C S))
    rw [CF.muTwo_natural f.hom ζ]
    let ζ₀ : rootsOfUnity 2 R := ζ
    change algebraMap S (CF.C S)
        (((restrictRootsOfUnity f.hom 2 ζ₀ : rootsOfUnity 2 S) : Sˣ) : S) =
      algebraMap S (CF.C S) (f.hom (((ζ₀ : Rˣ) : R)))
    congr 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The arbitrary integral-form Spin group as a represented group scheme. -/
noncomputable def spinGrpQ : Grp Scheme :=
  letI := spinGroupScheme M
  Grp.mk (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))

/-- Yoneda turns the generic scalar point map into a morphism from μ₂ to
the Spin group scheme of any integral matrix form on `ℤ^m`. -/
noncomputable def scalarGrpHomQ : muTwoGrp ⟶ spinGrpQ M := by
  letI := muTwoGroupScheme
  letI := spinGroupScheme M
  exact (yonedaGrpFullyFaithful (C := Scheme)).preimage
    ((yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
        (Scheme.Γ ⋙ rootsFunctor)
        (specRepresentableBy _ _ rootPointIso)).hom ≫
      Functor.whiskerLeft Scheme.Γ (scalarNatCF (CFq.{0} M)) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
        (Scheme.Γ ⋙ (CFq.{0} M).spinFunctor)
        (specRepresentableBy _ _ (CFq.{0} M).spinIso)).inv)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralFunctor.scalarNatCF
#print axioms CliffAuto.Representability.SpinMuTwoGeneralFunctor.spinGrpQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralFunctor.scalarGrpHomQ

end CliffAuto.Representability.SpinMuTwoGeneralFunctor
