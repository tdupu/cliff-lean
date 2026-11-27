import CliffAuto.Representability.SpinMuTwoGroupScheme
import CliffAuto.Representability.SpinFppfSheaf

/-!
# Scalar μ₂ map of represented group schemes

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the natural scalar
map on all commutative-ring points induces a morphism between the represented
group objects. Equality of its underlying scheme map with
`Spec.map scalarCoordHom` is a separate obligation.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGroupMap

open SpinMuTwoCoord SpinMuTwoGroupScheme SpinMuTwoFunctor

/-- The unlifted μ₂ group object as an object of `Grp Scheme`. -/
noncomputable def muTwoGrp : Grp Scheme :=
  letI := muTwoGroupScheme
  Grp.mk (Spec (CommRingCat.of MuTwoCoord))

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented big-form Spin group object as an object of `Grp Scheme`. -/
noncomputable def spinGrp : Grp Scheme :=
  letI := SpinFppfSheaf.spinQGroupScheme M
  Grp.mk (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))

/-- Yoneda turns the natural scalar group homomorphism into a morphism
of the represented group objects. -/
noncomputable def scalarGrpHom : muTwoGrp ⟶ spinGrp M := by
  letI := muTwoGroupScheme
  letI := SpinFppfSheaf.spinQGroupScheme M
  exact (yonedaGrpFullyFaithful (C := Scheme)).preimage
    ((yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of MuTwoCoord))
        (Scheme.Γ ⋙ rootsFunctor)
        (specRepresentableBy _ _ rootPointIso)).hom ≫
      Functor.whiskerLeft Scheme.Γ (scalarNat M) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
        (Scheme.Γ ⋙ (CFQ M).spinFunctor)
        (specRepresentableBy _ _ (CFQ M).spinIso)).inv)

#print axioms CliffAuto.Representability.SpinMuTwoGroupMap.muTwoGrp
#print axioms CliffAuto.Representability.SpinMuTwoGroupMap.spinGrp
#print axioms CliffAuto.Representability.SpinMuTwoGroupMap.scalarGrpHom

end CliffAuto.Representability.SpinMuTwoGroupMap
