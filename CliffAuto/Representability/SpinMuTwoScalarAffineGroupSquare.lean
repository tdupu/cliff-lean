import CliffAuto.Representability.SpinMuTwoScalarGroupYonedaSquare

/-!
# Scalar subgroup map on affine group-valued presheaves

For `thm:short-exact-sequence` (auto-tex L3594–L3614), restrict
the checked scalar group-scheme Yoneda square to affine test schemes
and use `Γ(Spec A) ≅ A` to obtain the original scalar point map.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoScalarAffineGroupSquare

open SpinMuTwoRootGroupYoneda SpinMuTwoGeneralMatrixGroupYoneda
open SpinMuTwoScalarGroupYonedaSquare SpinMuTwoGeneralFunctor
open SpinMuTwoFunctor SpinMuTwoFiniteFreeFppfGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Restricting the represented scalar group-scheme map to the affine
site gives the scalar μ₂ inclusion of the matrix-form Spin functor. -/
theorem scalarAffineGroupSquare :
    Functor.whiskerLeft affineTestScheme
        ((yonedaGrp (C := Scheme)).map (scalarGrpHomQ M)) ≫
        (matrixSpinAffineGroupPresheafIso M).hom =
      rootAffineGroupPresheafIso.hom ≫
        Functor.whiskerLeft ringOfAffineSite (scalarNatCF (CFq M)) := by
  ext X ζ
  have h := scalarGroupYonedaSquare M
  have hX := congrArg
    (fun η => (η.app (affineTestScheme.obj X)).hom ζ) h
  let ρ := (rootGroupYonedaIso.hom.app (affineTestScheme.obj X)).hom ζ
  let δ := (Scheme.SpecΓIdentity.hom).app (ringOfAffineSite.obj X)
  have hX' := congrArg (fun g => ((CFq M).spinFunctor.map δ).hom g) hX
  have hn := (scalarNatCF (CFq M)).naturality
    δ
  have hn' := congrArg (fun f => f.hom ρ) hn
  exact hX'.trans hn'.symm

#print axioms CliffAuto.Representability.SpinMuTwoScalarAffineGroupSquare.scalarAffineGroupSquare

end CliffAuto.Representability.SpinMuTwoScalarAffineGroupSquare
