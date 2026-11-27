import CliffAuto.Representability.SpinMuTwoPointIso
import CliffAuto.Representability.SpinMuTwoScalar

/-!
# Compare scalar points with the coordinate map

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this identifies the
underlying natural transformation of the scalar coordinate map with the
already checked scalar inclusion on μ₂-valued points. Group-object
compatibility and quotient exactness remain separate obligations.
-/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoPointCompare

open SpinMuTwoCoord SpinMuTwoPointNat

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented coordinate map induces exactly the scalar Spin point map. -/
theorem scalarCoordHom_pointNat :
    rootPointNat ≫ coyoneda.map (scalarCoordHom M).op ≫
      (CFQ M).spinIso.hom =
    Functor.whiskerRight (SpinMuTwoFunctor.scalarNat M) (forget GrpCat) := by
  ext R ζ
  exact SpinMuTwoScalar.scalarCoordHom_at_root M ζ

#print axioms CliffAuto.Representability.SpinMuTwoPointCompare.scalarCoordHom_pointNat

end CliffAuto.Representability.SpinMuTwoPointCompare
