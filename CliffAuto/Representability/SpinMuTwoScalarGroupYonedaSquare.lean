import CliffAuto.Representability.SpinMuTwoRootGroupYoneda
import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

/-!
# Scalar group-scheme map under the represented Yoneda comparisons

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form scalar group-scheme map agrees with the roots-of-unity
inclusion on every scheme-valued point, as a natural transformation
of group-valued Yoneda functors.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoScalarGroupYonedaSquare

open SpinMuTwoRootGroupYoneda SpinMuTwoGeneralMatrixGroupYoneda
open SpinMuTwoGeneralGroupMapUnderlying SpinMuTwoGeneralFunctor
open SpinMuTwoFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Under group-valued Yoneda representation, the matrix-form scalar
group-scheme map is the original scalar natural transformation. -/
theorem scalarGroupYonedaSquare :
    (yonedaGrp (C := Scheme)).map (scalarGrpHomQ M) ≫
        (matrixSpinGroupYonedaIso M).hom =
      rootGroupYonedaIso.hom ≫
        Functor.whiskerLeft Scheme.Γ (scalarNatCF (CFq M)) := by
  ext X ζ
  exact scalarGrpHomQ_point M (unop X) ζ

#print axioms CliffAuto.Representability.SpinMuTwoScalarGroupYonedaSquare.scalarGroupYonedaSquare

end CliffAuto.Representability.SpinMuTwoScalarGroupYonedaSquare
