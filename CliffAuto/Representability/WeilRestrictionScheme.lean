import CliffAuto.Representability.DifferencePoints
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
`cliff-revised.tex`, Theorem `thm:representability`: the Weil
restriction `Res_{O/R}(X) = Spec R[x_{j,s}]/Ĩ`, a scheme over `Spec R`,
whose `Spec R'`-points over `Spec R` are the points `X(R' ⊗[R] O)` of
the difference scheme `X` cut out by `S` (in the free presentation of
`DifferencePoints`). Uses Mathlib `Spec.homEquivAlgHom`. The points are
taken on affine test schemes `Spec R'`, which is the functor on
`R`-algebras in the source statement.
-/

open AlgebraicGeometry CategoryTheory

namespace Representability

universe u

variable {R : Type u} [CommRing R] {O : Type u} [Ring O] [Algebra R O]
    {ι : Type u} [Fintype ι] (b : Module.Basis ι R O)
    (D : DiffStructure R O) {J : Type u} (S : Set (FreeDiffPoly R O J))

/-- The Weil restriction `Res_{O/R}(X)` as a scheme.

Manuscript: `cliff-revised.tex`, Definition 4.1.7 (unlabeled; Weil restriction). -/
noncomputable abbrev WeilRestriction : Scheme :=
  Spec (CommRingCat.of (CoordRing b D.word S))

/-- Its structure morphism to `Spec R`.

Manuscript: `cliff-revised.tex`, Definition 4.1.7 (unlabeled; Weil restriction). -/
noncomputable abbrev WeilRestriction.structureMap : WeilRestriction b D S ⟶ Spec (CommRingCat.of R) :=
  Spec.algebraMap R (CoordRing b D.word S)

/-- `thm:representability`: morphisms `Spec R' ⟶ Res_{O/R}(X)` over
`Spec R` correspond to points `X(R' ⊗[R] O)`.

Manuscript: `cliff-revised.tex`, Theorem 4.1.6 (`thm:representability`). -/
noncomputable def weilRestrictionPointsEquiv (R' : Type u) [CommRing R'] [Algebra R R'] :
    {f : Spec (CommRingCat.of R') ⟶ WeilRestriction b D S //
        f ≫ WeilRestriction.structureMap b D S = Spec.algebraMap R R'} ≃
      DiffPoint D R' S :=
  Spec.homEquivAlgHom.trans (homEquivDiffPoint D R' S b)

/-- Naturality in `R'`: precomposing with `Spec φ` base-changes the
point along `φ`.

Manuscript: `cliff-revised.tex`, Theorem 4.1.6 (`thm:representability`). -/
theorem weilRestrictionPointsEquiv_naturality {R' R'' : Type u}
    [CommRing R'] [Algebra R R'] [CommRing R''] [Algebra R R'']
    (φ : R' →ₐ[R] R'') (ψ : CoordRing b D.word S →ₐ[R] R') (j : J) :
    ((diffPointEquivPoints D R'' S) (homEquivDiffPoint D R'' S b (φ.comp ψ))).1 j =
      baseChange φ (((diffPointEquivPoints D R' S) (homEquivDiffPoint D R' S b ψ)).1 j) := by
  simp only [homEquivDiffPoint, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact homEquivPoints_naturality b D.word S R' φ ψ j

#print axioms Representability.weilRestrictionPointsEquiv
#print axioms Representability.weilRestrictionPointsEquiv_naturality

end Representability
