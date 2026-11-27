import CliffAuto.Representability.DifferenceIdeal
import Mathlib.RingTheory.Congruence.Hom

/-!
`cliff-revised.tex`, the definition of a difference scheme before
`thm:representability`: `X(A) = Hom_diff(O[z]^1/I, A)`. Here `O[z]^1/I`
is modelled as the quotient of the free difference polynomials by the
difference ideal `I = ⟨S⟩_diff` (Mathlib `TwoSidedIdeal.ringCon` and
`RingCon.Quotient`, an `R`-algebra). This file proves that `σ₁` descends
to the quotient and that `R`-algebra maps out of the quotient that fix
`O`-constants and commute with `σ₁`, `σ₂` (checked on representatives)
are exactly the `DiffPoint`s, hence (by `homEquivDiffPoint`) are
corepresented by `R[x_{j,s}]/Ĩ`.

Not quotiented here: the relations making `O → O[z]^1` a ring map. A
map fixing the `O`-constants kills them automatically, so the point sets
agree; the resulting ring is the free presentation of the source's
`O[z]^1/I` up to those relations.
-/

open scoped TensorProduct

namespace Representability

universe u

variable {R : Type u} [CommRing R] {O : Type u} [Ring O] [Algebra R O]
    (D : DiffStructure R O) {J : Type u} (S : Set (FreeDiffPoly R O J))

/-- The difference coordinate ring `O[z]^1 / ⟨S⟩_diff` (free presentation).

Manuscript: `cliff-revised.tex`, §4.1 (paragraphs defining difference polynomials, difference ideals and difference schemes, before Theorem 4.1.6) (`sec:weil-restriction`). -/
abbrev DiffQuot := (diffIdealSpan D S).ringCon.Quotient

/-- The quotient map. -/
noncomputable abbrev diffQuotMk : FreeDiffPoly R O J →ₐ[R] DiffQuot D S :=
  (diffIdealSpan D S).ringCon.mkₐ R

/-- `σ₁` descends to the quotient because `⟨S⟩_diff` is a difference ideal.

Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
noncomputable def quotσ₁ : DiffQuot D S →ₐ[R] DiffQuot D S :=
  (diffIdealSpan D S).ringCon.liftₐ ((diffQuotMk D S).comp (freeσ₁ D)) (by
    intro x y h
    change (diffIdealSpan D S).ringCon x y at h
    rw [TwoSidedIdeal.rel_iff] at h
    show (diffIdealSpan D S).ringCon.mk' (freeσ₁ D x) =
      (diffIdealSpan D S).ringCon.mk' (freeσ₁ D y)
    apply Quotient.sound
    show (diffIdealSpan D S).ringCon _ _
    rw [TwoSidedIdeal.rel_iff, ← map_sub]
    exact (isDiffIdeal_diffIdealSpan D S).σ₁_mem _ h)

theorem quotσ₁_mk (f : FreeDiffPoly R O J) :
    quotσ₁ D S (diffQuotMk D S f) = diffQuotMk D S (freeσ₁ D f) := rfl

/-- `σ₂` descends to the quotient, as an algebra map to the opposite ring.

Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
noncomputable def quotσ₂op : DiffQuot D S →ₐ[R] (DiffQuot D S)ᵐᵒᵖ :=
  (diffIdealSpan D S).ringCon.liftₐ ((AlgHom.op (diffQuotMk D S)).comp (freeσ₂op D)) (by
    intro x y h
    change (diffIdealSpan D S).ringCon x y at h
    rw [TwoSidedIdeal.rel_iff] at h
    show MulOpposite.op ((diffIdealSpan D S).ringCon.mk' (freeσ₂ D x)) =
      MulOpposite.op ((diffIdealSpan D S).ringCon.mk' (freeσ₂ D y))
    congr 1
    apply Quotient.sound
    show (diffIdealSpan D S).ringCon _ _
    rw [TwoSidedIdeal.rel_iff, ← freeσ₂_sub D]
    exact (isDiffIdeal_diffIdealSpan D S).σ₂_mem _ h)

/-- `σ₂` on the quotient.

Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
noncomputable def quotσ₂ (y : DiffQuot D S) : DiffQuot D S :=
  MulOpposite.unop (quotσ₂op D S y)

theorem quotσ₂_mk (f : FreeDiffPoly R O J) :
    quotσ₂ D S (diffQuotMk D S f) = diffQuotMk D S (freeσ₂ D f) := rfl

/-- Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
theorem quotσ₂_mul (x y : DiffQuot D S) :
    quotσ₂ D S (x * y) = quotσ₂ D S y * quotσ₂ D S x := by
  simp [quotσ₂]

/-- Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
theorem quotσ₁_involutive (y : DiffQuot D S) : quotσ₁ D S (quotσ₁ D S y) = y := by
  obtain ⟨f, rfl⟩ := (diffIdealSpan D S).ringCon.mk'_surjective y
  change diffQuotMk D S (freeσ₁ D (freeσ₁ D f)) = diffQuotMk D S f
  rw [freeσ₁_freeσ₁]

/-- Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
theorem quotσ₂_involutive (y : DiffQuot D S) : quotσ₂ D S (quotσ₂ D S y) = y := by
  obtain ⟨f, rfl⟩ := (diffIdealSpan D S).ringCon.mk'_surjective y
  change diffQuotMk D S (freeσ₂ D (freeσ₂ D f)) = diffQuotMk D S f
  rw [freeσ₂_freeσ₂]

/-- Manuscript: `cliff-revised.tex`, Definition 4.1.1 (`def:adr`). -/
theorem quotσ₁_quotσ₂ (y : DiffQuot D S) :
    quotσ₁ D S (quotσ₂ D S y) = quotσ₂ D S (quotσ₁ D S y) := by
  obtain ⟨f, rfl⟩ := (diffIdealSpan D S).ringCon.mk'_surjective y
  change diffQuotMk D S (freeσ₁ D (freeσ₂ D f)) = diffQuotMk D S (freeσ₂ D (freeσ₁ D f))
  rw [freeσ₁_freeσ₂]

variable (A : Type u) [CommRing A] [Algebra R A]

/-- A point of the difference scheme `X = V(⟨S⟩_diff)` with values in
`A ⊗[R] O`: a difference `R`-algebra map out of `O[z]^1 / ⟨S⟩_diff`
fixing the `O`-constants.

Manuscript: `cliff-revised.tex`, §4.1 (paragraphs defining difference polynomials, difference ideals and difference schemes, before Theorem 4.1.6) (`sec:weil-restriction`). -/
structure QuotPoint where
  hom : DiffQuot D S →ₐ[R] A ⊗[R] O
  map_const : ∀ o, hom (diffQuotMk D S (const o)) = 1 ⊗ₜ o
  map_σ₁ : ∀ f, hom (diffQuotMk D S (freeσ₁ D f)) = tensorσ₁ D A (hom (diffQuotMk D S f))
  map_σ₂ : ∀ f, hom (diffQuotMk D S (freeσ₂ D f)) = tensorσ₂ D A (hom (diffQuotMk D S f))

variable {D S A} in
theorem QuotPoint.ext' (D : DiffStructure R O) (S : Set (FreeDiffPoly R O J))
    (A : Type u) [CommRing A] [Algebra R A] {P Q : QuotPoint D S A}
    (h : P.hom = Q.hom) : P = Q := by
  cases P; cases Q; cases h; rfl

/-- `X(A ⊗ O) = Hom_diff(O[z]^1/⟨S⟩_diff, A ⊗ O)` agrees with `DiffPoint`.

Manuscript: `cliff-revised.tex`, §4.1 (paragraphs defining difference polynomials, difference ideals and difference schemes, before Theorem 4.1.6) (`sec:weil-restriction`). -/
noncomputable def quotPointEquivDiffPoint : QuotPoint D S A ≃ DiffPoint D A S where
  toFun P :=
    { hom := P.hom.comp (diffQuotMk D S)
      map_const := P.map_const
      map_σ₁ := P.map_σ₁
      map_σ₂ := P.map_σ₂
      map_S := fun f hf => by
        change P.hom (diffQuotMk D S f) = 0
        have : diffQuotMk D S f = diffQuotMk D S 0 := by
          show (diffIdealSpan D S).ringCon.mk' f = (diffIdealSpan D S).ringCon.mk' 0
          apply Quotient.sound
          show (diffIdealSpan D S).ringCon _ _
          rw [TwoSidedIdeal.rel_iff, sub_zero]
          exact subset_diffIdealSpan D S hf
        rw [this, map_zero, map_zero] }
  invFun P :=
    { hom := (diffIdealSpan D S).ringCon.liftₐ P.hom (by
        intro x y h
        change (diffIdealSpan D S).ringCon x y at h
        rw [TwoSidedIdeal.rel_iff] at h
        show P.hom x = P.hom y
        rw [← sub_eq_zero, ← map_sub]
        exact P.map_diffIdealSpan A S _ h)
      map_const := P.map_const
      map_σ₁ := P.map_σ₁
      map_σ₂ := P.map_σ₂ }
  left_inv P := QuotPoint.ext' D S A (RingCon.Quotient.hom_extₐ rfl)
  right_inv P := rfl

/-- `thm:representability` with points as difference maps out of the
quotient: `R[x_{j,s}]/Ĩ` corepresents `R' ↦ Hom_diff(O[z]^1/⟨S⟩_diff, R' ⊗ O)`.

Manuscript: `cliff-revised.tex`, Theorem 4.1.6 (`thm:representability`). -/
noncomputable def homEquivQuotPoint {ι : Type u} [Fintype ι] (b : Module.Basis ι R O) :
    (CoordRing b D.word S →ₐ[R] A) ≃ QuotPoint D S A :=
  (homEquivDiffPoint D A S b).trans (quotPointEquivDiffPoint D S A).symm

#print axioms Representability.quotσ₁
#print axioms Representability.quotσ₂op
#print axioms Representability.quotσ₂_involutive
#print axioms Representability.quotσ₁_quotσ₂
#print axioms Representability.quotPointEquivDiffPoint
#print axioms Representability.homEquivQuotPoint

end Representability
