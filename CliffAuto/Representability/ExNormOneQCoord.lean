import CliffAuto.Representability.ExNormOneRationalFunctor
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Rational coordinates of the norm-one scheme

For `L8290-example` (auto tex lines 7991–7996), this module constructs
the rational coordinate algebra `ℚ[x,y]/(y² - nx² - 1)` and identifies its
algebra maps to a `ℚ`-algebra naturally with norm-one points. The base-change
comparison with the integral coordinate algebra is separate.
-/

namespace CliffAuto.Representability.ExNormOneQCoord

open CategoryTheory
open Opposite
open CliffAuto.Representability.ExNormOneScheme

/-- The displayed relation in `ℚ[x,y]`. -/
noncomputable def relation (n : ℚ) : MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.X 1) ^ 2 - MvPolynomial.C n * (MvPolynomial.X 0) ^ 2 - 1

/-- The rational coordinate algebra. -/
noncomputable def relationIdeal (n : ℚ) : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span ({relation n} : Set (MvPolynomial (Fin 2) ℚ))

abbrev Coord (n : ℚ) := MvPolynomial (Fin 2) ℚ ⧸ relationIdeal n

noncomputable abbrev coordObj (n : ℚ) : CommAlgCat ℚ :=
  CommAlgCat.of ℚ (Coord n)

/-- Coordinates of an algebra map from the rational coordinate algebra. -/
noncomputable def homPoint (n : ℚ) (R : CommAlgCat ℚ)
    (φ : Coord n →ₐ[ℚ] R) : Point R (algebraMap ℚ R n) := by
  let x : R := φ (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 0))
  let y : R := φ (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 1))
  refine ⟨x, y, ?_⟩
  have hr : Ideal.Quotient.mk (relationIdeal n) (relation n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h := congrArg φ hr
  simp only [map_zero] at h
  have hc : φ (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.C n)) =
      algebraMap ℚ R n := by
    change φ (algebraMap ℚ (Coord n) n) = algebraMap ℚ R n
    exact φ.commutes n
  have heq : y ^ 2 - algebraMap ℚ R n * x ^ 2 - 1 = 0 := by
    simpa [relation, x, y, hc] using h
  exact sub_eq_zero.mp heq

/-- Evaluation at a norm-one point descends through the defining relation. -/
noncomputable def pointHom (n : ℚ) (R : CommAlgCat ℚ)
    (p : Point R (algebraMap ℚ R n)) : Coord n →ₐ[ℚ] R := by
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R := MvPolynomial.aeval ![p.x, p.y]
  have hr : f (relation n) = 0 := by
    simpa [f, relation] using (sub_eq_zero.mpr p.norm_eq)
  have hi : ∀ q ∈ relationIdeal n, f q = 0 := by
    have hle : relationIdeal n ≤ RingHom.ker f.toRingHom := by
      rw [relationIdeal, Ideal.span_le]
      intro q hq
      have : q = relation n := Set.mem_singleton_iff.mp hq
      simpa [this] using hr
    exact fun q hq => hle hq
  exact Ideal.Quotient.liftₐ (relationIdeal n) f hi

theorem pointHom_comp (n : ℚ) (R : CommAlgCat ℚ)
    (p : Point R (algebraMap ℚ R n)) :
    (pointHom n R p).comp (Ideal.Quotient.mkₐ ℚ (relationIdeal n)) =
      MvPolynomial.aeval ![p.x, p.y] := by
  unfold pointHom
  exact Ideal.Quotient.liftₐ_comp (relationIdeal n) _ _

/-- Algebra maps from `ℚ[x,y]/(y²-nx²-1)` are norm-one points. -/
noncomputable def coordinateHomEquiv (n : ℚ) (R : CommAlgCat ℚ) :
    (Coord n →ₐ[ℚ] R) ≃ Point R (algebraMap ℚ R n) where
  toFun := homPoint n R
  invFun := pointHom n R
  left_inv := by
    intro φ
    have h : MvPolynomial.aeval ![(homPoint n R φ).x, (homPoint n R φ).y] =
        φ.comp (Ideal.Quotient.mkₐ ℚ (relationIdeal n)) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [homPoint]
    apply AlgHom.ext
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ (relationIdeal n) q
    change MvPolynomial.aeval ![(homPoint n R φ).x, (homPoint n R φ).y] q =
      φ ((Ideal.Quotient.mkₐ ℚ (relationIdeal n)) q)
    exact congrArg (fun g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R => g q) h
  right_inv := by
    intro p
    apply Point.ext
    · change ((pointHom n R p).comp (Ideal.Quotient.mkₐ ℚ (relationIdeal n)))
        (MvPolynomial.X 0) = p.x
      rw [pointHom_comp]
      simp
    · change ((pointHom n R p).comp (Ideal.Quotient.mkₐ ℚ (relationIdeal n)))
        (MvPolynomial.X 1) = p.y
      rw [pointHom_comp]
      simp

/-- Naturality of the rational coordinate description. -/
theorem homPoint_natural (n : ℚ) {R S : CommAlgCat ℚ} (f : R ⟶ S)
    (φ : Coord n →ₐ[ℚ] R) :
    homPoint n S (f.hom.comp φ) =
      (ExNormOneRationalFunctor.mapPointHom n f) (homPoint n R φ) := by
  apply Point.ext <;> rfl

/-- The displayed rational coordinate algebra represents the underlying
norm-one point functor on commutative `ℚ`-algebras. -/
noncomputable def pointIso (n : ℚ) :
    coyoneda.obj (op (coordObj n)) ≅
      ExNormOneRationalFunctor.pointFunctor.{0} n ⋙ forget GrpCat.{0} :=
  NatIso.ofComponents
    (fun R => Equiv.toIso
      ((show (coordObj n ⟶ R) ≃ (Coord n →ₐ[ℚ] R) from
        ⟨fun f => f.hom, CommAlgCat.ofHom, fun _ => rfl, fun _ => rfl⟩).trans
          (coordinateHomEquiv n R)))
    (by
      intro R S f
      ext φ
      exact (homPoint_natural n f φ.hom).symm)

#print axioms coordinateHomEquiv
#print axioms pointIso

end CliffAuto.Representability.ExNormOneQCoord
