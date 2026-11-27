import CliffAuto.Representability.ExNormOneIntegralRescale
import CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor

/-!
# Integral norm-one rescaling on rational algebras

For `L8290-example` (auto-tex lines 7994–7998), the *same integral*
point map `(x,y) ↦ (ax,y)` becomes bijective after restricting the
domain to commutative `ℚ`-algebras. This route avoids identifying
two quotient-ring coefficients through a large dependent cast.
-/

namespace CliffAuto.Representability.ExNormOneRestrictedRescaleIso

open CategoryTheory
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneIntegralRescale
open CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor

/-- The integral rescaling map is a group equivalence on every
commutative `ℚ`-algebra when `a ≠ 0`.

For `L8290-example` (auto tex lines 7994–7998). Divergence: the manuscript
assumes `a > 1`; this statement uses the weaker hypothesis `a ≠ 0`. -/
noncomputable def restrictedRescaleEquiv (n a : ℤ) (ha : a ≠ 0)
    (R : CommAlgCat ℚ) :
    Point R ((n * a ^ 2 : ℤ) : R) ≃* Point R (n : R) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hu : IsUnit (a : R) := by
    simpa using (isUnit_iff_ne_zero.mpr haQ).map (algebraMap ℚ R)
  let v : Rˣ := hu.unit
  have hv : (v : R) = (a : R) := hu.unit_spec
  apply MulEquiv.ofBijective (rescaleHom n a
    (CommAlgCat.of ℤ R))
  constructor
  · intro p q h
    apply Point.ext
    · have hx := congrArg Point.x h
      change (a : R) * p.x = (a : R) * q.x at hx
      exact hu.mul_left_cancel hx
    · have hy := congrArg Point.y h
      change p.y = q.y at hy
      exact hy
  · intro p
    let b : R := (v⁻¹ : Rˣ)
    have hab : (a : R) * b = 1 := by rw [← hv]; simp [b]
    refine ⟨⟨b * p.x, p.y, ?_⟩, ?_⟩
    · have hn : ((n * a ^ 2 : ℤ) : R) = (n : R) * (a : R) ^ 2 := by
        simp only [Int.cast_mul, Int.cast_pow]
      rw [hn]
      calc
        p.y ^ 2 - ((n : R) * (a : R) ^ 2) * (b * p.x) ^ 2 =
            p.y ^ 2 - (n : R) * ((a : R) * b * p.x) ^ 2 := by ring
        _ = 1 := by rw [hab]; simpa using p.norm_eq
    · apply Point.ext
      · change (a : R) * (b * p.x) = p.x
        rw [← mul_assoc, hab, one_mul]
      · rfl

/-- The pointwise equivalences are natural in the rational algebra. -/
noncomputable def restrictedRescaleNatIso (n a : ℤ) (ha : a ≠ 0) :
    integralRestrictedFunctor (n * a ^ 2) ≅ integralRestrictedFunctor n :=
  NatIso.ofComponents (fun R => (restrictedRescaleEquiv n a ha R).toGrpIso) (by
    intro R S f
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext
    · change (a : S) * f.hom p.x = f.hom ((a : R) * p.x)
      rw [map_mul, map_intCast]
    · rfl)

/-- Its forward natural map is the restriction of the original integral
rescaling morphism, not merely an abstract group equivalence. -/
theorem restrictedRescaleNatIso_hom_app (n a : ℤ) (ha : a ≠ 0)
    (R : CommAlgCat ℚ) :
    (restrictedRescaleNatIso n a ha).hom.app R =
      GrpCat.ofHom (rescaleHom n a (CommAlgCat.of ℤ R)) := by
  rfl

#print axioms restrictedRescaleEquiv
#print axioms restrictedRescaleNatIso
#print axioms restrictedRescaleNatIso_hom_app

end CliffAuto.Representability.ExNormOneRestrictedRescaleIso
