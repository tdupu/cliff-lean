import Mathlib

/-!
# Norm-one models over `ℤ`

The unlabelled example at auto-tex lines 7991–8007 (`L8290-example`) compares the
integral models `Sₙ = Spec ℤ[x,y]/(y² - nx² - 1)`.  Here `Point R n` is its functor of
points, in the coordinates `x,y`; the group-scheme representation itself is not
asserted by this file.  The map is `x ↦ ax, y ↦ y`.

The claims about `S₂(ℤ)` and `S₈(ℤ)` are interpreted as equality under that map,
not literal equality of differently typed point sets.  The counterexample over
`ℤ[√3]` is represented by Mathlib's `Zsqrtd 3`.
-/

namespace CliffAuto.Representability.ExNormOneScheme

/-- Coordinates of a norm-one point of the model `Sₙ` over a commutative ring. -/
@[ext] structure Point (R : Type*) [CommRing R] (n : R) where
  x : R
  y : R
  norm_eq : y ^ 2 - n * x ^ 2 = 1

/-- The natural map `S_{na²}(R) → Sₙ(R)`, `(x,y) ↦ (ax,y)` (tex lines 7994–7996). -/
def rescale {R : Type*} [CommRing R] (n a : R) : Point R (n * a ^ 2) → Point R n :=
  fun p => ⟨a * p.x, p.y, by
    calc
      p.y ^ 2 - n * (a * p.x) ^ 2 = p.y ^ 2 - (n * a ^ 2) * p.x ^ 2 := by ring
      _ = 1 := p.norm_eq⟩

/-- Rescaling is a bijection over every ring in which the scale factor is a unit.
For a nonzero integer `a`, this applies to every `ℚ`-algebra, as required by
the rational-model assertion at tex line 7996. -/
theorem rescale_unit_bijective {R : Type*} [CommRing R] (n : R) (u : Rˣ) :
    Function.Bijective (rescale n (u : R)) := by
  constructor
  · intro p q h
    apply Point.ext
    · have hx := congrArg Point.x h
      change (u : R) * p.x = (u : R) * q.x at hx
      exact u.isUnit.mul_left_cancel hx
    · exact congrArg (fun z : Point R n => z.y) h
  · intro p
    let b : R := (u⁻¹ : Rˣ)
    have hub : (u : R) * b = 1 := by
      change ((u * u⁻¹ : Rˣ) : R) = 1
      simp
    refine ⟨⟨b * p.x, p.y, ?_⟩, ?_⟩
    · calc
        p.y ^ 2 - (n * (u : R) ^ 2) * (b * p.x) ^ 2 =
            p.y ^ 2 - n * ((u : R) * b * p.x) ^ 2 := by ring
        _ = 1 := by rw [hub]; simpa using p.norm_eq
    · apply Point.ext
      · change (u : R) * (b * p.x) = p.x
        rw [← mul_assoc, hub, one_mul]
      · rfl

/-- Over `ℚ`, rescaling by a nonzero `a` is a bijection on points (tex line 7996).
This is the point-level part of the rational model isomorphism. -/
theorem rescale_rat_bijective (n a : ℚ) (ha : a ≠ 0) :
    Function.Bijective (rescale n a) := by
  constructor
  · intro p q h
    apply Point.ext
    · have hx := congrArg Point.x h
      change a * p.x = a * q.x at hx
      exact mul_left_cancel₀ ha hx
    · exact congrArg (fun z : Point ℚ n => z.y) h
  · intro p
    have hax : a * (p.x / a) = p.x := mul_div_cancel₀ p.x ha
    refine ⟨⟨p.x / a, p.y, ?_⟩, ?_⟩
    · calc
        p.y ^ 2 - (n * a ^ 2) * (p.x / a) ^ 2 =
            p.y ^ 2 - n * (a * (p.x / a)) ^ 2 := by ring
        _ = 1 := by rw [hax]; exact p.norm_eq
    · apply Point.ext
      · exact hax
      · rfl

/-- The displayed point `(2,3) ∈ S₂(ℤ)` (tex line 7998). -/
def point23 : Point ℤ 2 := ⟨2, 3, by norm_num⟩

/-- `(2,3)` is not in the image of `S₁₈(ℤ) → S₂(ℤ)` (tex lines 7998–7999). -/
theorem point23_not_image :
    ¬ ∃ p : Point ℤ (2 * 3 ^ 2), rescale 2 3 p = point23 := by
  rintro ⟨p, hp⟩
  have hx := congrArg Point.x hp
  change 3 * p.x = 2 at hx
  omega

/-- Every integer point of `S₂` has an even `x` coordinate.  This gives the equality
of `S₂(ℤ)` and `S₈(ℤ)` under the natural map (tex lines 8000–8003), without using
the stronger Pell-unit assertion stated as its reason in the manuscript. -/
theorem point2_x_even (p : Point ℤ 2) : p.x % 2 = 0 := by
  have hx := Int.sq_emod_four p.x
  have hy := Int.sq_emod_four p.y
  have h := congrArg (fun z : ℤ => z % 4) p.norm_eq
  omega

/-- The natural map `S₈(ℤ) → S₂(ℤ)` is surjective (tex lines 8000–8003). -/
theorem rescale_two_surjective :
    Function.Surjective (rescale (R := ℤ) 2 2) := by
  intro p
  have hdiv : 2 ∣ p.x := (Int.dvd_iff_emod_eq_zero).2 (point2_x_even p)
  obtain ⟨k, hk⟩ := hdiv
  have hk' : p.x = 2 * k := by simpa [mul_comm] using hk
  let q : Point ℤ (2 * 2 ^ 2) := ⟨k, p.y, by
    have hp := p.norm_eq
    rw [hk'] at hp
    norm_num at hp ⊢
    nlinarith⟩
  refine ⟨q, ?_⟩
  apply Point.ext
  · change 2 * k = p.x
    exact hk'.symm
  · rfl

/-- The integral point sets of `S₂` and `S₈` correspond bijectively under `x ↦ 2x`
(tex lines 8000–8003). -/
theorem rescale_two_bijective :
    Function.Bijective (rescale (R := ℤ) 2 2) := by
  constructor
  · intro p q h
    apply Point.ext
    · have hx := congrArg Point.x h
      change 2 * p.x = 2 * q.x at hx
      omega
    · exact congrArg (fun z : Point ℤ 2 => z.y) h
  · exact rescale_two_surjective

/-- Over `ℤ[√3]`, the point with `x=-1`, `y=√3` has norm one for `n=2`;
it is the unit `√3-√2` (tex lines 8004–8006). -/
def pointSqrt3 : Point (Zsqrtd 3) 2 :=
  ⟨-1, Zsqrtd.sqrtd, by decide⟩

/-- The point `√3-√2` does not come from `S₈(ℤ[√3])` (tex lines 8004–8006). -/
theorem pointSqrt3_not_image :
    ¬ ∃ p : Point (Zsqrtd 3) (2 * 2 ^ 2), rescale 2 2 p = pointSqrt3 := by
  rintro ⟨p, hp⟩
  have hx := congrArg (fun q : Point (Zsqrtd 3) 2 => q.x.re) hp
  change (2 * p.x).re = (-1 : Zsqrtd 3).re at hx
  simp only [show (2 : Zsqrtd 3) = Zsqrtd.ofInt 2 from rfl,
    Zsqrtd.re_mul, Zsqrtd.re_ofInt, Zsqrtd.im_ofInt, Zsqrtd.re_neg,
    Zsqrtd.re_one] at hx
  omega

end CliffAuto.Representability.ExNormOneScheme
