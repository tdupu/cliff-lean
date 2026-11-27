import CliffAuto.Orders.WeakEuclidean
import CliffAuto.Orders.CoveringRadius
import CliffAuto.Clifford.InMonBridge

/-!
# Comparing two right Clifford-Euclidean predicates

The fixed auto-tex defines the right Clifford-Euclidean property in
`def:clifford-euclidean` (L2947–2960). `WeakEuclidean` uses the
generator/zero Clifford monoid and expresses `*`-stability as equality
of the image subring. `CoveringRadius` uses the norm/adjoint Clifford
monoid and expresses `*`-stability by forward closure. The theorem below
identifies the predicates under the strong-anisotropy and generation
hypotheses needed to identify their monoids. Both Lean predicates impose
the full division condition, despite the `WeakEuclidean` namespace.
-/

namespace CliffAuto.Orders.EuclideanBridge

open CliffAuto.Clifford CliffAuto.Clifford.InMonBridge

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  (q : QuadraticForm ℚ W)

/-- Equality of `O^*` with `O` is equivalent to forward closure under
the transpose involution (`def:clifford-stable`, auto-tex L2331; this
equivalence uses only involutivity). -/
theorem starStable_iff {O : Subring (Clf q)} :
    CliffAuto.Orders.ClosedUnderConj.IsStarStable q O ↔
      CliffAuto.Orders.CoveringRadius.StarStable q O := by
  constructor
  · intro h x hx
    have ht : transpose q x ∈ transpose q '' (O : Set (Clf q)) := ⟨x, hx, rfl⟩
    rw [h] at ht
    exact ht
  · intro h
    apply Set.Subset.antisymm
    · rintro z ⟨x, hx, rfl⟩
      exact h x hx
    · intro x hx
      refine ⟨transpose q x, h _ hx, ?_⟩
      exact transpose_transpose q x

/-- The `WeakEuclidean` and `CoveringRadius` right Euclidean conditions
formalize the same `def:clifford-euclidean` predicate (auto-tex L2947–2960)
when strong anisotropy identifies their two Clifford monoids. The given
norm `N` is the same on both sides; its off-monoid values are irrelevant. -/
theorem rightEuclideanWith_iff [FiniteDimensional ℚ W]
    [Module.Finite ℚ (Clf q)] (hq : q.Nondegenerate)
    (ρ : Clf q →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    (O : Subring (Clf q)) (N : Clf q → ℕ) :
    CliffAuto.Orders.WeakEuclidean.IsRightCliffordEuclideanWith (q := q) O N ↔
      CliffAuto.Orders.CoveringRadius.IsRightCliffordEuclideanWith q O N := by
  have hm (x : Clf q) :
      CliffAuto.Orders.ClosedUnderConj.InMon q x ↔ x ∈ cliffordMonoid q :=
    inMon_iff_cliffordMonoid_of_strong q (by norm_num : (2 : ℚ) ≠ 0) hq ρ hρ hstrong x
  constructor
  · rintro ⟨hs, hz, hd⟩
    refine ⟨(starStable_iff q).1 hs, ?_, ?_⟩
    · intro x hxO hxMon
      simpa only [CliffAuto.Orders.CoveringRadius.IsZeroDivisorIn,
        CliffAuto.Orders.WeakEuclidean.IsZeroDivisorIn] using
        hz x hxO ((hm x).2 hxMon)
    · intro x hxO hxMon y hyO hyMon hxPos hxy
      obtain ⟨t, htO, htVec, r, hrO, hrMon, heq, hnr⟩ :=
        hd x hxO ((hm x).2 hxMon) y hyO ((hm y).2 hyMon) hxPos hxy.1 hxy.2
      exact ⟨t, ⟨htO, htVec⟩, r, hrO, (hm r).1 hrMon, heq, hnr⟩
  · rintro ⟨hs, hz, hd⟩
    refine ⟨(starStable_iff q).2 hs, ?_, ?_⟩
    · intro x hxO hxMon
      simpa only [CliffAuto.Orders.CoveringRadius.IsZeroDivisorIn,
        CliffAuto.Orders.WeakEuclidean.IsZeroDivisorIn] using
        hz x hxO ((hm x).1 hxMon)
    · intro x hxO hxMon y hyO hyMon hxPos hxyO hxyVec
      obtain ⟨t, ⟨htO, htVec⟩, r, hrO, hrMon, heq, hnr⟩ :=
        hd x hxO ((hm x).1 hxMon) y hyO ((hm y).1 hyMon) hxPos ⟨hxyO, hxyVec⟩
      exact ⟨t, htO, htVec, r, hrO, (hm r).2 hrMon, heq, hnr⟩

#print axioms starStable_iff
#print axioms rightEuclideanWith_iff

end CliffAuto.Orders.EuclideanBridge
