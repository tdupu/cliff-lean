import CliffAuto.Orders.ClosedUnderConj
import CliffAuto.Clifford.Generation
import CliffAuto.Clifford.JustNeedTwo

/-!
# Bridge between the two Clifford monoid encodings

The manuscript describes the Clifford monoid as the Clifford group together
with zero at auto-tex L404 (`eqn:clifford-algebraic` follows at L408), while
`defn:CliffordGroup` at L1300 uses the norm and adjoint-preservation
predicate. Under the hypotheses of `generated_by_clifford_vectors`, this file
identifies the **unit part** of those encodings. It does not assert that every
nonzero element of the norm/adjoint-preservation monoid is a unit.
-/

namespace CliffAuto.Clifford.InMonBridge

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- The generated-vector monoid is exactly zero together with the unit part
of the norm/adjoint-preservation monoid, under the hypotheses of the manuscript's
Clifford-group generation theorem. -/
theorem inMon_iff_zero_or_cliffordGroup (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K W] (hq : q.Nondegenerate) (x : Clf q) :
    InMon q x ↔ x = 0 ∨ x ∈ cliffordGroup q := by
  have heq := generated_by_clifford_vectors q h2 hq
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · right
      have hu' : u ∈ {v : (Clf q)ˣ | (v : Clf q) ∈ cliffordGroup q} := by
        rw [heq]
        exact hu
      exact hu'
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · obtain ⟨u, rfl⟩ := hx.2
      have hu' : u ∈ {v : (Clf q)ˣ | (v : Clf q) ∈ cliffordGroup q} := hx
      rw [heq] at hu'
      exact Or.inr ⟨u, hu', rfl⟩

/-- Every generated-vector monoid element belongs to the norm and
adjoint-preservation monoid. The reverse implication is only justified for
units by `inMon_iff_zero_or_cliffordGroup`. -/
theorem inMon_mem_cliffordMonoid (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K W] (hq : q.Nondegenerate) {x : Clf q}
    (hx : InMon q x) : x ∈ cliffordMonoid q := by
  rcases (inMon_iff_zero_or_cliffordGroup q h2 hq x).1 hx with rfl | hx
  · exact Generation.para_mem_cliffordMonoid q (Submodule.zero_mem _)
  · exact hx.1

/-- Under strong anisotropy, the two Clifford-monoid encodings agree.
The manuscript's generator/zero monoid is at auto-tex L404; the
norm/adjoint predicate is `defn:CliffordGroup` at L1300–1305. The
extra assumptions expose the unit argument (`def:strongly-anisotropic`,
L1361) and vector generation (`lem:generated-by-clifford-vectors`, L1410).
-/
theorem inMon_iff_cliffordMonoid_of_strong (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K W] [Module.Finite K (Clf q)]
    (hq : q.Nondegenerate) (ρ : Clf q →ₗ[K] K) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ) (x : Clf q) :
    InMon q x ↔ x ∈ cliffordMonoid q := by
  constructor
  · exact inMon_mem_cliffordMonoid q h2 hq
  · intro hx
    apply (inMon_iff_zero_or_cliffordGroup q h2 hq x).2
    by_cases hz : x = 0
    · exact Or.inl hz
    · exact Or.inr ⟨hx,
        isUnit_of_mem_cliffordMonoid q ρ hρ hstrong hx hz⟩

#print axioms inMon_iff_zero_or_cliffordGroup
#print axioms inMon_mem_cliffordMonoid
#print axioms inMon_iff_cliffordMonoid_of_strong

end CliffAuto.Clifford.InMonBridge
