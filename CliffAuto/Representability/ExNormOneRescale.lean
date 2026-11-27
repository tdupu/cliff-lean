import CliffAuto.Representability.ExNormOneFunctor
import CliffAuto.Representability.ExNormOneUnits

/-!
# Rescaling the quadratic algebra

For `L8290-example` (auto tex lines 7994–7996), the change of generator
`t ↦ at` identifies the quadratic algebras underlying `S_{na²}` and `Sₙ`
whenever `a` is invertible. Over any `ℚ`-algebra a nonzero rational `a` is
invertible. This is an algebra-level part of the rational base-change claim;
the corresponding isomorphism of group schemes remains to be constructed.
-/

namespace CliffAuto.Representability.ExNormOneRescale

/-- Change of generator `t ↦ at` for a unit scale factor. -/
noncomputable def quadraticRescaleEquiv {R : Type*} [CommRing R] (n : R) (u : Rˣ) :
    QuadraticAlgebra R (n * (u : R) ^ 2) 0 ≃ₐ[R] QuadraticAlgebra R n 0 :=
  QuadraticAlgebra.changeGeneratorEquiv n 0 u 0 (by ring) (by ring)

/-- The quadratic generator is sent to `a t`. -/
theorem quadraticRescale_omega {R : Type*} [CommRing R] (n : R) (u : Rˣ) :
    quadraticRescaleEquiv n u
        (QuadraticAlgebra.omega : QuadraticAlgebra R (n * (u : R) ^ 2) 0) =
      (u : R) • (QuadraticAlgebra.omega : QuadraticAlgebra R n 0) := by
  simp [quadraticRescaleEquiv, QuadraticAlgebra.changeGenerator_omega]

/-- The change of generator preserves the quadratic norm and therefore
restricts to the norm-one subgroup. -/
theorem quadraticRescale_norm {R : Type*} [CommRing R] (n : R) (u : Rˣ)
    (z : QuadraticAlgebra R (n * (u : R) ^ 2) 0) :
    QuadraticAlgebra.norm (quadraticRescaleEquiv n u z) = QuadraticAlgebra.norm z :=
  QuadraticAlgebra.norm_algHom (quadraticRescaleEquiv n u).toAlgHom
    (quadraticRescaleEquiv n u).injective z

/-- The algebra isomorphism restricts to an isomorphism of norm-one groups. -/
noncomputable def unitaryRescaleEquiv {R : Type*} [CommRing R] (n : R) (u : Rˣ) :
    unitary (QuadraticAlgebra R (n * (u : R) ^ 2) 0) ≃*
      unitary (QuadraticAlgebra R n 0) := by
  let e := quadraticRescaleEquiv n u
  refine {
    toFun := fun z => ⟨e z.1, ?_⟩
    invFun := fun z => ⟨e.symm z.1, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
  }
  · apply QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
    rw [quadraticRescale_norm]
    exact QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2
  · apply QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
    have h := QuadraticAlgebra.norm_algHom e.symm.toAlgHom e.symm.injective z.1
    exact h.trans (QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2)
  · intro z
    apply Subtype.ext
    exact e.symm_apply_apply z.1
  · intro z
    apply Subtype.ext
    exact e.apply_symm_apply z.1
  · intro x y
    apply Subtype.ext
    exact e.map_mul x.1 y.1

/-- The two quadratic algebras are isomorphic after base change to any
`ℚ`-algebra when the rational scale factor is nonzero. -/
noncomputable def rationalQuadraticRescaleEquiv {R : Type*} [CommRing R] [Algebra ℚ R]
    (n a : ℚ) (ha : a ≠ 0) :
    QuadraticAlgebra R ((algebraMap ℚ R n) * (algebraMap ℚ R a) ^ 2) 0 ≃ₐ[R]
      QuadraticAlgebra R (algebraMap ℚ R n) 0 := by
  let hu : IsUnit (algebraMap ℚ R a) :=
    (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ R)
  have he : (hu.unit : R) = algebraMap ℚ R a := hu.unit_spec
  rw [← he]
  exact quadraticRescaleEquiv (algebraMap ℚ R n) hu.unit

#print axioms quadraticRescaleEquiv
#print axioms quadraticRescale_omega
#print axioms quadraticRescale_norm
#print axioms unitaryRescaleEquiv
#print axioms rationalQuadraticRescaleEquiv

end CliffAuto.Representability.ExNormOneRescale
