import CliffAuto.Representability.SpinSequence

/-!
# The vector action of Spin

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the source's
map `π : Spin_q → O_q` sends `u` to the action on imaginary Clifford
vectors `x ↦ u x u*`. The present module constructs the underlying
linear action on the original quadratic module and verifies its
formula. The group-scheme map and its descent through the fppf
quotient remain separate obligations.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.SpinOrthogonalAction

universe u

variable (CF : CliffFamily.{u}) {R : Type u} [CommRing R]

/-- For a free quadratic module, the Clifford generators embed over
every commutative ring, including rings in which `2` is not invertible.
This uses the PBW basis already constructed for `CliffFamily`. -/
theorem iota_injective : Function.Injective (ι (CF.Q R)) := by
  let b := CF.b R
  have hli : LinearIndependent R (fun i : Fin CF.n => ι (CF.Q R) (b i)) := by
    have h := (CF.linearIndependent_γ R).comp
      (fun i : Fin CF.n => ({i} : Finset (Fin CF.n))) Finset.singleton_injective
    simpa only [Function.comp_def, CF.γ_singleton] using h
  have hsum (v : CF.V R) :
      (Finsupp.linearCombination R (fun i : Fin CF.n => ι (CF.Q R) (b i)))
        (b.repr v) = ι (CF.Q R) v := by
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)
  intro v w h
  apply b.repr.injective
  apply hli.finsuppLinearCombination_injective
  rwa [hsum, hsum]

/-- Conjugation by a Spin point restricts to imaginary Clifford vectors,
which are the image of `ι`. The inverse of `ι` on its range gives a
linear action on the original quadratic module. -/
noncomputable def spinVecAction (x : CF.spinSub R) : CF.V R →ₗ[R] CF.V R := by
  let e := LinearEquiv.ofInjective (ι (CF.Q R)) (iota_injective CF)
  let T : CF.V R →ₗ[R] CF.C R := (CF.conjL x).comp (ι (CF.Q R))
  have hT : ∀ v, T v ∈ LinearMap.range (ι (CF.Q R)) := by
    intro v
    simpa only [T, LinearMap.comp_apply, CF.conjL_apply, glgBigW] using
      x.2.2.2.2 _ ⟨v, rfl⟩
  exact e.symm.toLinearMap.comp (T.codRestrict _ hT)

/-- The vector action has exactly the manuscript's conjugation formula. -/
theorem spinVecAction_spec (x : CF.spinSub R) (v : CF.V R) :
    ι (CF.Q R) (spinVecAction CF x v) =
      (x : CF.C R) * ι (CF.Q R) v * reverse (x : CF.C R) := by
  let e := LinearEquiv.ofInjective (ι (CF.Q R)) (iota_injective CF)
  let T : CF.V R →ₗ[R] CF.C R := (CF.conjL x).comp (ι (CF.Q R))
  have hT : ∀ w, T w ∈ LinearMap.range (ι (CF.Q R)) := by
    intro w
    simpa only [T, LinearMap.comp_apply, CF.conjL_apply, glgBigW] using
      x.2.2.2.2 _ ⟨w, rfl⟩
  have h := e.apply_symm_apply (⟨T v, hT v⟩ : LinearMap.range (ι (CF.Q R)))
  have h4 := congrArg Subtype.val h
  simp only [e, LinearEquiv.ofInjective_apply] at h4
  simpa [spinVecAction, e, T, CF.conjL_apply] using h4

/-- Spin conjugation preserves the quadratic form, over every
commutative base ring. This is the pointwise isometry clause needed
for the manuscript's morphism `π : Spin_q → O_q`. -/
theorem spinVecAction_preserves_form (x : CF.spinSub R) (v : CF.V R) :
    CF.Q R (spinVecAction CF x v) = CF.Q R v := by
  apply CF.algebraMap_injective'
  have hx : (x : CF.C R) * reverse (x : CF.C R) = 1 := x.2.2.2.1
  have hr : reverse (x : CF.C R) * (x : CF.C R) = 1 :=
    (CF.glgSpin_rev x.2).2
  calc
    algebraMap R (CF.C R) (CF.Q R (spinVecAction CF x v))
        = ι (CF.Q R) (spinVecAction CF x v) *
            ι (CF.Q R) (spinVecAction CF x v) :=
              (ι_sq_scalar (CF.Q R) _).symm
    _ = ((x : CF.C R) * ι (CF.Q R) v * reverse (x : CF.C R)) *
          ((x : CF.C R) * ι (CF.Q R) v * reverse (x : CF.C R)) := by
            rw [spinVecAction_spec]
    _ = (x : CF.C R) * (ι (CF.Q R) v * ι (CF.Q R) v) *
          reverse (x : CF.C R) := by
            calc
              _ = (x : CF.C R) * ι (CF.Q R) v *
                    (reverse (x : CF.C R) * (x : CF.C R)) *
                    ι (CF.Q R) v * reverse (x : CF.C R) := by
                      simp only [mul_assoc]
              _ = _ := by rw [hr]; simp only [mul_one, mul_assoc]
    _ = (x : CF.C R) * algebraMap R (CF.C R) (CF.Q R v) *
          reverse (x : CF.C R) := by rw [ι_sq_scalar]
    _ = algebraMap R (CF.C R) (CF.Q R v) := by
          rw [← Algebra.commutes (CF.Q R v) (x : CF.C R), mul_assoc, hx, mul_one]

/-- The scalar subgroup `μ₂(R)` acts trivially on the quadratic module.
This is the pointwise descent condition for `π` through `Spin_q/μ₂`. -/
theorem spinVecAction_muTwo (ζ : rootsOfUnity 2 R) :
    spinVecAction CF (CF.muTwo R ζ) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply iota_injective CF
  simp only [LinearMap.id_apply, spinVecAction_spec]
  change algebraMap R (CF.C R) ((ζ : Rˣ) : R) * ι (CF.Q R) v *
      reverse (algebraMap R (CF.C R) ((ζ : Rˣ) : R)) = ι (CF.Q R) v
  rw [CF.scalar_conj, CliffFamily.val_mul_self_of_mem ζ.2, map_one, one_mul]

/-- The identity Spin point acts as the identity on vectors. -/
theorem spinVecAction_one :
    spinVecAction CF (1 : CF.spinSub R) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply iota_injective CF
  simpa only [LinearMap.id_apply, spinVecAction_spec, Submonoid.coe_one,
    reverse.map_one, one_mul, mul_one]

/-- Spin multiplication acts by composition on vectors. -/
theorem spinVecAction_mul (x y : CF.spinSub R) :
    spinVecAction CF (x * y) = (spinVecAction CF x).comp (spinVecAction CF y) := by
  apply LinearMap.ext
  intro v
  apply iota_injective CF
  simp only [LinearMap.comp_apply, spinVecAction_spec, Submonoid.coe_mul,
    reverse.map_mul]
  simp only [mul_assoc]

/-- The vector action is an isometric equivalence of `q_R` with itself.
Its inverse is conjugation by the inverse Spin point. -/
noncomputable def spinVecIsometry (x : CF.spinSub R) :
    (CF.Q R).IsometryEquiv (CF.Q R) := by
  have hleft : (spinVecAction CF x⁻¹).comp (spinVecAction CF x) = LinearMap.id := by
    rw [← spinVecAction_mul, inv_mul_cancel, spinVecAction_one]
  have hright : (spinVecAction CF x).comp (spinVecAction CF x⁻¹) = LinearMap.id := by
    rw [← spinVecAction_mul, mul_inv_cancel, spinVecAction_one]
  have hinj : Function.Injective (spinVecAction CF x) := by
    intro v w hvw
    have h := congrArg (spinVecAction CF x⁻¹) hvw
    simpa only [← LinearMap.comp_apply, hleft, LinearMap.id_apply] using h
  have hsurj : Function.Surjective (spinVecAction CF x) := by
    intro v
    refine ⟨spinVecAction CF x⁻¹ v, ?_⟩
    have h := congrArg (fun f : CF.V R →ₗ[R] CF.V R => f v) hright
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  let e := LinearEquiv.ofBijective (spinVecAction CF x) ⟨hinj, hsurj⟩
  exact { e with map_app' := spinVecAction_preserves_form CF x }

/-- The isometry attached to a scalar `μ₂` point is the identity. -/
theorem spinVecIsometry_muTwo (ζ : rootsOfUnity 2 R) :
    spinVecIsometry CF (CF.muTwo R ζ) =
      QuadraticMap.IsometryEquiv.refl (CF.Q R) := by
  apply DFunLike.ext
  intro v
  change spinVecAction CF (CF.muTwo R ζ) v = v
  rw [spinVecAction_muTwo]
  rfl

#print axioms CliffAuto.Representability.SpinOrthogonalAction.iota_injective
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecAction_spec
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecAction_preserves_form
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecAction_muTwo
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecAction_one
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecAction_mul
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecIsometry
#print axioms CliffAuto.Representability.SpinOrthogonalAction.spinVecIsometry_muTwo

end CliffAuto.Representability.SpinOrthogonalAction
