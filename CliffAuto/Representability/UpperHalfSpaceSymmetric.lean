import CliffAuto.BlackBox.HomogeneousSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace
import CliffAuto.Representability.SymSpaceManifold

/-!
# Hyperbolic space is a Riemannian symmetric space

Discharges the black box `CliffAuto.BlackBox.UpperHalfSpaceSymmetric`
(`CliffAuto/BlackBox/HomogeneousSpace.lean`, NIGHT-QUEUE item 71): for every `m`, Tau Ceti's
upper half-space model `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`, metric
`(‖dx‖² + dt²)/t²`, satisfies `IsRiemannianSymmetricSpace`. Used by
`thm:h-as-sym-space` / `T:symmetric-space-clifford` ("as symmetric spaces") of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`.

## Construction

The proof works over an arbitrary real inner product space `E`. At `x = (b, t)` the geodesic
symmetry is built directly, with no transport from a base point:
`s_x = similarity 1 (-id) (2b) ∘ inversion b t`, that is, the inversion in the sphere of radius
`t` about the boundary point `(b, 0)`, followed by `(y, u) ↦ (2b - y, u)`. The inversion fixes
`x` (it lies on the sphere) and has differential `(v, s) ↦ (v, -s)` there (Tau Ceti's
`tangentSpaceCastModel_mfderiv_inversion`: scale factor `1` times the reflection in the
hyperplane orthogonal to the vertical vector `x - (b, 0)`). The similarity fixes `x` and has
differential `(v, s) ↦ (-v, s)`. By the chain rule `d s_x = -id`.

Divergence from the route in NIGHT-QUEUE item 71: the symmetry is written down at every point
directly instead of at `(0, 1)` and then conjugated by a transitive similarity; this avoids
the conjugation computation and gives the same result.

## Main declarations

* `geodesicSymmetry x`, `geodesicSymmetry_apply_self`, `mfderiv_geodesicSymmetry`.
* `isRiemannianSymmetricSpace`: `UpperHalfSpace E` is a Riemannian symmetric space.
* `upperHalfSpaceSymmetric : CliffAuto.BlackBox.UpperHalfSpaceSymmetric`.
* `symmetric_space_isometric_action`: `SymSpaceManifold.symmetric_space_isometric_action`
  without its black-box hypothesis.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149 (2019),
  §4.6 (upper half-space model; cited after Tau Ceti, pinpoint not verified by this agent).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 71) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel; they have
NOT been reviewed by a human.
-/

namespace CliffAuto.Representability.UpperHalfSpaceSymmetric

open Bundle Manifold TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection in the hyperplane orthogonal to the vertical vector `x - (x.fst, 0)` is
`(v, s) ↦ (v, -s)`. -/
theorem reflection_vertical (x : UpperHalfSpace E) (v : WithLp 2 (E × ℝ)) :
    (ℝ ∙ ((x : WithLp 2 (E × ℝ)) -
        WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ))))ᗮ.reflection v =
      WithLp.toLp 2 (v.fst, -v.snd) := by
  set u : WithLp 2 (E × ℝ) :=
    (x : WithLp 2 (E × ℝ)) - WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ)) with hu_def
  have hu : u = WithLp.toLp 2 ((0 : E), height x) :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp [u]) (by simp [u, snd_coe]))
  have ht := (height_pos x).ne'
  have hv : v = WithLp.toLp 2 (v.fst, (0 : ℝ)) + (v.snd / height x) • u := by
    rw [hu]
    exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp; field_simp))
  have hmem : WithLp.toLp 2 (v.fst, (0 : ℝ)) ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hu]
    simp [WithLp.prod_inner_apply]
  nth_rewrite 1 [hv]
  rw [map_add, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    Submodule.reflection_mem_subspace_eq_self hmem, hu]
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp; field_simp))

/-- The geodesic symmetry at `x = (b, t)`: the inversion in the sphere of radius `t` about
`(b, 0)`, followed by the point reflection `(y, u) ↦ (2b - y, u)` of the horizontal
coordinate. -/
noncomputable def geodesicSymmetry (x : UpperHalfSpace E) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  similarity 1 one_pos (LinearIsometryEquiv.neg ℝ) ((2 : ℝ) • (x : WithLp 2 (E × ℝ)).fst) *
    inversion (x : WithLp 2 (E × ℝ)).fst
      (dist (x : WithLp 2 (E × ℝ)) (WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ))))
      (dist_ne_zero.2 (coe_ne_toLp x _))

theorem inversion_fix (x : UpperHalfSpace E) :
    inversion (x : WithLp 2 (E × ℝ)).fst
      (dist (x : WithLp 2 (E × ℝ)) (WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ))))
      (dist_ne_zero.2 (coe_ne_toLp x _)) x = x :=
  ext (by rw [coe_inversion_apply]; exact EuclideanGeometry.inversion_dist_center _ _)

theorem geodesicSymmetry_apply_self (x : UpperHalfSpace E) : geodesicSymmetry x x = x := by
  rw [geodesicSymmetry, RiemannianIsometry.mul_apply, inversion_fix]
  refine ext_fst_height ?_ ?_
  · rw [coe_similarity_apply]
    simp [two_smul]
  · simp

theorem mfderiv_geodesicSymmetry (x : UpperHalfSpace E)
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (geodesicSymmetry x) x v = -v := by
  set ι := inversion (x : WithLp 2 (E × ℝ)).fst
      (dist (x : WithLp 2 (E × ℝ)) (WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ))))
      (dist_ne_zero.2 (coe_ne_toLp x _)) with hι
  set σ := similarity 1 one_pos (LinearIsometryEquiv.neg ℝ (E := E))
    ((2 : ℝ) • (x : WithLp 2 (E × ℝ)).fst) with hσ
  have hcomp : mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (σ * ι) x =
      (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) σ (ι x)).comp
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ι x) := by
    rw [RiemannianIsometry.coe_mul]
    exact mfderiv_comp x (σ.mdifferentiableAt _) (ι.mdifferentiableAt _)
  have h1 := tangentSpaceCastModel_mfderiv_inversion (x : WithLp 2 (E × ℝ)).fst
    (dist (x : WithLp 2 (E × ℝ)) (WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst, (0 : ℝ))))
    (dist_ne_zero.2 (coe_ne_toLp x _)) x v
  rw [← hι, div_self (dist_ne_zero.2 (coe_ne_toLp x _)), one_pow, one_smul,
    reflection_vertical] at h1
  have h2 := tangentSpaceCastModel_mfderiv_similarity 1 one_pos (LinearIsometryEquiv.neg ℝ)
    ((2 : ℝ) • (x : WithLp 2 (E × ℝ)).fst) (ι x)
    (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ι x v)
  rw [← hσ, one_smul] at h2
  change (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (σ * ι) x v) = -v
  rw [hcomp]
  change tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (σ (ι x))
      (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) σ (ι x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ι x v)) =
    -(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v)
  rw [h2]
  rw [h1]
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp [tangentSpaceCastModel])
    (by simp [tangentSpaceCastModel]))

/-- The upper half-space model over any real inner product space `E` is a Riemannian symmetric
space: it is connected (indeed contractible) and `geodesicSymmetry x` is an isometry fixing `x`
with differential `-id` at `x`. -/
theorem isRiemannianSymmetricSpace :
    CliffAuto.BlackBox.IsRiemannianSymmetricSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  ⟨inferInstance, fun x => ⟨geodesicSymmetry x, geodesicSymmetry_apply_self x,
    mfderiv_geodesicSymmetry x⟩⟩

/-- **Black box `UpperHalfSpaceSymmetric` discharged.** For every `m`, Tau Ceti's upper
half-space model `UpperHalfSpace ℝᵐ` is a Riemannian symmetric space. -/
theorem upperHalfSpaceSymmetric : CliffAuto.BlackBox.UpperHalfSpaceSymmetric :=
  fun _ => isRiemannianSymmetricSpace

section Corollary

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Representability.SymSpace
open CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684
open CliffAuto.Representability.SymSpaceManifold

/-- `SymSpaceManifold.symmetric_space_isometric_action` without its black-box hypothesis:
`ℋ^{n+1}` is a Riemannian symmetric space on which `SL_2(C_n)` and `Spin_Q(ℝ)` act transitively
by Riemannian isometries, with stabilizers `SU_2(C_n)` and `K` of `i_n`. -/
theorem symmetric_space_isometric_action (p : ℕ) :
    CliffAuto.BlackBox.IsRiemannianSymmetricSpace 𝓘(ℝ, Amb p) (UH p) ∧
    (∀ g : sl2U p, ∃ Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p), ∀ x, Φ x = g • x) ∧
    (∀ z : spinU p, ∃ Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p), ∀ x, Φ x = z • x) ∧
    MulAction.IsPretransitive (sl2U p) (UH p) ∧ MulAction.IsPretransitive (spinU p) (UH p) ∧
    MulAction.stabilizer (sl2U p) (base p) = su2U p ∧
    MulAction.stabilizer (spinU p) (base p) = KU p :=
  SymSpaceManifold.symmetric_space_isometric_action upperHalfSpaceSymmetric

end Corollary

end CliffAuto.Representability.UpperHalfSpaceSymmetric

