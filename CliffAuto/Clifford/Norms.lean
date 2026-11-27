import CliffAuto.Clifford.Basic

/-!
# `lem:norms-of-vectors`: the quadratic equation of a Clifford vector

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L1630-1644.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-09, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra Polynomial TensorProduct

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-! ### Trace and norm of a Clifford vector -/

theorem bar_vec (r : R) (w : W) :
    bar q (algebraMap R (Clf q) r + clfι q w) = algebraMap R (Clf q) r - clfι q w := by
  rw [map_add, bar_algebraMap, bar_ι, sub_eq_add_neg]

/-- `trd(v_0 + v_W) = 2 v_0` (proof of `lem:norms-of-vectors`, L1638). -/
theorem trd_vec (r : R) (w : W) :
    trd q (algebraMap R (Clf q) r + clfι q w) = algebraMap R (Clf q) (2 * r) := by
  rw [trd, bar_vec, map_mul, map_ofNat]; noncomm_ring

/-- `nrd(v_0 + v_W) = v_0^2 - v_W^2 = v_0^2 + q(v_W)` (proof of `lem:norms-of-vectors`, L1638). -/
theorem nrd_vec (r : R) (w : W) :
    nrd q (algebraMap R (Clf q) r + clfι q w) = algebraMap R (Clf q) (r ^ 2 + q w) := by
  have hc : clfι q w * algebraMap R (Clf q) r = algebraMap R (Clf q) r * clfι q w :=
    (Algebra.commutes r _).symm
  rw [nrd, bar_vec, map_add, map_pow]
  have := clfι_sq q w
  calc (algebraMap R (Clf q) r + clfι q w) * (algebraMap R (Clf q) r - clfι q w)
      = algebraMap R (Clf q) r ^ 2 - clfι q w * clfι q w := by
        rw [add_mul, mul_sub, mul_sub, hc]; noncomm_ring
    _ = _ := by rw [this, sub_neg_eq_add]

/-- `lem:norms-of-vectors`, first assertion (`cliff-revised-revision-01-auto.tex`, L1630-1632):
for a Clifford vector `v`, `v^2 - (trd v) v + nrd v = 0`.

Divergence: the hypothesis `v ∉ R` of the manuscript is dropped (the identity holds for every
Clifford vector), so this is a strengthening. Paper convention `Clf q = CliffordAlgebra (-q)`. -/
theorem norms_of_vectors {v : Clf q} (hv : v ∈ Vec q) :
    v * v - trd q v * v + nrd q v = 0 := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).mp hv
  have hc : clfι q w * algebraMap R (Clf q) r = algebraMap R (Clf q) r * clfι q w :=
    (Algebra.commutes r _).symm
  rw [trd, nrd, bar_vec]
  set a := algebraMap R (Clf q) r
  set b := clfι q w
  rw [show (a + b) * (a + b) - (a + b + (a - b)) * (a + b) + (a + b) * (a - b) =
      (2 : ℤ) • (b * a - a * b) by noncomm_ring, hc, sub_self, smul_zero]

/-! ### Coordinates `Clf(W,q) → R` and `Clf(W,q) → W`

If `q` has a (not necessarily symmetric) companion bilinear form `B` with `B(w,w) = q(w)`,
then `CliffordAlgebra.changeForm` identifies `Clf(W,q)` with the exterior algebra as an
`R`-module, sending `r + ι w` to `r + ι w`. This works in every characteristic. -/

section Coords

variable {q}
variable {B : LinearMap.BilinForm R W} (hB : B.toQuadraticMap = q)

include hB in
private theorem companion_proof : B.toQuadraticMap = (0 : QuadraticForm R W) - (-q) := by
  rw [zero_sub, neg_neg, hB]

/-- The `W`-coordinate of an element of `Clf(W,q)`, transported from the exterior algebra. -/
noncomputable def imCoord : Clf q →ₗ[R] W :=
  ExteriorAlgebra.ιInv ∘ₗ changeForm (companion_proof hB)

theorem imCoord_algebraMap (r : R) : imCoord hB (algebraMap R (Clf q) r) = 0 := by
  simp only [imCoord, LinearMap.comp_apply]
  rw [changeForm_algebraMap]
  simp [ExteriorAlgebra.ιInv, TrivSqZeroExt.algebraMap_eq_inl]

theorem imCoord_ι (w : W) : imCoord hB (clfι q w) = w := by
  simp only [imCoord, LinearMap.comp_apply]
  rw [changeForm_ι]
  exact ExteriorAlgebra.ι_leftInverse w

end Coords

/-- Every quadratic form on a projective module has a companion bilinear form `B` with
`B(w,w) = q(w)` (no hypothesis on `2`). -/
theorem exists_bilinForm_toQuadraticMap [Module.Projective R W] :
    ∃ B : LinearMap.BilinForm R W, B.toQuadraticMap = q := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R W)
  classical
  let : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let QF : QuadraticForm R (W →₀ R) := q.comp (Finsupp.linearCombination R id)
  let BF : LinearMap.BilinForm R (W →₀ R) := QF.toBilin (Finsupp.basisSingleOne)
  refine ⟨BF.compl₁₂ s s, ?_⟩
  ext w
  have h1 : BF (s w) (s w) = QF (s w) := by
    rw [← LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.toQuadraticMap_toBilin]
  have h2 : Finsupp.linearCombination R id (s w) = w := by
    simpa using congrArg (fun f : W →ₗ[R] W => f w) hs
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply, h1, QF,
    QuadraticMap.comp_apply, h2]

/-- `lem:norms-of-vectors`, second assertion (`cliff-revised-revision-01-auto.tex`,
L1632-1633): if `R` is an integral domain with fraction field `K`, and `v` is a Clifford vector
with `v ∉ R`, then `x^2 - (trd v) x + nrd v` is the minimal polynomial of `v` over `K`.

Conventions and divergences:
* `W` is assumed projective, the standing assumption of the section (L1224: "projective of
  finite constant rank"; finiteness and constant rank are not needed). The proof's use of
  projectivity (L1641) is the same.
* "The minimal polynomial of `v` over `K`" is read in the `K`-algebra `K ⊗_R Clf(W,q)`,
  i.e. of `1 ⊗ v`. The proof in the paper works in `Clf(q_K)`; the two algebras are
  isomorphic (Mathlib's `CliffordAlgebra.equivBaseChange`, stated there only when `2` is
  invertible), and the tensor form avoids any hypothesis on `2`.
* `trd v`, `nrd v ∈ Clf(W,q)` are given as images of `t, n ∈ R` (`ht`, `hn`); such `t, n`
  exist by `trd_vec`, `nrd_vec`.
* Paper convention `Clf q = CliffordAlgebra (-q)`. -/
theorem minpoly_of_vec [IsDomain R] [Module.Projective R W]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {v : Clf q} (hv : v ∈ Vec q) (hvR : ¬ IsScalar q v) {t n : R}
    (ht : trd q v = algebraMap R (Clf q) t) (hn : nrd q v = algebraMap R (Clf q) n) :
    minpoly K ((1 : K) ⊗ₜ[R] v) = X ^ 2 - C (algebraMap R K t) * X + C (algebraMap R K n) := by
  set x : K ⊗[R] Clf q := (1 : K) ⊗ₜ[R] v with hxdef
  set P : K[X] := X ^ 2 - C (algebraMap R K t) * X + C (algebraMap R K n) with hP
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).mp hv
  have hw : w ≠ 0 := by
    rintro rfl
    exact hvR ⟨r, by simp⟩
  -- `P` annihilates `x`
  have hPx : aeval x P = 0 := by
    have hrel := norms_of_vectors q hv
    rw [ht, hn] at hrel
    have hPR : P = (X ^ 2 - C t * X + C n : R[X]).map (algebraMap R K) := by simp [hP]
    rw [hPR, aeval_map_algebraMap, hxdef, ← Algebra.TensorProduct.includeRight_apply,
      aeval_algHom_apply]
    rw [show aeval (algebraMap R (Clf q) r + clfι q w) (X ^ 2 - C t * X + C n : R[X]) = 0 by
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, sq]; exact hrel, map_zero]
  have hPmonic : P.Monic := by rw [hP]; monicity!
  have hPdeg : P.natDegree = 2 := by rw [hP]; compute_degree!
  have hint : IsIntegral K x := ⟨P, hPmonic, hPx⟩
  -- `x` is not a scalar
  have hxnot : x ∉ (algebraMap K (K ⊗[R] Clf q)).range := by
    rintro ⟨c, hc⟩
    obtain ⟨B, hB⟩ := exists_bilinForm_toQuadraticMap q
    have h1 := congrArg ((imCoord hB).baseChange K) hc
    rw [hxdef, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, map_add, imCoord_algebraMap,
      imCoord_ι, zero_add, ← map_one (algebraMap R (Clf q)), imCoord_algebraMap,
      TensorProduct.tmul_zero] at h1
    have hinj : Function.Injective ((Algebra.linearMap R K).rTensor W) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective R K)
    have h2 : (Algebra.linearMap R K).rTensor W ((1 : R) ⊗ₜ[R] w) =
        (Algebra.linearMap R K).rTensor W 0 := by
      rw [LinearMap.rTensor_tmul, map_zero, Algebra.linearMap_apply, map_one]; exact h1.symm
    have h3 := congrArg (TensorProduct.lid R W) (hinj h2)
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h3
    exact hw h3
  have : Nontrivial (K ⊗[R] Clf q) := ⟨⟨x, 0, fun h0 => hxnot ⟨0, by rw [h0, map_zero]⟩⟩⟩
  have hdvd : minpoly K x ∣ P := minpoly.dvd K x hPx
  have hdeg1 : (minpoly K x).natDegree ≠ 1 := fun h => hxnot (minpoly.natDegree_eq_one_iff.mp h)
  have hpos := minpoly.natDegree_pos hint
  have hle : (minpoly K x).natDegree ≤ 2 := by
    have := Polynomial.natDegree_le_of_dvd hdvd hPmonic.ne_zero
    rwa [hPdeg] at this
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hPmonic hdvd
    (by omega)).symm

end CliffAuto.Clifford
