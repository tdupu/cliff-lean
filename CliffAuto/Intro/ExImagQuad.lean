import CliffAuto.Clifford.Basic

/-!
# Example [Imaginary Quadratic Fields] (`cliff-revised-revision-01-auto.tex` L1144-1147)

> For a unary quadratic form `q(x) = dx^2` where `d` is an integer, we have
> `Clf(ℤ,q) ≅ ℤ[x]/(x^2+d)`, and when `-d` is not a square we further have
> `Clf(ℤ,q) ≅ ℤ[√-d]` and `Clf(ℚ,q_ℚ) ≅ ℚ(√-d)`.

Main declarations:
* `clfEquivAdjoinRoot` : `Clf(R, dx^2) ≃ₐ[R] R[x]/(x^2+d)` for every commutative ring `R` and
  `d : R` (the case `R = ℤ` is the first claim, `clfZ_equiv_adjoinRoot`);
* `clfZ_equiv_zsqrtd` : `Clf(ℤ, dx^2) ≃ₐ[ℤ] ℤ√(-d)` (Mathlib's formal ring `Zsqrtd (-d)`);
* `clfZ_equiv_adjoin` : if `-d` is not a square and `s ∈ ℂ` has `s^2 = -d`, then
  `Clf(ℤ, dx^2) ≃ₐ[ℤ] ℤ[s] ⊆ ℂ` (the second claim, `ℤ[√-d]` read as a subring of `ℂ`);
* `clfQ_equiv_adjoin` : if `-d` is not a square, `Clf(ℚ, dx^2) ≃ₐ[ℚ] ℚ(s) ⊆ ℂ` (third claim),
  and `clfQ_isField`.

## Conventions and divergences

* The paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)` (`Clf q` of
  `CliffAuto.Clifford.Basic`). With this convention the generator `x = ι(1)` satisfies
  `x^2 = -d`, which is exactly the relation `x^2 + d = 0` of the printed `ℤ[x]/(x^2+d)`:
  no sign mismatch.
* `q_ℚ` is taken to be the form `dx^2` on `ℚ` (the scalar extension of `q`).
* `√-d` is any `s ∈ ℂ` with `s^2 = -d`; `ℤ[√-d]` is `Algebra.adjoin ℤ {s}` and `ℚ(√-d)` is
  the intermediate field `ℚ⟮s⟯` of `ℂ/ℚ`.
* Hypothesis "`-d` is not a square": stated as `¬ IsSquare (-d)` in `ℤ`. It is needed: if
  `-d = m^2` then `ℤ[√-d] = ℤ ⊆ ℂ` has rank 1 while `Clf(ℤ,q)` has rank 2. Over `ℚ` the
  condition needed is "`-d` not a square in `ℚ`", which for an integer is equivalent
  (`Rat.isSquare_intCast_iff`). The isomorphism with Mathlib's formal ring `ℤ√(-d)`
  (`clfZ_equiv_zsqrtd`) holds without the hypothesis.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Intro.ImagQuad

open CliffordAlgebra CliffAuto.Clifford Polynomial
open scoped IntermediateField
open AdjoinRoot (root of)

section General

variable {R : Type*} [CommRing R]

/-- The unary form `q(x) = d x^2` on `R`. -/
def unaryForm (d : R) : QuadraticForm R R := d • QuadraticMap.sq

theorem unaryForm_apply (d x : R) : unaryForm d x = d * (x * x) := by
  simp [unaryForm, QuadraticMap.sq_apply]

/-- The polynomial `x^2 + d`. -/
noncomputable abbrev xsqd (d : R) : R[X] := X ^ 2 + C d

/-- The generator `x = ι(1)` of `Clf(R, dx^2)` satisfies `x^2 = -d`. -/
theorem gen_sq (d : R) :
    clfι (unaryForm d) 1 * clfι (unaryForm d) 1 = -algebraMap R _ d := by
  rw [clfι_sq, unaryForm_apply, mul_one, mul_one]

theorem root_sq (d : R) : root (xsqd d) * root (xsqd d) = -of (xsqd d) d := by
  have h := AdjoinRoot.eval₂_root (xsqd d)
  simp only [eval₂_add, eval₂_X_pow, eval₂_C] at h
  linear_combination h

/-- `Clf(R, dx^2) → R[x]/(x^2+d)`, `ι(r) ↦ r x`. -/
noncomputable def toAdj (d : R) : Clf (unaryForm d) →ₐ[R] AdjoinRoot (xsqd d) :=
  CliffordAlgebra.lift (-unaryForm d)
    ⟨LinearMap.toSpanSingleton R _ (root (xsqd d)), fun r => by
      rw [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm, root_sq, neg_apply,
        unaryForm_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      simp only [map_neg, map_mul]
      ring⟩

theorem toAdj_ι (d r : R) : toAdj d (clfι (unaryForm d) r) = r • root (xsqd d) := by
  rw [toAdj, clfι, CliffordAlgebra.lift_ι_apply]
  rfl

/-- `R[x]/(x^2+d) → Clf(R, dx^2)`, `x ↦ ι(1)`. -/
noncomputable def ofAdj (d : R) : AdjoinRoot (xsqd d) →ₐ[R] Clf (unaryForm d) :=
  Ideal.Quotient.liftₐ _ (aeval (clfι (unaryForm d) 1)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    have : aeval (clfι (unaryForm d) 1) (xsqd d) = 0 := by
      rw [xsqd, map_add, map_pow, aeval_X, aeval_C, pow_two, gen_sq, neg_add_cancel]
    rw [this, mul_zero]

theorem ofAdj_root (d : R) : ofAdj d (root (xsqd d)) = clfι (unaryForm d) 1 := by
  change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ X) = _
  rw [Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)

/-- **`Clf(R, dx^2) ≅ R[x]/(x^2+d)`** for any commutative ring `R` and `d ∈ R`. -/
noncomputable def clfEquivAdjoinRoot (d : R) : Clf (unaryForm d) ≃ₐ[R] AdjoinRoot (xsqd d) :=
  AlgEquiv.ofAlgHom (toAdj d) (ofAdj d)
    (AdjoinRoot.algHom_ext (by simp [ofAdj_root, toAdj_ι]))
    (CliffordAlgebra.hom_ext (LinearMap.ext_ring (by simp [toAdj_ι, ofAdj_root])))

theorem clfEquivAdjoinRoot_ι (d : R) :
    clfEquivAdjoinRoot d (clfι (unaryForm d) 1) = root (xsqd d) := by
  simp [clfEquivAdjoinRoot, toAdj_ι]

end General

/-! ### Over `ℤ` -/

/-- **`Clf(ℤ,q) ≅ ℤ[x]/(x^2+d)`** for `q(x) = dx^2` (L1145). -/
noncomputable def clfZ_equiv_adjoinRoot (d : ℤ) :
    Clf (unaryForm d) ≃ₐ[ℤ] AdjoinRoot (X ^ 2 + C d) :=
  clfEquivAdjoinRoot d

/-- `ℤ[x]/(x^2+d) ≅ ℤ√(-d)` (Mathlib's formal quadratic ring), `x ↦ √(-d)`. -/
noncomputable def adjoinRoot_equiv_zsqrtd (d : ℤ) : AdjoinRoot (xsqd d) ≃+* ℤ√(-d) :=
  RingEquiv.ofRingHom
    (AdjoinRoot.lift (Int.castRingHom _) Zsqrtd.sqrtd (by
      rw [xsqd, eval₂_add, eval₂_X_pow, eval₂_C, pow_two, Zsqrtd.dmuld]
      simp))
    (Zsqrtd.lift ⟨root (xsqd d), by rw [root_sq]; simp⟩)
    (Zsqrtd.hom_ext _ _ (by simp))
    (AdjoinRoot.algHom_ext (R := ℤ) (g₁ := RingHom.toIntAlgHom _) (g₂ := AlgHom.id ℤ _)
      (by
        change Zsqrtd.lift _ (AdjoinRoot.lift _ _ _ (root _)) = root _
        rw [AdjoinRoot.lift_root]
        simp) |> congrArg AlgHom.toRingHom)

/-- **`Clf(ℤ,q) ≅ ℤ√(-d)`** with Mathlib's formal ring `ℤ√(-d)`; holds for every `d`. -/
noncomputable def clfZ_equiv_zsqrtd (d : ℤ) : Clf (unaryForm d) ≃ₐ[ℤ] ℤ√(-d) :=
  (clfEquivAdjoinRoot d).trans (adjoinRoot_equiv_zsqrtd d).toIntAlgEquiv

/-- **`Clf(ℤ,q) ≅ ℤ[√-d] ⊆ ℂ`** when `-d` is not a square (L1145-1146). -/
noncomputable def clfZ_equiv_adjoin (d : ℤ) (hd : ¬ IsSquare (-d)) (s : ℂ) (hs : s * s = -d) :
    Clf (unaryForm d) ≃ₐ[ℤ] Algebra.adjoin ℤ ({s} : Set ℂ) := by
  let r : {r : ℂ // r * r = ((-d : ℤ) : ℂ)} := ⟨s, by push_cast; exact hs⟩
  have hinj : Function.Injective (Zsqrtd.lift r) :=
    Zsqrtd.lift_injective r fun n hn => hd ⟨n, hn⟩
  let f : ℤ√(-d) →ₐ[ℤ] ℂ := (Zsqrtd.lift r).toIntAlgHom
  have hrange : f.range = Algebra.adjoin ℤ {s} := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      change (z.re : ℂ) + z.im * s ∈ _
      refine add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) ?_)
      exact Algebra.subset_adjoin rfl
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨Zsqrtd.sqrtd, by simp [f, r]⟩
  exact (clfZ_equiv_zsqrtd d).trans
    ((AlgEquiv.ofInjective f hinj).trans (Subalgebra.equivOfEq _ _ hrange))

/-! ### Over `ℚ` -/

theorem xsqd_irreducible (d : ℤ) (hd : ¬ IsSquare (-d)) : Irreducible (xsqd (d : ℚ)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · rw [xsqd, natDegree_X_pow_add_C]; simp
  · apply hd
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨x, ?_⟩
    simp only [IsRoot, xsqd, eval_add, eval_pow, eval_X, eval_C] at hx
    push_cast
    linear_combination -hx

theorem minpoly_eq (d : ℤ) (hd : ¬ IsSquare (-d)) (s : ℂ) (hs : s * s = -d) :
    xsqd (d : ℚ) = minpoly ℚ s := by
  refine minpoly.eq_of_irreducible_of_monic (xsqd_irreducible d hd) ?_ ?_
  · rw [xsqd, map_add, map_pow, aeval_X, aeval_C, pow_two, hs]
    simp
  · exact monic_X_pow_add_C _ (by norm_num)

/-- **`Clf(ℚ,q_ℚ) ≅ ℚ(√-d)`** when `-d` is not a square (L1146). -/
noncomputable def clfQ_equiv_adjoin (d : ℤ) (hd : ¬ IsSquare (-d)) (s : ℂ) (hs : s * s = -d) :
    Clf (unaryForm (d : ℚ)) ≃ₐ[ℚ] ℚ⟮s⟯ :=
  have hint : IsIntegral ℚ s :=
    ⟨xsqd (d : ℚ), monic_X_pow_add_C _ (by norm_num), by
      rw [eval₂_eq_eval_map, xsqd, Polynomial.map_add, Polynomial.map_pow, map_X, map_C,
        eval_add, eval_pow, eval_X, eval_C, pow_two, hs]
      simp⟩
  (clfEquivAdjoinRoot (d : ℚ)).trans
    ((minpoly_eq d hd s hs).symm ▸ IntermediateField.adjoinRootEquivAdjoin ℚ hint)

/-- In particular `Clf(ℚ, q_ℚ)` is a field when `-d` is not a square. -/
theorem clfQ_isField (d : ℤ) (hd : ¬ IsSquare (-d)) : IsField (Clf (unaryForm (d : ℚ))) := by
  have := Fact.mk (xsqd_irreducible d hd)
  exact MulEquiv.isField (Field.toIsField _) (clfEquivAdjoinRoot (d : ℚ)).toMulEquiv

end CliffAuto.Intro.ImagQuad
