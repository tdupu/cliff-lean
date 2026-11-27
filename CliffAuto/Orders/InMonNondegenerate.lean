import CliffAuto.Orders.ClosedUnderConj

/-!
# The two Clifford monoids differ for nondegenerate isotropic forms

`CliffAuto.Clifford.InMonBridge.inMon_iff_cliffordMonoid_of_strong` identifies the
generator/zero monoid `InMon` (auto-tex L404, `C^mon = C^× ∪ {0}`) with the
norm/adjoint-preservation monoid `cliffordMonoid` (`defn:CliffordGroup`, L1300-1305)
under strong anisotropy. This file shows that nondegeneracy alone does not suffice.

* `isotropic_mem_cliffordMonoid`: over any commutative ring, a vector `w` with
  `q w = 0` lies in `cliffordMonoid q`.
* `not_inMon_of_isotropic`: if moreover `clfι q w ≠ 0`, it is not in `InMon q`, since
  `(clfι q w)^2 = 0` and so it is not a unit.
* `hyp` / `hyp_nondegenerate`: the hyperbolic plane `q(x, y) = x y` on `ℚ × ℚ`,
  which is nondegenerate.
* `not_inMon_iff_cliffordMonoid_hyp`: for `hyp`, `InMon` and `cliffordMonoid`
  disagree at `clfι hyp (1, 0)`.
* `unipotent_not_isSL2_hyp`: the matrix `(1 v; 0 1)` with `v = clfι hyp (1, 0)` has
  entries in `cliffordMonoid`, pseudodeterminant `1` and the vector conditions, but is
  not `IsSL2`, because `IsSL2` requires `InMon` entries.

Bearing on the manuscript: L404 introduces `C_n^mon = C_n^× ∪ {0}` only for the
Euclidean `C_n`, which is anisotropic, so it is not contradicted. `defn:CliffordGroup`
is stated over a general `R` and never claims the two agree. The statements that use
the two interchangeably (`thm:gl2-short` L1688, the transpose-closure lemma L1674,
`cor:no-zero-divisors` L2754) all assume strong anisotropy, and L639-640 explicitly
allows zero-divisors in `𝒪^mon`. So the manuscript is consistent here; the example
shows that its strong-anisotropy hypotheses cannot be weakened to nondegeneracy.
-/

namespace CliffAuto.Orders.InMonNondegenerate

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj

section General

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  (q : QuadraticForm R W)

theorem clfι_sq_of_isotropic {w : W} (hw : q w = 0) : clfι q w * clfι q w = 0 := by
  rw [clfι_sq, hw, map_zero, neg_zero]

/-- A vector `w` with `q w = 0` lies in the norm/adjoint-preservation Clifford monoid
`cliffordMonoid q` (`defn:CliffordGroup`, L1300-1305). No hypothesis on `R` or `q`. -/
theorem isotropic_mem_cliffordMonoid {w : W} (hw : q w = 0) :
    clfι q w ∈ cliffordMonoid q := by
  refine ⟨⟨0, ?_⟩, fun v hv => ?_⟩
  · change clfι q w * bar q (clfι q w) = _
    rw [bar_ι, mul_neg, clfι_sq_of_isotropic q hw, neg_zero, map_zero]
  · obtain ⟨r, u, rfl⟩ := (mem_Vec_iff q v).1 hv
    have hr : clfι q w * algebraMap R (Clf q) r * clfι q w = 0 := by
      rw [← Algebra.commutes, mul_assoc, clfι_sq_of_isotropic q hw, mul_zero]
    rw [transpose_ι, mul_add, add_mul, hr, zero_add, clfι, ι_mul_ι_mul_ι]
    exact clfι_mem_Vec q _

end General

section Field

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- A nonzero square-zero element of `Clf q` is not in the generator/zero monoid
`InMon q` (auto-tex L404): it is nonzero and not a unit. -/
theorem not_inMon_of_isotropic {w : W} (hw : q w = 0) (hne : clfι q w ≠ 0) :
    ¬ InMon q (clfι q w) := by
  rintro (h | ⟨u, -, hu⟩)
  · exact hne h
  · apply hne
    have h0 : (u : Clf q) * u = 0 := by rw [hu]; exact clfι_sq_of_isotropic q hw
    calc clfι q w = (↑u⁻¹ : Clf q) * (u * u) := by rw [← mul_assoc, Units.inv_mul, one_mul, hu]
      _ = 0 := by rw [h0, mul_zero]

end Field

section Hyperbolic

/-- The hyperbolic plane `q(x, y) = x y` on `ℚ × ℚ`. -/
def hyp : QuadraticForm ℚ (ℚ × ℚ) :=
  QuadraticMap.linMulLin (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

theorem hyp_apply (x : ℚ × ℚ) : hyp x = x.1 * x.2 := rfl

/-- The hyperbolic plane is nondegenerate (Mathlib's `QuadraticMap.Nondegenerate`, the
hypothesis of `generated_by_clifford_vectors` and of the `InMonBridge` results). -/
theorem hyp_nondegenerate : hyp.Nondegenerate := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨a, b⟩ hm
  obtain ⟨h0, h⟩ := QuadraticMap.mem_radical_iff'.1 hm
  have h1 := h (0, 1)
  have h2 := h (1, 0)
  simp only [hyp_apply, Prod.mk_add_mk] at h0 h1 h2
  have ha : a = 0 := by linarith
  have hb : b = 0 := by subst ha; linarith
  simp [ha, hb]

/-- A representation of `Clf hyp = CliffordAlgebra (-hyp)` on `ℚ²`:
`(x, y) ↦ (0 x; -y 0)`, whose square is `-x y`. -/
def hypRep : ℚ × ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun x := !![0, x.1; -x.2, 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hypRep_sq (x : ℚ × ℚ) :
    hypRep x * hypRep x = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((-hyp) x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hypRep, hyp_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal, mul_comm]

theorem clfι_hyp_ne_zero : clfι hyp ((1, 0) : ℚ × ℚ) ≠ 0 := by
  intro h
  have := congrArg (CliffordAlgebra.lift (-hyp) ⟨hypRep, hypRep_sq⟩) h
  rw [clfι, lift_ι_apply, map_zero] at this
  have h01 := congrFun (congrFun this 0) 1
  simp [hypRep] at h01

/-- **Counterexample.** For the nondegenerate isotropic hyperbolic plane `hyp` over `ℚ`,
the isotropic vector `v = clfι hyp (1, 0)` lies in `cliffordMonoid hyp`
(`defn:CliffordGroup`) but not in `InMon hyp` (`C^× ∪ {0}`, auto-tex L404). So
`InMonBridge.inMon_iff_cliffordMonoid_of_strong` does not hold with strong anisotropy
weakened to nondegeneracy. -/
theorem not_inMon_iff_cliffordMonoid_hyp :
    hyp.Nondegenerate ∧ clfι hyp ((1, 0) : ℚ × ℚ) ∈ cliffordMonoid hyp ∧
      ¬ InMon hyp (clfι hyp ((1, 0) : ℚ × ℚ)) := by
  have hw : hyp ((1, 0) : ℚ × ℚ) = 0 := by simp [hyp_apply]
  exact ⟨hyp_nondegenerate, isotropic_mem_cliffordMonoid hyp hw,
    not_inMon_of_isotropic hyp hw clfι_hyp_ne_zero⟩

/-- The two encodings of the Clifford monoid are not equal for `hyp`. -/
theorem inMon_ne_cliffordMonoid_hyp :
    ¬ ∀ x : Clf hyp, InMon hyp x ↔ x ∈ cliffordMonoid hyp := fun h =>
  not_inMon_iff_cliffordMonoid_hyp.2.2
    ((h _).2 not_inMon_iff_cliffordMonoid_hyp.2.1)

/-- The unipotent `g = (1 v; 0 1)` with `v = clfι hyp (1, 0)` has all entries in
`cliffordMonoid hyp`, pseudodeterminant `1`, and `a b^*, c d^* ∈ Vec`, but it is not
`IsSL2` (`eqn:clifford-algebraic`, L407-411), since `IsSL2` asks for `InMon` entries.
So for isotropic forms an `SL_2` built from `defn:CliffordGroup` and one built from
`C^× ∪ {0}` differ. -/
theorem unipotent_not_isSL2_hyp :
    let g : Matrix (Fin 2) (Fin 2) (Clf hyp) := !![1, clfι hyp (1, 0); 0, 1]
    (∀ i j, g i j ∈ cliffordMonoid hyp) ∧ pseudodet hyp g = 1 ∧
      g 0 0 * transpose hyp (g 0 1) ∈ Vec hyp ∧
      g 1 0 * transpose hyp (g 1 1) ∈ Vec hyp ∧ ¬ IsSL2 hyp g := by
  intro g
  have hv := not_inMon_iff_cliffordMonoid_hyp.2.1
  refine ⟨?_, ?_, ?_, ?_, fun h => not_inMon_iff_cliffordMonoid_hyp.2.2 (h.mon 0 1)⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (cliffordMonoid hyp).one_mem
    · exact hv
    · exact Generation.para_mem_cliffordMonoid hyp (Submodule.zero_mem _)
    · exact (cliffordMonoid hyp).one_mem
  · simp [g, pseudodet]
  · simpa [g, transpose_ι] using clfι_mem_Vec hyp ((1, 0) : ℚ × ℚ)
  · simp [g]

end Hyperbolic

end CliffAuto.Orders.InMonNondegenerate
