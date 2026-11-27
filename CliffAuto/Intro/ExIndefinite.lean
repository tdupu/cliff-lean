import CliffAuto.Clifford.Bott
import CliffAuto.Clifford.Bott1

/-!
# Example [Indefinite Clifford Numbers] (`cliff-revised-revision-01-auto.tex` L1163-1166)

> For integers `p,q ≥ 0` (here `q` is not a quadratic form) we use
> `C_{p,q} = Clf(ℝ^{p+q}, x_1^2+⋯+x_p^2 - y_1^2-⋯-y_q^2)`.
> These are going to appear in our "Bott Periodicity" relations in
> Lemmas `lem:bott2` and `thm:bott1`.

We define `Cpq p q` and check how it matches the Lean formalization of `lem:bott2`
(`CliffAuto/Clifford/Bott.lean`). That file does not mention `C_{p,q}`: it is stated for an
arbitrary quadratic space `q` over an arbitrary commutative ring. Specialising it to the
form of `C_{p,q}` gives `eqn:real-bott` (`C_{p,q} ≅ (C_{p+1,q})_+`, L2036), proved here as
`Cpq_equiv_even`. Likewise `thm:bott1` (`CliffAuto/Clifford/Bott1.lean`, `bott1Iota`) applied to
the form of `C_{p,q}` gives `M_2(C_{p,q}) ≅ C_{p+1,q+1}` (`matrix_Cpq_equiv`), which for
`(p,q) = (n-1,0)` is the paper's `M_2(𝒞_n) ≅ C_{n,1}` (L2040). We also record that `C_{n,0}` is the Clifford-number algebra
`Clf(ℝ^n, x_1^2+⋯+x_n^2)` of the example [Clifford Numbers] (L1133), i.e. `C_{n,0} = 𝒞_{n+1}`.

## Conventions and divergences

* The paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`, as in
  `CliffAuto.Clifford.Basic` (`Clf q`). So in `C_{p,q}` the `p` generators of the
  `x`-coordinates square to `-1` and the `q` generators of the `y`-coordinates square to
  `+1` (`Cpq_x_sq`, `Cpq_y_sq`).
* `ℝ^{p+q}` with coordinates `(x_1,…,x_p,y_1,…,y_q)` is modelled as
  `(Fin p → ℝ) × (Fin q → ℝ)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Intro.Indefinite

open CliffordAlgebra CliffAuto.Clifford

/-- The form `x_1^2+⋯+x_p^2 - y_1^2-⋯-y_q^2` on `ℝ^{p+q} = ℝ^p × ℝ^q` (L1164). -/
noncomputable def indefForm (p q : ℕ) : QuadraticForm ℝ ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (QuadraticMap.weightedSumSquares ℝ (1 : Fin p → ℝ)).prod
    (-QuadraticMap.weightedSumSquares ℝ (1 : Fin q → ℝ))

theorem indefForm_apply (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    indefForm p q v = (∑ i, v.1 i * v.1 i) - ∑ j, v.2 j * v.2 j := by
  simp [indefForm, sub_eq_add_neg]

/-- **Example [Indefinite Clifford Numbers]** (L1163-1166):
`C_{p,q} = Clf(ℝ^{p+q}, x_1^2+⋯+x_p^2 - y_1^2-⋯-y_q^2)`, in the paper's convention
`Clf q = CliffordAlgebra (-q)`. -/
abbrev Cpq (p q : ℕ) : Type := Clf (indefForm p q)

/-- The generator of the `x_i`-coordinate squares to `-1` (paper convention). -/
theorem Cpq_x_sq (p q : ℕ) (i : Fin p) :
    clfι (indefForm p q) (Pi.single i 1, 0) * clfι (indefForm p q) (Pi.single i 1, 0) = -1 := by
  rw [clfι_sq, indefForm_apply]
  simp [Pi.single_apply]

/-- The generator of the `y_j`-coordinate squares to `+1` (paper convention). -/
theorem Cpq_y_sq (p q : ℕ) (j : Fin q) :
    clfι (indefForm p q) (0, Pi.single j 1) * clfι (indefForm p q) (0, Pi.single j 1) = 1 := by
  rw [clfι_sq, indefForm_apply]
  simp [Pi.single_apply]

/-! ### `C_{n,0}` is the algebra of Clifford numbers -/

/-- `C_{n,0} ≅ Clf(ℝ^n, x_1^2+⋯+x_n^2)`, the Clifford numbers `𝒞_{n+1}` of L1133-1135. -/
noncomputable def Cn0_equiv (n : ℕ) :
    Cpq n 0 ≃ₐ[ℝ] Clf (QuadraticMap.weightedSumSquares ℝ (1 : Fin n → ℝ)) :=
  CliffordAlgebra.equivOfIsometry
    { LinearEquiv.prodUnique with
      map_app' := fun v => by
        simp [indefForm, LinearEquiv.prodUnique] }

/-! ### Matching `lem:bott2` (`Bott.lean`): `C_{p,q} ≅ (C_{p+1,q})_+` -/

/-- The linear isomorphism `((x,y),t) ↦ ((t,x),y)` from the space of `bottForm (indefForm p q)`
(the paper's `q + x_0^2`, L2012) onto `ℝ^{p+1} × ℝ^q`. -/
noncomputable def bottLin (p q : ℕ) :
    (((Fin p → ℝ) × (Fin q → ℝ)) × ℝ) ≃ₗ[ℝ] ((Fin (p + 1) → ℝ) × (Fin q → ℝ)) where
  toFun v := (Fin.cons v.2 v.1.1, v.1.2)
  invFun w := ((Fin.tail w.1, w.2), w.1 0)
  map_add' v w := by
    ext i
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  map_smul' c v := by
    ext i
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  left_inv v := by simp
  right_inv w := by
    ext i
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    · simp

/-- The form `q + x_0^2` of `lem:bott2` for `q = indefForm p q` is isometric to the form of
`C_{p+1,q}` (as negated forms, i.e. in Mathlib's convention). -/
noncomputable def bottIso (p q : ℕ) :
    (CliffordAlgebra.EquivEven.Q' (-(indefForm p q))).IsometryEquiv (-(indefForm (p + 1) q)) :=
  { bottLin p q with
    map_app' := fun v => by
      rw [Q'_neg_eq]
      simp only [neg_apply, neg_inj]
      change indefForm (p + 1) q (Fin.cons v.2 v.1.1, v.1.2) = _
      rw [indefForm_apply, bottForm, QuadraticMap.prod_apply, indefForm_apply,
        QuadraticMap.sq_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring }

/-- An algebra isomorphism of Clifford algebras induced by an isometry maps even parts onto
even parts. -/
theorem map_even_eq {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂]
    [Module ℝ M₂] {Q₁ : QuadraticForm ℝ M₁} {Q₂ : QuadraticForm ℝ M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    (even Q₁).map (equivOfIsometry e : CliffordAlgebra Q₁ →ₐ[ℝ] CliffordAlgebra Q₂) =
      even Q₂ := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.map_toSubmodule, even_toSubmodule, even_toSubmodule, evenOdd, evenOdd,
    Submodule.map_iSup]
  congr 1
  funext i
  rw [Submodule.map_pow]
  congr 1
  have h := ι_range_map_map (Q₁ := Q₁) (Q₂ := Q₂) e.toIsometry
  have hr : LinearMap.range (e.toIsometry.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective
  rw [hr, Submodule.map_top] at h
  exact h

/-- **`eqn:real-bott`** (L2036), obtained from `lem:bott2` (`bottPhi`, `Bott.lean`) applied to
the form of `C_{p,q}`: `C_{p,q} ≅ (C_{p+1,q})_+` as `ℝ`-algebras. -/
noncomputable def Cpq_equiv_even (p q : ℕ) :
    Cpq p q ≃ₐ[ℝ] even (-(indefForm (p + 1) q)) :=
  ((bottPhi (indefForm p q)).trans
    ((equivOfIsometry (bottIso p q)).subalgebraMap _)).trans
    (Subalgebra.equivOfEq _ _ (map_even_eq (bottIso p q)))

/-! ### Matching `thm:bott1` (`Bott1.lean`): `M_2(C_{p,q}) ≅ C_{p+1,q+1}` -/

/-- The linear isomorphism `((x,y),(s,t)) ↦ (((s-t)/2, x), ((s+t)/2, y))` from the space of
`bott1Form (indefForm p q)` (the paper's `q - yz`) onto `ℝ^{p+1} × ℝ^{q+1}`. -/
noncomputable def bott1Lin (p q : ℕ) :
    (((Fin p → ℝ) × (Fin q → ℝ)) × (ℝ × ℝ)) ≃ₗ[ℝ]
      ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) where
  toFun v := (Fin.cons ((v.2.1 - v.2.2) / 2) v.1.1, Fin.cons ((v.2.1 + v.2.2) / 2) v.1.2)
  invFun w := ((Fin.tail w.1, Fin.tail w.2), (w.1 0 + w.2 0, w.2 0 - w.1 0))
  map_add' v w := by
    ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
  map_smul' c v := by
    ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
  left_inv v := by
    ext i <;> simp [Fin.tail] <;> ring
  right_inv w := by
    ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail] <;> ring

/-- The form `q - yz` of `thm:bott1` for `q = indefForm p q` is isometric to the form of
`C_{p+1,q+1}`: `-yz = ((y-z)/2)^2 - ((y+z)/2)^2`. -/
noncomputable def bott1Iso (p q : ℕ) :
    (-(bott1Form (indefForm p q))).IsometryEquiv (-(indefForm (p + 1) (q + 1))) :=
  { bott1Lin p q with
    map_app' := fun v => by
      simp only [neg_apply, neg_inj]
      change indefForm (p + 1) (q + 1)
        (Fin.cons ((v.2.1 - v.2.2) / 2) v.1.1, Fin.cons ((v.2.1 + v.2.2) / 2) v.1.2) = _
      rw [indefForm_apply, bott1Form_apply, indefForm_apply, Fin.sum_univ_succ,
        Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring }

/-- `M_2(C_{p,q}) ≅ C_{p+1,q+1}`, obtained from `thm:bott1` (`bott1Iota`, `Bott1.lean`) applied
to the form of `C_{p,q}`. For `(p,q) = (n-1,0)` this is the paper's
`M_2(𝒞_n) ≅ C_{n,1}` (L2040). -/
noncomputable def matrix_Cpq_equiv (p q : ℕ) :
    Matrix (Fin 2) (Fin 2) (Cpq p q) ≃ₐ[ℝ] Cpq (p + 1) (q + 1) :=
  (bott1Iota (indefForm p q)).trans (equivOfIsometry (bott1Iso p q))

end CliffAuto.Intro.Indefinite
