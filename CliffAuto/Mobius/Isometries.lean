import CliffAuto.Mobius.MagicCor
import CliffAuto.Mobius.IdentityScalar
import CliffAuto.Clifford.GL2Short
import CliffAuto.Clifford.BigForm

/-!
# `thm:isometries-and-mobius`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`thm:isometries-and-mobius`, line 4089 (§`subsec:clifford-unif`), with `def:so-po-pso`
(line 3839), `def:moebius` (`IsMoebiusMatrix`), `def:gl2` (`glgGL2`) and `eqn:center`.

> 1. If `g = (a b; c d) ∈ GL₂(C_n)` and `Δ(g) > 0`, then `x ↦ (ax+b)(cx+d)^{-1}` restricts to an
>    isometry of `ℋ^{n+1}`.
> 2. Every element of `GM(n)` is a composition of translations, inversions, dilatations,
>    special orthogonal transformations, and the reflection `x ↦ -x`.
> 3. If `n` is even, every element of `GM(n)` is induced by some `g ∈ GL₂(C_n)` with
>    `Δ(g) > 0`. If `n` is odd, the sign of `Δ(g)` depends only on the element of `GM(n)`
>    induced by `g`.
> 4. If `(a b; c d) ∈ GL₂(C_n)`, then `g(x) = (ax+b)(cx+d)^{-1}` is an element of `GM(n)`.
>    In particular, the map `GL₂(C_n) → GM(n)` is well-defined.
> 5. We have the following isomorphisms of groups:
>    `PSL₂(C_n) ≅ SO_{1,n+1}(ℝ)° ≅ Isom(ℋ^{n+1})°`.

Main declarations (one per item; each docstring records its conventions and divergences):
* `item1` — PROVED in the metric-tensor form (Mathlib has no Riemannian `ℋ^{n+1}`).
* `item2` — PROVED as an identity of formulas on `D_n`; special-orthogonality of the rotations
  `x ↦ a x (a')^{-1}` and the extension to `S^n` are not formalized.
* `item3_even`, `item3_odd` — PROVED (the odd case with a weaker hypothesis).
* `item4` — PARTIAL: the map `S^m → S^m` is constructed and surjectivity holds; that it is a
  homeomorphism is not formalized.
* `item5_kernel` — the algebraic step of item 5 (the kernel of `SL₂(C_n)` acting on
  `ℋ^{n+1}` is `{±1}`), PROVED.
* Item 5 itself is NOT formalized: it needs the groups `SO_{1,n+1}(ℝ)°` and
  `Isom(ℋ^{n+1})°` as topological groups, the hyperbolic manifold `ℋ^{n+1}` with its isometry
  group, `[Ratcliffe2019, Corollary 2, p. 64]`, and the Poincaré extension / surjectivity of
  `[Ahlfors1984, §7.5, Theorem, parts II and III]`; none of these is in Mathlib or the
  workspace.

Conventions (as in `CliffAuto/Mobius/MagicCor.lean`): `C_n = C p = Clf (Q p)`, `p = n - 1`;
`V_n` is parametrised by `E p` via `vec`; `C_n ⊂ C_{n+k}` is `incl p k`; `GL₂(C_n)` is
`glgGL2 (Q p)`, `SL₂(C_n)` is `glgSL2 (Q p)`, `Δ = pseudodet`; `gmap G x = (ax+b)(cx+d)^{-1}`
with `Ring.inverse`; `ℋ^{n+1} = {x : E (p + 1) | 0 < x.2 (Fin.last p)}`; `|·|` is `eNorm`.

Auxiliary results proved here: `nrd_eq_zero_iff` (strong anisotropy of `C_n`), `unit_or_pole`
(the pole of `g ∈ GL₂(C_n)` is the single point `-c^{-1}d`), `comp_formula`
(`A(B(x)) = (AB)(x)`), `Jvol_central`, `Jvol_twist`, `center_eq_real` (`eqn:center`: for odd
`n`, `Z(C_n) = ℝ`; for even `n`, `J = i_1⋯i_{n-1}` is central with `JJ^* = -1`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.Isometries

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor

variable {p : ℕ}

/-! ### Norms in `C_n` -/

/-- `C_n` is strongly anisotropic (`prop:big-form-02`(2)). -/
theorem stronglyAnisotropic :
    CliffAuto.Orders.IsStronglyAnisotropic (Q p) (rho (Q p) (Pi.basisFun ℝ (Fin p))) := by
  refine BigForm.item2 ?_ ?_
  · intro i j hij
    simp only [QuadraticMap.polar, Q_apply, Pi.basisFun_apply, Pi.add_apply]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, ← ite_and, hij, hij.symm]
  · intro i; simp [Q_apply, Pi.single_apply]

theorem rho_one : rho (Q p) (Pi.basisFun ℝ (Fin p)) 1 = 1 := by
  simpa using rho_algebraMap (q := Q p) (b := Pi.basisFun ℝ (Fin p)) 1

/-- `C_n` is strongly anisotropic: `nrd(a) = a ā = 0` only for `a = 0`. -/
theorem nrd_eq_zero_iff (a : C p) : nrd (Q p) a = 0 ↔ a = 0 :=
  BigForm.item3 (Q p) _ stronglyAnisotropic

/-- The entries of `g ∈ GL₂(C_n)` lie in the Clifford monoid (`thm:gl2-short`). -/
theorem entries_mon {g : Matrix (Fin 2) (Fin 2) (C p)} (hG : g ∈ glgGL2 (Q p)) :
    g 0 0 ∈ cliffordMonoid (Q p) ∧ g 0 1 ∈ cliffordMonoid (Q p) ∧
      g 1 0 ∈ cliffordMonoid (Q p) ∧ g 1 1 ∈ cliffordMonoid (Q p) :=
  (gl2s_long_subset (Q p) two_ne_zero _ rho_one stronglyAnisotropic hG).1

/-- If `x x̄ = r ∈ ℝ` with `r ≠ 0`, then `x` is invertible with inverse `r⁻¹ x̄`. -/
theorem isUnit_of_nrd {x : C p} {r : ℝ} (hr : nrd (Q p) x = algebraMap ℝ (C p) r)
    (hr0 : r ≠ 0) : IsUnit x ∧ Ring.inverse x = r⁻¹ • bar (Q p) x := by
  have h1 : x * (r⁻¹ • bar (Q p) x) = 1 := by
    rw [mul_smul_comm]; change r⁻¹ • nrd (Q p) x = 1
    rw [hr, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr0, map_one]
  have h2 : (r⁻¹ • bar (Q p) x) * x = 1 := mul_eq_one_symm_of_finite (R := ℝ) h1
  have hu : IsUnit x := ⟨⟨x, _, h1, h2⟩, rfl⟩
  refine ⟨hu, ?_⟩
  calc Ring.inverse x = Ring.inverse x * (x * (r⁻¹ • bar (Q p) x)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- An entry `y` of `g ∈ GL₂(C_n)` (so `y ȳ ∈ ℝ`) is `0` or invertible. -/
theorem zero_or_unit {y : C p} (hy : nrd (Q p) y ∈ (1 : Submodule ℝ (C p))) :
    y = 0 ∨ ∃ r : ℝ, r ≠ 0 ∧ nrd (Q p) y = algebraMap ℝ (C p) r ∧ IsUnit y ∧
      Ring.inverse y = r⁻¹ • bar (Q p) y := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 hy
  by_cases hr0 : r = 0
  · left; rw [← nrd_eq_zero_iff, ← hr, hr0, map_zero]
  · right; exact ⟨r, hr0, hr.symm, isUnit_of_nrd hr.symm hr0⟩

variable {G : Matrix (Fin 2) (Fin 2) (C p)}

theorem cinv_d_mem (hG : G ∈ glgGL2 (Q p)) (hcu : IsUnit (G 1 0)) :
    Ring.inverse (G 1 0) * G 1 1 ∈ Vec (Q p) := by
  obtain ⟨-, -, ⟨-, -, hc3, -⟩, -, -, -⟩ := id hG
  rcases zero_or_unit hc3 with hc0 | ⟨r, -, -, -, hcinv⟩
  · rw [hc0] at hcu; exact absurd hcu not_isUnit_zero
  obtain ⟨-, -, hdc⟩ := gl2s_inv_facts (Q p) hG
  have h1 : bar (Q p) (G 1 1) * G 1 0 ∈ Vec (Q p) := by
    have := parity_mem_Vec (Q p) hdc
    rwa [map_mul, parity_transpose, parity_parity] at this
  have h2 := bar_mem_Vec (Q p) h1
  rw [bar_mul, bar_bar] at h2
  rw [hcinv, smul_mul_assoc]
  exact Submodule.smul_mem _ _ h2

/-- **The pole.** For `g = (a b; c d) ∈ GL₂(C_n)` and `X ∈ V_n`, either `cX + d` is invertible,
or `c` is invertible and `X = -c⁻¹d` (the tex: "`x = -c^{-1}d ∈ V_n`"); moreover `c⁻¹d ∈ V_n`. -/
theorem unit_or_pole (hG : G ∈ glgGL2 (Q p)) {X : C p} (hX : X ∈ Vec (Q p)) :
    IsUnit (G 1 0 * X + G 1 1) ∨
      (IsUnit (G 1 0) ∧ Ring.inverse (G 1 0) * G 1 1 ∈ Vec (Q p) ∧
        X = -(Ring.inverse (G 1 0) * G 1 1)) := by
  obtain ⟨⟨u, hu⟩, -, ⟨-, -, hc3, hd3⟩, -, -, -⟩ := id hG
  rcases zero_or_unit hc3 with hc0 | ⟨r, hr0, hr, hcu, hcinv⟩
  · left
    rw [hc0, zero_mul, zero_add]
    rcases zero_or_unit hd3 with hd0 | ⟨_, _, _, hdu, _⟩
    · exfalso
      have : pseudodet (Q p) G = 0 := by simp [pseudodet, hc0, hd0]
      rw [this] at hu
      exact (u.ne_zero) (GMtoGL2.algebraMap_C_injective (by rw [← hu, map_zero]))
    · exact hdu
  · have hv : Ring.inverse (G 1 0) * G 1 1 ∈ Vec (Q p) := by
      obtain ⟨-, -, hdc⟩ := gl2s_inv_facts (Q p) hG
      have h1 : bar (Q p) (G 1 1) * G 1 0 ∈ Vec (Q p) := by
        have := parity_mem_Vec (Q p) hdc
        rwa [map_mul, parity_transpose, parity_parity] at this
      have h2 := bar_mem_Vec (Q p) h1
      rw [bar_mul, bar_bar] at h2
      rw [hcinv, smul_mul_assoc]
      exact Submodule.smul_mem _ _ h2
    have hw : G 1 0 * X + G 1 1 = G 1 0 * (X + Ring.inverse (G 1 0) * G 1 1) := by
      rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
    by_cases h0 : X + Ring.inverse (G 1 0) * G 1 1 = 0
    · right; exact ⟨hcu, hv, eq_neg_of_add_eq_zero_left h0⟩
    · left
      rw [hw]
      exact hcu.mul (GMtoGL2.isUnit_of_vec (Submodule.add_mem _ hX hv) h0)


/-! ### Composition of Möbius maps (pure ring algebra) -/

/-- `A(B(x)) = (AB)(x)` whenever both sides are defined: `B(x) = (ax+b)(cx+d)⁻¹`. -/
theorem comp_formula {S : Type*} [Ring S] (A B : Matrix (Fin 2) (Fin 2) S) (x : S)
    (hw : IsUnit (B 1 0 * x + B 1 1))
    (hw2 : IsUnit (A 1 0 * ((B 0 0 * x + B 0 1) * Ring.inverse (B 1 0 * x + B 1 1)) + A 1 1)) :
    IsUnit ((A * B) 1 0 * x + (A * B) 1 1) ∧
    (A 0 0 * ((B 0 0 * x + B 0 1) * Ring.inverse (B 1 0 * x + B 1 1)) + A 0 1) *
        Ring.inverse (A 1 0 * ((B 0 0 * x + B 0 1) * Ring.inverse (B 1 0 * x + B 1 1)) + A 1 1) =
      ((A * B) 0 0 * x + (A * B) 0 1) * Ring.inverse ((A * B) 1 0 * x + (A * B) 1 1) := by
  obtain ⟨w, hw'⟩ := hw
  have hAB : ∀ i : Fin 2, (A * B) i 0 * x + (A * B) i 1 =
      A i 0 * (B 0 0 * x + B 0 1) + A i 1 * ↑w := by
    intro i; simp only [Matrix.mul_apply, Fin.sum_univ_two, hw']; noncomm_ring
  set u := B 0 0 * x + B 0 1
  clear_value u
  have hy : ∀ α β : S, α * (u * Ring.inverse (B 1 0 * x + B 1 1)) + β =
      (α * u + β * ↑w) * ↑w⁻¹ := by
    intro α β
    rw [← hw', Ring.inverse_unit, add_mul, mul_assoc β, Units.mul_inv, mul_one, mul_assoc]
  rw [hy] at hw2 ⊢
  rw [hy, hAB, hAB]
  obtain ⟨v, hv⟩ := hw2
  have hv' : A 1 0 * u + A 1 1 * ↑w = ↑v * ↑w := by rw [hv, Units.inv_mul_cancel_right]
  refine ⟨hv' ▸ (v * w).isUnit, ?_⟩
  rw [hv', Units.mul_inv_cancel_right, Ring.inverse_unit, ← Units.val_mul, Ring.inverse_unit,
    mul_inv_rev, Units.val_mul, mul_assoc]

/-! ### Item 1 -/

attribute [local instance] normedRingC normedAlgebraC

theorem one_ne_zero_C : (1 : C p) ≠ 0 := by
  intro h
  have := congrArg (fun z => z) h
  have h' : algebraMap ℝ (C p) 1 = algebraMap ℝ (C p) 0 := by rw [map_one, map_zero]; exact h
  exact one_ne_zero (GMtoGL2.algebraMap_C_injective h')

theorem step_ringInverse {c : C p} (hc : IsUnit c) :
    Ring.inverse (step p c) = step p (Ring.inverse c) := by
  obtain ⟨u, rfl⟩ := hc
  rw [Ring.inverse_unit, show step p ↑u = ↑(Units.map (step p).toMonoidHom u) from rfl,
    Ring.inverse_unit]
  rfl

/-- For `g ∈ GL₂(C_n)` and `x ∈ V_{n+1}` with `x_n ≠ 0`, `cx + d` is invertible (the tex:
"`g(x) = ∞` is not possible, because it would imply that `x = -c^{-1}d ∈ V_n`"). -/
theorem isUnit_of_height (hg : G ∈ glgGL2 (Q p)) (x : E (p + 1))
    (hx : x.2 (Fin.last p) ≠ 0) :
    IsUnit (incl p 1 (G 1 0) * vec (p + 1) x + incl p 1 (G 1 1)) := by
  rcases unit_or_pole (incl_mem_glgGL2 hg 1) (AffineMoebius.vec_mem_Vec x) with h | ⟨hcu, -, hX⟩
  · exact h
  · exfalso
    simp only [Matrix.map_apply, incl_one] at hcu hX
    have hc : IsUnit (G 1 0) := by
      obtain ⟨-, -, ⟨-, -, hc3, -⟩, -⟩ := hg
      rcases zero_or_unit hc3 with h0 | ⟨_, _, _, h, _⟩
      · rw [h0, map_zero] at hcu; exact absurd hcu not_isUnit_zero
      · exact h
    rw [step_ringInverse hc, ← map_mul, ← map_neg] at hX
    have h1 := AffineMoebius.psi_vec x
    rw [hX, psi_step] at h1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h1
    have := h1.symm
    rw [smul_eq_zero] at this
    rcases this with h2 | h2
    · exact hx (neg_eq_zero.1 h2)
    · exact one_ne_zero_C h2


/-- The Siegel height and the metric `ds = |dx|/x_n` at one point: for `g ∈ GL₂(C_n)` with
`Δ(g) > 0` and `x ∈ ℋ^{n+1}`, `cx + d` is invertible, `g(x) ∈ ℋ^{n+1}`, `g` is differentiable
at `x`, and `|g'(x)u| / g(x)_n = |u| / x_n` for every tangent vector `u`. -/
theorem item1_point (hg : G ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) G = algebraMap ℝ (C p) Δ) (hΔpos : 0 < Δ) (x : E (p + 1))
    (hx : 0 < x.2 (Fin.last p)) :
    IsUnit (incl p 1 (G 1 0) * vec (p + 1) x + incl p 1 (G 1 1)) ∧
    ∃ y : E (p + 1), vec (p + 1) y = gmap (G.map (incl p 1)) x ∧ 0 < y.2 (Fin.last p) ∧
      HasFDerivAt (gmap (G.map (incl p 1))) (dmap (G.map (incl p 1)) x) x ∧
      ∀ u : E (p + 1), ∃ y' : E (p + 1), vec (p + 1) y' = dmap (G.map (incl p 1)) x u ∧
        eNorm y' / y.2 (Fin.last p) = eNorm u / x.2 (Fin.last p) := by
  have hw := isUnit_of_height hg x hx.ne'
  obtain ⟨-, hD, -, -, ρ, hρ, hn, h3⟩ := magic_corollaries hg hΔ 1 x hw
  obtain ⟨y, hy, hyn, -⟩ := magic_corollaries_height hg hΔ x hw hρ hn
  have hρ2 : 0 < (ρ ^ 2)⁻¹ := inv_pos.2 (pow_pos hρ 2)
  have hypos : 0 < y.2 (Fin.last p) := by rw [hyn]; positivity
  refine ⟨hw, y, hy, hypos, hD, fun u => ?_⟩
  obtain ⟨y', hy', hn'⟩ := h3 u
  refine ⟨y', hy', ?_⟩
  rw [hn', hyn, abs_of_pos hΔpos]
  field_simp

/-- Two matrices of `GL₂(C_n)` with positive pseudodeterminant and `A B = 1` give mutually
inverse maps on `ℋ^{n+1}`: `A(B(x)) = x`. -/
theorem left_inverse_on_H {A B : Matrix (Fin 2) (Fin 2) (C p)} (hA : A ∈ glgGL2 (Q p))
    (hB : B ∈ glgGL2 (Q p)) {ΔA ΔB : ℝ} (hΔA : pseudodet (Q p) A = algebraMap ℝ (C p) ΔA)
    (hΔB : pseudodet (Q p) B = algebraMap ℝ (C p) ΔB) (hA0 : 0 < ΔA) (hB0 : 0 < ΔB)
    (hAB : A * B = 1) (x : E (p + 1)) (hx : 0 < x.2 (Fin.last p)) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (B.map (incl p 1)) x ∧ 0 < y.2 (Fin.last p) ∧
      gmap (A.map (incl p 1)) y = vec (p + 1) x := by
  obtain ⟨hw, y, hy, hyn, -⟩ := item1_point hB hΔB hB0 x hx
  obtain ⟨hw2, -⟩ := item1_point hA hΔA hA0 y hyn
  refine ⟨y, hy, hyn, ?_⟩
  have hy' : (B.map (incl p 1) 0 0 * vec (p + 1) x + B.map (incl p 1) 0 1) *
      Ring.inverse (B.map (incl p 1) 1 0 * vec (p + 1) x + B.map (incl p 1) 1 1) =
      vec (p + 1) y := hy.symm
  have h1 : (A.map (incl p 1)) * (B.map (incl p 1)) = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨-, hc⟩ := comp_formula (A.map (incl p 1)) (B.map (incl p 1)) (vec (p + 1) x) hw
    (by rw [hy']; exact hw2)
  rw [hy', h1] at hc
  rw [gmap, hc]
  simp

/-- **`thm:isometries-and-mobius`, item 1** (auto tex `cliff-revised-revision-01-auto.tex`,
label `thm:isometries-and-mobius`, line 4091):

> If `g = (a b; c d) ∈ GL₂(C_n)` and `Δ(g) > 0`, then `x ↦ (ax+b)(cx+d)^{-1}` restricts to an
> isometry of `ℋ^{n+1}`.

Conventions: `C_n = C p`, `p = n - 1`; `GL₂(C_n) = glgGL2 (Q p)`; `Δ(g) = pseudodet`, a real
number `Δ` (`hΔ`). `ℋ^{n+1} = {x ∈ V_{n+1} : x_n > 0}` is the set of `x : E (p + 1)` with
`0 < x.2 (Fin.last p)`; `g` acts through `C_n ⊂ C_{n+1}` (`g.map (incl p 1)`), and
`gmap G x = (ax+b)(cx+d)^{-1}`. `|·|` is the Euclidean norm `eNorm`.

"Isometry of the Riemannian manifold `(ℋ^{n+1}, |dx|/x_n)`" is stated as:
(a) for `x ∈ ℋ^{n+1}`, `cx + d` is invertible and `g(x) ∈ ℋ^{n+1}`;
(b) `g` is differentiable at every `x ∈ ℋ^{n+1}` (`HasFDerivAt`, derivative `dmap`), and the
    derivative preserves the metric: `|g'(x)u| / g(x)_n = |u| / x_n` for every `u ∈ V_{n+1}`;
(c) `g` is a bijection of `ℋ^{n+1}`: `g' = Δ⁻¹ Adj(g) ∈ GL₂(C_n)` has `Δ(g') > 0` and `g, g'`
    are mutually inverse on `ℋ^{n+1}`.

Divergence: Mathlib has no Riemannian manifold `ℋ^{n+1}` (nor a Riemannian distance on it), so
"isometry" is the pointwise statement (b) on the metric tensor `|dx|²/x_n²` together with
bijectivity (c); smoothness beyond first-order differentiability is not stated. -/
theorem item1 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) Δ) (hΔpos : 0 < Δ) :
    (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      IsUnit (incl p 1 (g 1 0) * vec (p + 1) x + incl p 1 (g 1 1)) ∧
      ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧ 0 < y.2 (Fin.last p) ∧
        HasFDerivAt (gmap (g.map (incl p 1))) (dmap (g.map (incl p 1)) x) x ∧
        ∀ u : E (p + 1), ∃ y' : E (p + 1), vec (p + 1) y' = dmap (g.map (incl p 1)) x u ∧
          eNorm y' / y.2 (Fin.last p) = eNorm u / x.2 (Fin.last p)) ∧
    ∃ g' ∈ glgGL2 (Q p), ∃ Δ' : ℝ, 0 < Δ' ∧ pseudodet (Q p) g' = algebraMap ℝ (C p) Δ' ∧
      (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
        ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧ 0 < y.2 (Fin.last p) ∧
          gmap (g'.map (incl p 1)) y = vec (p + 1) x) ∧
      (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
        ∃ y : E (p + 1), vec (p + 1) y = gmap (g'.map (incl p 1)) x ∧ 0 < y.2 (Fin.last p) ∧
          gmap (g.map (incl p 1)) y = vec (p + 1) x) := by
  refine ⟨fun x hx => item1_point hg hΔ hΔpos x hx, ?_⟩
  obtain ⟨u, hu⟩ := ((glgGL2_iff (Q p) g).1 hg).1
  obtain ⟨hr, hl, hmem⟩ := glg_inv_spec (Q p) hg hu
  have huΔ : (u : ℝ) = Δ := by
    obtain ⟨-, -, -, h4⟩ := Magic.gl2_relations hg
    have hpd : pseudodet (Q p) g = algebraMap ℝ (C p) u := by
      rw [glg_pseudodet_eq, hu, Matrix.algebraMap_matrix_apply]; simp
    exact GMtoGL2.algebraMap_C_injective (by rw [← hpd, hΔ])
  set g' := (↑u⁻¹ : ℝ) • cliffordAdj (Q p) g
  have hpd' : pseudodet (Q p) g' = algebraMap ℝ (C p) Δ⁻¹ := by
    obtain ⟨-, -, h3, -⟩ := Magic.gl2_relations hg
    have : pseudodet (Q p) g' = ((↑u⁻¹ : ℝ) * ↑u⁻¹) • pseudodet (Q p) (cliffordAdj (Q p) g) := by
      simp [g', pseudodet, map_smul, smul_smul, smul_sub]
    rw [this]
    have hadj : pseudodet (Q p) (cliffordAdj (Q p) g) = pseudodet (Q p) g := by
      rw [← h3]; simp [pseudodet, cliffordAdj]
    rw [hadj, hΔ, Algebra.smul_def, ← map_mul, Units.val_inv_eq_inv_val, huΔ]
    congr 1; field_simp
  have hΔ'pos : 0 < Δ⁻¹ := inv_pos.2 hΔpos
  exact ⟨g', hmem, Δ⁻¹, hΔ'pos, hpd',
    fun x hx => left_inverse_on_H hmem hg hpd' hΔ hΔ'pos hΔpos hl x hx,
    fun x hx => left_inverse_on_H hg hmem hΔ hpd' hΔpos hΔ'pos hr x hx⟩


/-! ### Volume elements `i_{l_1} ⋯ i_{l_k}` and the centre `eqn:center` -/

/-- The generator `i_{j+1} ∈ C_n` (0-indexed by `j : Fin p`). -/
def ei (j : Fin p) : C p := clfι (Q p) (Pi.single j 1)

theorem polar_single {i j : Fin p} (hij : i ≠ j) :
    QuadraticMap.polar (Q p) (Pi.single i 1) (Pi.single j 1) = 0 := by
  simp only [QuadraticMap.polar, Q_apply, Pi.add_apply]
  simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, ← ite_and, hij, hij.symm]

theorem ei_mul_ei (j : Fin p) : ei j * ei j = -1 := by
  rw [ei, clfι_sq]; simp [Q_apply, Pi.single_apply]

theorem ei_anticomm {i j : Fin p} (hij : i ≠ j) : ei i * ei j = -(ei j * ei i) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := -(Q p)) (Pi.single i 1 : W p) (Pi.single j 1)
  have hp0 : QuadraticMap.polar (⇑(-Q p)) (Pi.single i 1) (Pi.single j 1) = 0 := by
    have := polar_single (p := p) hij
    simp only [QuadraticMap.polar, neg_apply] at this ⊢
    linarith
  rw [hp0, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The ordered product `∏_{j ∈ l} i_j`. -/
def vol (l : List (Fin p)) : C p := (l.map ei).prod

theorem vol_cons (j : Fin p) (l : List (Fin p)) : vol (j :: l) = ei j * vol l := by
  simp [vol]

theorem ei_mul_vol (i : Fin p) (l : List (Fin p)) :
    ei i * vol l = ((-1 : ℝ) ^ (l.countP (· ≠ i))) • (vol l * ei i) := by
  induction l with
  | nil => simp [vol]
  | cons j l ih =>
    rw [vol_cons]
    by_cases hj : j = i
    · subst hj
      rw [List.countP_cons_of_neg (by simp)]
      calc ei j * (ei j * vol l) = ei j * (((-1 : ℝ) ^ (l.countP (· ≠ j))) • (vol l * ei j)) := by
            rw [ih]
        _ = _ := by rw [mul_smul_comm, mul_assoc]
    · rw [List.countP_cons_of_pos (by simpa using hj), pow_succ]
      have hij : i ≠ j := Ne.symm hj
      calc ei i * (ei j * vol l) = -(ei j * (ei i * vol l)) := by
            rw [← mul_assoc, ei_anticomm hij, neg_mul, mul_assoc]
        _ = -(ei j * (((-1 : ℝ) ^ (l.countP (· ≠ i))) • (vol l * ei i))) := by rw [ih]
        _ = _ := by rw [mul_smul_comm, mul_neg_one, neg_smul, mul_assoc]

theorem vol_mul_reverse (l : List (Fin p)) :
    vol l * reverse (vol l) = algebraMap ℝ (C p) ((-1) ^ l.length) := by
  induction l with
  | nil => simp [vol]
  | cons j l ih =>
    rw [vol_cons, reverse.map_mul, show reverse (ei j) = ei j from reverse_ι _,
      show ei j * vol l * (reverse (vol l) * ei j) = ei j * (vol l * reverse (vol l)) * ei j by
        noncomm_ring, ih, ← Algebra.commutes, mul_assoc, ei_mul_ei, List.length_cons, pow_succ,
      map_mul]
    simp

theorem involute_vol (l : List (Fin p)) :
    involute (vol l) = ((-1 : ℝ) ^ l.length) • vol l := by
  induction l with
  | nil => simp [vol]
  | cons j l ih =>
    rw [vol_cons, map_mul, ih, show involute (ei j) = -ei j from involute_ι _, List.length_cons,
      pow_succ, neg_mul, mul_smul_comm, mul_comm, mul_smul, neg_one_smul]

theorem isUnit_vol (l : List (Fin p)) : IsUnit (vol l) := by
  have h : vol l * (((-1 : ℝ) ^ l.length) • reverse (vol l)) = 1 := by
    rw [mul_smul_comm, vol_mul_reverse, Algebra.smul_def, ← map_mul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, map_one]
  exact ⟨⟨_, _, h, mul_eq_one_symm_of_finite (R := ℝ) h⟩, rfl⟩

theorem countP_finRange (i : Fin p) : (List.finRange p).countP (· ≠ i) = p - 1 := by
  have h1 := List.length_eq_countP_add_countP (fun j => decide (j ≠ i)) (l := List.finRange p)
  have h2 : (List.finRange p).countP (fun a => decide ¬(decide (a ≠ i) = true)) = 1 := by
    rw [show (fun a => decide ¬(decide (a ≠ i) = true)) = (· == i) by funext a; rw [beq_eq_decide]; by_cases h : a = i <;> simp [h],
      ← List.count_eq_countP, List.count_eq_one_of_mem (List.nodup_finRange p) (List.mem_finRange i)]
  rw [List.length_finRange] at h1
  omega

/-- The volume element `J = i_1 ⋯ i_{n-1}` of `C_n` (`eqn:center`). -/
def Jvol (p : ℕ) : C p := vol (List.finRange p)

theorem clfι_eq_sum (v : W p) : clfι (Q p) v = ∑ j, v j • ei j := by
  conv_lhs => rw [show v = ∑ j, v j • (Pi.single j 1 : W p) by
    ext k; simp [Pi.single_apply]]
  simp [ei, map_sum, map_smul]

theorem Jvol_mul_clfι (v : W p) :
    Jvol p * clfι (Q p) v = ((-1 : ℝ) ^ (p - 1)) • (clfι (Q p) v * Jvol p) := by
  rw [clfι_eq_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := ei_mul_vol j (List.finRange p)
  rw [countP_finRange] at h
  rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  congr 1
  -- `J e_j = s e_j J` from `e_j J = s J e_j`
  have hs : ((-1 : ℝ) ^ (p - 1)) * ((-1 : ℝ) ^ (p - 1)) = 1 := by
    rw [← mul_pow]; simp
  calc Jvol p * ei j = ((-1 : ℝ) ^ (p - 1) * (-1 : ℝ) ^ (p - 1)) • (Jvol p * ei j) := by
        rw [hs, one_smul]
    _ = ((-1 : ℝ) ^ (p - 1)) • (ei j * Jvol p) := by rw [Jvol, h, smul_smul]
    _ = _ := rfl

/-- For odd `n - 1`, `J` is central in `C_n`. -/
theorem Jvol_central (hp : Odd p) (y : C p) : Jvol p * y = y * Jvol p := by
  have hs : (-1 : ℝ) ^ (p - 1) = 1 := (Nat.Odd.sub_odd hp odd_one).neg_one_pow
  induction y using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι v => rw [Jvol_mul_clfι, hs, one_smul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- For even `n - 1`, `J y = y' J` for all `y ∈ C_n`. -/
theorem Jvol_twist (hp : Even p) (y : C p) : Jvol p * y = involute y * Jvol p := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | ι v =>
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0
      have : v = 0 := Subsingleton.elim _ _
      rw [this, map_zero, map_zero, mul_zero, zero_mul]
    · have hs : (-1 : ℝ) ^ (p - 1) = -1 := (Nat.Even.sub_odd hpos hp odd_one).neg_one_pow
      rw [Jvol_mul_clfι, hs, involute_ι, neg_one_smul, neg_mul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]

/-- `eqn:center` for odd `n`: the centre of `C_n` is `ℝ` when `n - 1` is even. -/
theorem center_eq_real (hp : Even p) {z : C p} (hz : ∀ y : C p, z * y = y * z) :
    ∃ r : ℝ, z = algebraMap ℝ (C p) r := by
  have h1 : involute z = z := by
    have e : involute z * Jvol p = z * Jvol p := by rw [← Jvol_twist hp, ← hz]
    exact (isUnit_vol _).mul_left_inj.1 e
  exact exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (-(Q p)) (nondegenerate_negQ p) z
    (fun v => by rw [h1]; exact hz _)

theorem Jvol_mul_reverse (hp : Odd p) : Jvol p * reverse (Jvol p) = -1 := by
  rw [Jvol, vol_mul_reverse, List.length_finRange, hp.neg_one_pow]; simp

theorem Jvol_mul_bar (hp : Odd p) : Jvol p * bar (Q p) (Jvol p) = 1 := by
  rw [bar_apply, show (Jvol p) = vol (List.finRange p) from rfl, ← reverse_involute,
    involute_vol, List.length_finRange, hp.neg_one_pow, map_smul, neg_one_smul, mul_neg]
  rw [← Jvol, Jvol_mul_reverse hp, neg_neg]


/-! ### Item 3, `n` even: the matrix `diag(J, J)` -/

/-- `diag(J, J)`. -/
def Dmat (p : ℕ) : Matrix (Fin 2) (Fin 2) (C p) := !![Jvol p, 0; 0, Jvol p]

theorem Dmat_mul (G : Matrix (Fin 2) (Fin 2) (C p)) (i j : Fin 2) :
    (Dmat p * G) i j = Jvol p * G i j := by
  fin_cases i <;> simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]

theorem Dmat_mem (hp : Odd p) : Dmat p ∈ glgGL2 (Q p) := by
  rw [glgGL2_iff]
  refine ⟨⟨-1, ?_⟩, fun M hM => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dmat, cliffordAdj, Matrix.mul_apply, Fin.sum_univ_two, Jvol_mul_reverse hp,
        Matrix.algebraMap_matrix_apply]
  · have e : Dmat p * M * matTau (Q p) (Dmat p) = M := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Dmat, matTau, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
        rw [Jvol_central hp, mul_assoc, Jvol_mul_bar hp, mul_one]
    rw [e]; exact hM

theorem pseudodet_Dmat_mul (hp : Odd p) (G : Matrix (Fin 2) (Fin 2) (C p)) :
    pseudodet (Q p) (Dmat p * G) = -pseudodet (Q p) G := by
  simp only [pseudodet, Dmat_mul, transpose, reverse.map_mul]
  have h : ∀ y z : C p, Jvol p * y * (reverse z * reverse (Jvol p)) = y * reverse z * (-1) := by
    intro y z
    rw [← Jvol_mul_reverse hp, show Jvol p * y * (reverse z * reverse (Jvol p)) =
      Jvol p * (y * reverse z) * reverse (Jvol p) by noncomm_ring, Jvol_central hp]
    noncomm_ring
  rw [h, h]; noncomm_ring

theorem inverse_J_mul (hp : Odd p) (u y : C p) :
    Jvol p * (u * Ring.inverse (Jvol p * y)) = u * Ring.inverse y := by
  have hJ : IsUnit (Jvol p) := isUnit_vol _
  rw [Ring.inverse_mul (Or.inl hJ), Jvol_central hp, mul_assoc, mul_assoc,
    Ring.inverse_mul_cancel _ hJ, mul_one]

/-- `diag(J,J) g` induces the same map as `g` on `S^n = V_n ∪ {∞}` (for odd `n - 1`). -/
theorem Dmat_same_map (hp : Odd p) (G : Matrix (Fin 2) (Fin 2) (C p)) :
    (∀ x : E p, (IsUnit ((Dmat p * G) 1 0 * vec p x + (Dmat p * G) 1 1) ↔
        IsUnit (G 1 0 * vec p x + G 1 1)) ∧ gmap (Dmat p * G) x = gmap G x) ∧
      ((Dmat p * G) 1 0 = 0 ↔ G 1 0 = 0) ∧
      (Dmat p * G) 0 0 * Ring.inverse ((Dmat p * G) 1 0) = G 0 0 * Ring.inverse (G 1 0) := by
  have hJ := isUnit_vol (p := p) (List.finRange p)
  have hfac : ∀ i : Fin 2, ∀ X : C p, (Dmat p * G) i 0 * X + (Dmat p * G) i 1 =
      Jvol p * (G i 0 * X + G i 1) := by
    intro i X; rw [Dmat_mul, Dmat_mul, mul_add, mul_assoc]
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hfac]; exact hJ.unit.isUnit_units_mul _
  · rw [gmap, gmap, hfac, hfac, mul_assoc, inverse_J_mul hp]
  · rw [Dmat_mul]; exact ⟨fun h => (hJ.mul_right_eq_zero).1 h, fun h => by rw [h, mul_zero]⟩
  · rw [Dmat_mul, Dmat_mul, mul_assoc, inverse_J_mul hp]

/-- **`thm:isometries-and-mobius`, item 3, first sentence** (auto tex line 4093):

> If `n` is even, every element of `GM(n)` is induced by some `g ∈ GL₂(C_n)` with `Δ(g) > 0`.

Conventions: `n = p + 1`, so "`n` even" is `Odd p`. An element of `GM(n)` is given by a matrix
`g` as in `def:moebius` (`IsMoebiusMatrix p g`). "`h` induces the same element of `GM(n)`" is
stated as equality of the two maps on `S^n = V_n ∪ {∞}`: for `x ∈ V_n`, `cx + d` is invertible
for `g` iff it is for `h`, and `gmap h x = gmap g x`; at `∞`, `c = 0` for `g` iff for `h`, and
`a c⁻¹` agree. The witness is `g` itself or `diag(J, J) g` with `J = i_1 ⋯ i_{n-1}`
(`Jvol`), as in the tex proof. Divergence: none in the statement. -/
theorem item3_even (hp : Odd p) {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    ∃ h ∈ glgGL2 (Q p), ∃ Δ' : ℝ, 0 < Δ' ∧ pseudodet (Q p) h = algebraMap ℝ (C p) Δ' ∧
      (∀ x : E p, (IsUnit (h 1 0 * vec p x + h 1 1) ↔ IsUnit (g 1 0 * vec p x + g 1 1)) ∧
        gmap h x = gmap g x) ∧
      (h 1 0 = 0 ↔ g 1 0 = 0) ∧ h 0 0 * Ring.inverse (h 1 0) = g 0 0 * Ring.inverse (g 1 0) := by
  have hG := (GMtoGL2.gm_to_gl2 hg).1
  obtain ⟨Δ, hΔ0, hΔ⟩ := pseudodet_real hG
  rcases hΔ0.lt_or_gt with hneg | hpos
  · refine ⟨Dmat p * g, glg_mul_mem (Q p) (Dmat_mem hp) hG, -Δ, neg_pos.2 hneg, ?_,
      Dmat_same_map hp g⟩
    rw [pseudodet_Dmat_mul hp, hΔ, map_neg]
  · exact ⟨g, hG, Δ, hpos, hΔ, fun x => ⟨Iff.rfl, rfl⟩, Iff.rfl, rfl⟩


/-! ### Item 3, `n` odd -/

theorem mul_adj_eq (hg : G ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) G = algebraMap ℝ (C p) Δ) :
    G * cliffordAdj (Q p) G = algebraMap ℝ (Matrix (Fin 2) (Fin 2) (C p)) Δ := by
  obtain ⟨u, hu⟩ := ((glgGL2_iff (Q p) G).1 hg).1
  have hpd : pseudodet (Q p) G = algebraMap ℝ (C p) u := by
    rw [glg_pseudodet_eq, hu, Matrix.algebraMap_matrix_apply]; simp
  have : (u : ℝ) = Δ := GMtoGL2.algebraMap_C_injective (by rw [← hpd, hΔ])
  rw [hu, this]

theorem pseudodet_smul (s : ℝ) (A : Matrix (Fin 2) (Fin 2) (C p)) :
    pseudodet (Q p) (s • A) = (s * s) • pseudodet (Q p) A := by
  simp [pseudodet, map_smul, smul_smul, smul_sub]

/-- The non-units of `cX + d` on a line `X + t` form a finite set of parameters `t`. -/
theorem finite_pole_line (hg : G ∈ glgGL2 (Q p)) {X : C p} (hX : X ∈ Vec (Q p)) :
    {t : ℝ | ¬ IsUnit (G 1 0 * (X + algebraMap ℝ (C p) t) + G 1 1)}.Finite := by
  apply Set.Subsingleton.finite
  intro t ht t' ht'
  have h1 : (1 : C p) ∈ Vec (Q p) := by simpa using algebraMap_mem_Vec (Q p) 1
  have hmem : ∀ s : ℝ, X + algebraMap ℝ (C p) s ∈ Vec (Q p) := fun s =>
    Submodule.add_mem _ hX (algebraMap_mem_Vec (Q p) s)
  rcases unit_or_pole hg (hmem t) with h | ⟨-, -, e⟩
  · exact absurd h ht
  rcases unit_or_pole hg (hmem t') with h | ⟨-, -, e'⟩
  · exact absurd h ht'
  exact GMtoGL2.algebraMap_C_injective (add_left_cancel (e.trans e'.symm))

/-- **`thm:isometries-and-mobius`, item 3, second sentence** (auto tex line 4093):

> If `n` is odd, the sign of `Δ(g)` depends only on the element of `GM(n)` induced by `g`.

Conventions: `n = p + 1`, so "`n` odd" is `Even p`; `g, h ∈ GL₂(C_n)` with real
pseudodeterminants `Δg, Δh`. "`g` and `h` induce the same element of `GM(n)`" is weakened to:
`gmap g x = gmap h x` at every `x ∈ V_n` where both `cx + d` are invertible (no condition at the
poles or at `∞`), so the statement is stronger than printed.

Proof (as in the tex, `lem:identity-scalar` and `eqn:center`): `M = Adj(g) h` satisfies
`M(x) = x` on `V_n`, extended from the complement of the two poles by comparing powers of `t`
along lines; so `M = z I₂` with `z` central, hence real (`center_eq_real`), and
`Δg h = z g`, whence `Δg² Δh = z² Δg`. -/
theorem item3_odd (hp : Even p) {g h : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p))
    (hh : h ∈ glgGL2 (Q p)) {Δg Δh : ℝ} (hΔg : pseudodet (Q p) g = algebraMap ℝ (C p) Δg)
    (hΔh : pseudodet (Q p) h = algebraMap ℝ (C p) Δh)
    (hsame : ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) → IsUnit (h 1 0 * vec p x + h 1 1) →
      gmap g x = gmap h x) :
    (0 < Δg ↔ 0 < Δh) := by
  obtain ⟨h1, h2, h3, h4⟩ := Magic.gl2_relations hg
  rw [hΔg] at h3 h4
  set M := cliffordAdj (Q p) g * h with hM
  have hMe : ∀ (i : Fin 2) (X : C p), M i 0 * X + M i 1 =
      cliffordAdj (Q p) g i 0 * (h 0 0 * X + h 0 1) + cliffordAdj (Q p) g i 1 *
        (h 1 0 * X + h 1 1) := by
    intro i X; simp only [hM, Matrix.mul_apply, Fin.sum_univ_two]; noncomm_ring
  -- `M(X) = X` where both maps are defined
  have hgood : ∀ X ∈ Vec (Q p), IsUnit (g 1 0 * X + g 1 1) → IsUnit (h 1 0 * X + h 1 1) →
      M 0 0 * X + M 0 1 = X * (M 1 0 * X + M 1 1) := by
    intro X hX hug huh
    obtain ⟨x, rfl⟩ := GMtoGL2.vec_of_mem hX
    have he := hsame x hug huh
    simp only [gmap] at he
    set wg := g 1 0 * vec p x + g 1 1
    set wh := h 1 0 * vec p x + h 1 1
    have huh' : h 0 0 * vec p x + h 0 1 =
        (g 0 0 * vec p x + g 0 1) * Ring.inverse wg * wh := by
      rw [he, mul_assoc, Ring.inverse_mul_cancel _ huh, mul_one]
    have fac : ∀ α β U : C p, α * (U * Ring.inverse wg * wh) + β * wh =
        (α * U + β * wg) * Ring.inverse wg * wh := by
      intro α β U
      have : β * wh = β * wg * Ring.inverse wg * wh := by
        rw [mul_assoc β wg, Ring.mul_inverse_cancel _ hug, mul_one]
      rw [this]; noncomm_ring
    have r0 : cliffordAdj (Q p) g 0 0 * (g 0 0 * vec p x + g 0 1) +
        cliffordAdj (Q p) g 0 1 * wg = algebraMap ℝ (C p) Δg * vec p x := by
      have : cliffordAdj (Q p) g 0 0 * (g 0 0 * vec p x + g 0 1) +
          cliffordAdj (Q p) g 0 1 * wg =
          (reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0) * vec p x +
            (reverse (g 1 1) * g 0 1 - reverse (g 0 1) * g 1 1) := by
        simp only [cliffordAdj, transpose, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, wg]
        noncomm_ring
      rw [this, h3, sub_eq_zero.2 h2, add_zero]
    have r1 : cliffordAdj (Q p) g 1 0 * (g 0 0 * vec p x + g 0 1) +
        cliffordAdj (Q p) g 1 1 * wg = algebraMap ℝ (C p) Δg := by
      have : cliffordAdj (Q p) g 1 0 * (g 0 0 * vec p x + g 0 1) +
          cliffordAdj (Q p) g 1 1 * wg =
          (reverse (g 0 0) * g 1 0 - reverse (g 1 0) * g 0 0) * vec p x +
            (reverse (g 0 0) * g 1 1 - reverse (g 1 0) * g 0 1) := by
        simp only [cliffordAdj, transpose, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, wg]
        noncomm_ring
      rw [this, h4, sub_eq_zero.2 h1.symm, zero_mul, zero_add]
    have e0 : M 0 0 * vec p x + M 0 1 = Δg • (vec p x * (Ring.inverse wg * wh)) := by
      rw [hMe, huh', fac, r0, Algebra.smul_def, mul_assoc, mul_assoc]
    have e1 : M 1 0 * vec p x + M 1 1 = Δg • (Ring.inverse wg * wh) := by
      rw [hMe, huh', fac, r1, Algebra.smul_def, mul_assoc]
    rw [e0, e1, mul_smul_comm]
  -- extension to all of `V_n`
  have hall : ∀ X ∈ Vec (Q p), M 0 0 * X + M 0 1 = X * (M 1 0 * X + M 1 1) := by
    intro X hX
    have hS := (finite_pole_line hg hX).union (finite_pole_line hh hX)
    have hinf := hS.infinite_compl
    have key : ∀ t ∈ ({t : ℝ | ¬ IsUnit (g 1 0 * (X + algebraMap ℝ (C p) t) + g 1 1)} ∪
        {t : ℝ | ¬ IsUnit (h 1 0 * (X + algebraMap ℝ (C p) t) + h 1 1)})ᶜ,
        (M 0 0 * X + M 0 1 - X * (M 1 0 * X + M 1 1)) +
          t • (M 0 0 - M 1 0 * X - X * M 1 0 - M 1 1) + (t ^ 2) • (-M 1 0) = 0 := by
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
      have := hgood _ (Submodule.add_mem _ hX (algebraMap_mem_Vec (Q p) t)) ht.1 ht.2
      rw [← sub_eq_zero] at this
      rw [← this, Algebra.algebraMap_eq_smul_one]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul,
        pow_two, smul_add, smul_sub, smul_neg]
      module
    obtain ⟨t1, ht1⟩ := hinf.nonempty
    obtain ⟨t2, ht2, ht2'⟩ := (hinf.sdiff (Set.toFinite {t1})).nonempty
    obtain ⟨t3, ht3, ht3'⟩ := (hinf.sdiff (Set.toFinite {t1, t2})).nonempty
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at ht2' ht3'
    obtain ⟨hA0, -, -⟩ := quad_zero (Ne.symm ht2') (Ne.symm ht3'.1) (Ne.symm ht3'.2)
      (key t1 ht1) (key t2 ht2) (key t3 ht3)
    exact sub_eq_zero.1 hA0
  obtain ⟨hb, hc, had, hz⟩ := identity_scalar_core (Q p)
    (isUnit_iff_ne_zero.mpr two_ne_zero) hall
  obtain ⟨r, hr⟩ := center_eq_real hp (fun y => (Subalgebra.mem_center_iff.1 hz y).symm)
  have hMr : M = algebraMap ℝ (Matrix (Fin 2) (Fin 2) (C p)) r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply, hb, hc, ← had, hr]
  have hkey : Δg • h = r • g := by
    have e : g * M = Δg • h := by
      rw [hM, ← mul_assoc, mul_adj_eq hg hΔg, ← Algebra.smul_def]
    rw [← e, hMr, ← Algebra.commutes, Algebra.smul_def]
  have hpd := congrArg (pseudodet (Q p)) hkey
  rw [pseudodet_smul, pseudodet_smul, hΔg, hΔh, Algebra.smul_def, Algebra.smul_def, ← map_mul,
    ← map_mul] at hpd
  have hpd' := GMtoGL2.algebraMap_C_injective hpd
  obtain ⟨Δg', hg0, hg'⟩ := pseudodet_real hg
  obtain ⟨Δh', hh0, hh'⟩ := pseudodet_real hh
  have hg0' : Δg ≠ 0 := by
    rwa [show Δg = Δg' from GMtoGL2.algebraMap_C_injective (by rw [← hΔg, hg'])]
  have hh0' : Δh ≠ 0 := by
    rwa [show Δh = Δh' from GMtoGL2.algebraMap_C_injective (by rw [← hΔh, hh'])]
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul, mul_eq_zero, or_self] at hpd'
    tauto
  have hprod : 0 < Δg * Δh := by
    have : Δg * Δh * Δg = (r * r) * Δg := by rw [← hpd']; ring
    have h' : Δg * Δh = r * r := mul_right_cancel₀ hg0' this
    rw [h']; exact mul_self_pos.2 hr0
  constructor
  · intro h0; exact pos_of_mul_pos_right hprod h0.le
  · intro h0; exact pos_of_mul_pos_left hprod h0.le


/-! ### Item 2: factorization into basic maps -/

/-- The basic maps of item 2 (and of the remark after the proof), as maps `C_n → C_n`:
translations `x ↦ x + μ` (`μ ∈ V_n`), the inversion `x ↦ -x^{-1}`, dilatations `x ↦ λ² x`
(`λ > 0`), rotations `x ↦ a x (a')^{-1}` (`a ∈ C_n^×`), and the reflection `x ↦ -x`. -/
def IsBasicMap (f : C p → C p) : Prop :=
  (∃ μ ∈ Vec (Q p), f = fun x => x + μ) ∨ (f = fun x => -Ring.inverse x) ∨
    (∃ l : ℝ, 0 < l ∧ f = fun x => (l ^ 2) • x) ∨
    (∃ a ∈ cliffordGroup (Q p), f = fun x => a * x * Ring.inverse (involute a)) ∨
    (f = fun x => -x)

/-- The composite `f₁ ∘ ⋯ ∘ f_k` of a list of maps. -/
def compList (fs : List (C p → C p)) : C p → C p := fs.foldr (· ∘ ·) id

theorem compList_append (fs gs : List (C p → C p)) (x : C p) :
    compList (fs ++ gs) x = compList fs (compList gs x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [compList, List.cons_append, List.foldr_cons, Function.comp] at ih ⊢; rw [ih]

theorem compList_cons (f : C p → C p) (fs : List (C p → C p)) (x : C p) :
    compList (f :: fs) x = f (compList fs x) := rfl

/-- A real scaling `x ↦ s x`, `s ≠ 0`, is a dilatation or a dilatation followed by `x ↦ -x`. -/
theorem scaling_basic {s : ℝ} (hs : s ≠ 0) :
    ∃ fs : List (C p → C p), (∀ f ∈ fs, IsBasicMap f) ∧ ∀ x, compList fs x = s • x := by
  rcases hs.lt_or_gt with hneg | hpos
  · refine ⟨[fun x => -x, fun x => (Real.sqrt (-s) ^ 2) • x], ?_, fun x => ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl ⟨_, Real.sqrt_pos.2 (neg_pos.2 hneg), rfl⟩))
    · simp only [compList, List.foldr_cons, List.foldr_nil, Function.comp, id]
      rw [Real.sq_sqrt (neg_pos.2 hneg).le, neg_smul, neg_neg]
  · refine ⟨[fun x => (Real.sqrt s ^ 2) • x], ?_, fun x => ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact Or.inr (Or.inr (Or.inl ⟨_, Real.sqrt_pos.2 hpos, rfl⟩))
    · simp only [compList, List.foldr_cons, List.foldr_nil, Function.comp, id]
      rw [Real.sq_sqrt hpos.le]

theorem inverse_eq_of_mul_eq_one {x y : C p} (h : x * y = 1) : Ring.inverse x = y := by
  have h' : y * x = 1 := mul_eq_one_symm_of_finite (R := ℝ) h
  have hu : IsUnit x := ⟨⟨x, y, h, h'⟩, rfl⟩
  calc Ring.inverse x = Ring.inverse x * (x * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- For an invertible `y` with `y ȳ = N ∈ ℝ`: `y' y^* = N`, so `y^* = N (y')^{-1}`. -/
theorem reverse_eq_smul_inv {y : C p} {N : ℝ} (hN : nrd (Q p) y = algebraMap ℝ (C p) N)
    (hN0 : N ≠ 0) : reverse y = N • Ring.inverse (involute y) := by
  have h1 : involute y * reverse y = algebraMap ℝ (C p) N := by
    have := congrArg involute hN
    rwa [nrd, map_mul, bar_apply, involute_involute, AlgHom.commutes] at this
  have h2 : involute y * (N⁻¹ • reverse y) = 1 := by
    rw [mul_smul_comm, h1, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hN0, map_one]
  rw [inverse_eq_of_mul_eq_one h2, smul_smul, mul_inv_cancel₀ hN0, one_smul]

theorem involute_mem_group {a : C p} (ha : a ∈ cliffordGroup (Q p)) :
    involute a ∈ cliffordGroup (Q p) := by
  obtain ⟨⟨⟨r, hr⟩, hconj⟩, hu⟩ := ha
  refine ⟨⟨⟨r, ?_⟩, fun v hv => ?_⟩, hu.map involute⟩
  · change involute a * bar (Q p) (involute a) = _
    have := congrArg involute hr
    change involute (a * bar (Q p) a) = _ at this
    rw [map_mul, AlgHom.commutes] at this
    rw [← this, bar_apply, bar_apply, reverse_involute]
  · have h := parity_mem_Vec (Q p) (hconj _ (parity_mem_Vec (Q p) hv))
    simpa only [parity, transpose, map_mul, involute_involute, reverse_involute] using h

/-- **`thm:isometries-and-mobius`, item 2** (auto tex `cliff-revised-revision-01-auto.tex`, label
`item:factorization-in-gm`, line 4092):

> Every element of `GM(n)` is a composition of translations, inversions, dilatations, special
> orthogonal transformations, and the reflection `x ↦ -x`.

Conventions: an element of `GM(n)` is given by a matrix `g` as in `def:moebius`
(`IsMoebiusMatrix p g`); the basic maps are those of `IsBasicMap`, with the explicit
formulas of the remark following the proof ("rotations `x ↦ a x (a')^{-1}`, `a ∈ C_n^×`").

Divergences:
* The factorization is an identity of formulas on `D_n = {x ∈ V_n : cx + d ∈ C_n^×}` (all of
  `V_n` minus at most one point), not an identity of homeomorphisms of `S^n`: the basic maps
  are written as maps `C_n → C_n` with `Ring.inverse` (so `0 ↦ 0` under inversion), and the
  extension to `S^n` (by continuity, `D_n` being dense) is not formalized.
* That the rotations `x ↦ a x (a')^{-1}` are special orthogonal transformations of `V_n` is
  not proved here.
* The factorization is the classical one, not quoted from `[Waterman1993, Lemma 10]`:
  for `c = 0`, `g(x) = (N(a)/Δ) a x (a')^{-1} + b d^{-1}`; for `c ≠ 0`,
  `g(x) = a c^{-1} + (Δ/N(c)) c' (-(x + c^{-1}d)^{-1}) c^{-1}`; a real factor `s ≠ 0` is a
  dilatation by `|s|`, composed with `x ↦ -x` when `s < 0`. -/
theorem item2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    ∃ fs : List (C p → C p), (∀ f ∈ fs, IsBasicMap f) ∧
      ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) → gmap g x = compList fs (vec p x) := by
  have hG := (GMtoGL2.gm_to_gl2 hg).1
  obtain ⟨Δ, hΔ0, hΔ⟩ := pseudodet_real hG
  obtain ⟨h1, -, h3, h4⟩ := Magic.gl2_relations hG
  rw [hΔ] at h3 h4
  obtain ⟨-, -, ⟨ha3, -, hc3, -⟩, ⟨hac, -⟩, -, -⟩ := id hG
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  rcases zero_or_unit hc3 with hc0 | ⟨N, hN0, hN, hcu, hcinv⟩
  · -- `c = 0`
    have hpd : a * reverse d = algebraMap ℝ (C p) Δ := by
      rw [← hΔ, pseudodet, show g 1 0 = c from rfl, hc0]; simp [a, d]
    rcases zero_or_unit ha3 with ha0 | ⟨Na, hNa0, hNa, hau, -⟩
    · exfalso; rw [ha0, zero_mul] at hpd
      exact hΔ0 (GMtoGL2.algebraMap_C_injective (by rw [← hpd, map_zero]))
    have hdinv : Ring.inverse d = Δ⁻¹ • reverse a := by
      apply inverse_eq_of_mul_eq_one
      have := congrArg reverse hpd
      rw [reverse.map_mul, reverse_reverse, reverse.commutes] at this
      rw [mul_smul_comm, this, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hΔ0, map_one]
    have hd : IsUnit d := by
      have h0 := unit_or_pole hG (Submodule.zero_mem _)
      simp only [mul_zero, zero_add] at h0
      rcases h0 with h | ⟨h, -⟩
      · exact h
      · exact absurd (show IsUnit c from h) (hc0 ▸ not_isUnit_zero)
    have hbd : b * Ring.inverse d ∈ Vec (Q p) := by
      have := gx_mem_Vec hG (Submodule.zero_mem _) (by simpa [c, hc0] using hd)
      simpa [c, hc0] using this
    obtain ⟨fs, hfs, hfx⟩ := scaling_basic (p := p) (div_ne_zero hNa0 hΔ0)
    refine ⟨[fun x => x + b * Ring.inverse d] ++ fs ++
      [fun x => a * x * Ring.inverse (involute a)], ?_, fun x _ => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl
      · exact Or.inl ⟨_, hbd, rfl⟩
      · exact hfs f hf
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ⟨(entries_mon hG).1, hau⟩, rfl⟩)))
    · rw [compList_append, compList_append, compList_cons, hfx]
      simp only [compList, List.foldr_cons, List.foldr_nil, Function.comp, id]
      have e : a * vec p x * Ring.inverse d =
          (Na / Δ) • (a * vec p x * Ring.inverse (involute a)) := by
        rw [hdinv, reverse_eq_smul_inv hNa hNa0, smul_smul, mul_smul_comm, div_eq_inv_mul]
      rw [gmap, show g 1 0 = c from rfl, hc0, zero_mul, zero_add, add_mul]
      change a * vec p x * Ring.inverse d + b * Ring.inverse d = _
      rw [e]
  · -- `c ≠ 0`
    have hcd : Ring.inverse c * d ∈ Vec (Q p) := cinv_d_mem hG hcu
    have hac' : a * Ring.inverse c ∈ Vec (Q p) := by
      rw [hcinv, mul_smul_comm]; exact Submodule.smul_mem _ _ hac
    have hc'g : involute c ∈ cliffordGroup (Q p) :=
      involute_mem_group ⟨(entries_mon hG).2.2.1, hcu⟩
    obtain ⟨fs, hfs, hfx⟩ := scaling_basic (p := p) (div_ne_zero hΔ0 hN0)
    refine ⟨[fun x => x + a * Ring.inverse c] ++ fs ++
      [fun x => involute c * x * Ring.inverse (involute (involute c)),
        fun x => -Ring.inverse x, fun x => x + Ring.inverse c * d], ?_, fun x hw => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl | rfl | rfl
      · exact Or.inl ⟨_, hac', rfl⟩
      · exact hfs f hf
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hc'g, rfl⟩)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨_, hcd, rfl⟩
    · rw [compList_append, compList_append, compList_cons, hfx]
      simp only [compList, List.foldr_cons, List.foldr_nil, Function.comp, id, involute_involute]
      set X := vec p x
      have hw' : c * X + d = c * (X + Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
      have hinvw : Ring.inverse (c * X + d) =
          Ring.inverse (X + Ring.inverse c * d) * Ring.inverse c := by
        rw [hw', Ring.inverse_mul (Or.inl hcu)]
      have hnum : a * X + b = a * Ring.inverse c * (c * X + d) + (b - a * Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc (a * Ring.inverse c), mul_assoc a, Ring.inverse_mul_cancel _ hcu,
          mul_one]; abel
      -- `b - a c⁻¹ d = -(Δ/N) c'`
      have hic : involute c * reverse c = algebraMap ℝ (C p) N := by
        have := congrArg involute hN
        rwa [nrd, map_mul, bar_apply, involute_involute, AlgHom.commutes] at this
      have hinvl : (N⁻¹ • involute c) * reverse c = 1 := by
        rw [smul_mul_assoc, hic, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hN0, map_one]
      have hcad : reverse c * (a * Ring.inverse c * d) = reverse a * d := by
        rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (reverse a) c, Ring.mul_inverse_cancel _ hcu,
          mul_one]
      have hcs : reverse c * (b - a * Ring.inverse c * d) = -algebraMap ℝ (C p) Δ := by
        rw [mul_sub, hcad, ← h4]; abel
      have hb : b - a * Ring.inverse c * d = -((Δ / N) • involute c) := by
        calc b - a * Ring.inverse c * d
            = (N⁻¹ • involute c) * reverse c * (b - a * Ring.inverse c * d) := by
              rw [hinvl, one_mul]
          _ = -((Δ / N) • involute c) := by
              rw [mul_assoc, hcs, mul_neg, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
                div_eq_mul_inv]
      change (a * X + b) * Ring.inverse (c * X + d) = _
      rw [hnum, add_mul, mul_assoc (a * Ring.inverse c), Ring.mul_inverse_cancel _ hw, mul_one, hb,
        hinvw]
      simp only [smul_mul_assoc, mul_neg, neg_mul, mul_assoc, smul_neg]
      abel


/-! ### Item 4 -/

/-- The data of the map `S^n → S^n` of `g ∈ GL₂(C_n)`: off the pole `g(x) ∈ V_n`; the pole, if
any, is the single point `x = -c⁻¹d`; and `g(∞) = ∞` (`c = 0`) or `g(∞) = a c⁻¹ ∈ V_n`. -/
theorem map_data (hG : G ∈ glgGL2 (Q p)) :
    (∀ x : E p, IsUnit (G 1 0 * vec p x + G 1 1) → ∃ y : E p, vec p y = gmap G x) ∧
    (∀ x : E p, ¬ IsUnit (G 1 0 * vec p x + G 1 1) →
      IsUnit (G 1 0) ∧ vec p x = -(Ring.inverse (G 1 0) * G 1 1)) ∧
    (G 1 0 = 0 ∨ (IsUnit (G 1 0) ∧ ∃ y : E p, vec p y = G 0 0 * Ring.inverse (G 1 0))) := by
  refine ⟨fun x hx => GMtoGL2.vec_of_mem (gx_mem_Vec hG (AffineMoebius.vec_mem_Vec x) hx),
    fun x hx => ?_, ?_⟩
  · rcases unit_or_pole hG (AffineMoebius.vec_mem_Vec x) with h | ⟨h1, -, h2⟩
    · exact absurd h hx
    · exact ⟨h1, h2⟩
  · obtain ⟨-, -, ⟨-, -, hc3, -⟩, ⟨hac, -⟩, -, -⟩ := id hG
    rcases zero_or_unit hc3 with h0 | ⟨r, -, -, hcu, hcinv⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hcu, GMtoGL2.vec_of_mem ?_⟩
      rw [hcinv, mul_smul_comm]; exact Submodule.smul_mem _ _ hac

/-- **`thm:isometries-and-mobius`, item 4** (auto tex `cliff-revised-revision-01-auto.tex`,
line 4094):

> If `(a b; c d) ∈ GL₂(C_n)`, then `g(x) = (ax+b)(cx+d)^{-1}` is an element of `GM(n)`.
> In particular, the map `GL₂(C_n) → GM(n)` is well-defined.

together with the last sentence of its proof ("Surjectivity of the map comes from
`thm:gm-to-gl2`").

What is formalized (this is what the tex proof shows): for every `m = n + k ≥ n`,
`g ∈ GL₂(C_m)` (`incl_mem_glgGL2`), and `x ↦ g(x)` defines a map `S^m → S^m`: off the pole
`g(x) ∈ V_m`, the pole is the single point `x = -c^{-1}d` (with `c` invertible), and
`g(∞) = ∞` (if `c = 0`) or `g(∞) = a c^{-1} ∈ V_m`. Surjectivity: every matrix as in
`def:moebius` lies in `GL₂(C_n)`.

Divergence (PARTIAL): that this map is a homeomorphism of `S^m` (continuity at the pole and at
`∞`, and bijectivity on `S^m`) is not formalized; the printed proof does not argue it either.
Bijectivity on `ℋ^{n+1}` for `Δ > 0` is in `item1`. -/
theorem item4 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    (∀ k : ℕ, g.map (incl p k) ∈ glgGL2 (Q (p + k)) ∧
      (∀ x : E (p + k), IsUnit (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) →
        ∃ y : E (p + k), vec (p + k) y = gmap (g.map (incl p k)) x) ∧
      (∀ x : E (p + k), ¬ IsUnit (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) →
        IsUnit (incl p k (g 1 0)) ∧
          vec (p + k) x = -(Ring.inverse (incl p k (g 1 0)) * incl p k (g 1 1))) ∧
      (incl p k (g 1 0) = 0 ∨ (IsUnit (incl p k (g 1 0)) ∧
        ∃ y : E (p + k), vec (p + k) y = incl p k (g 0 0) * Ring.inverse (incl p k (g 1 0))))) ∧
    (∀ g' : Matrix (Fin 2) (Fin 2) (C p), IsMoebiusMatrix p g' → g' ∈ glgGL2 (Q p)) :=
  ⟨fun k => ⟨incl_mem_glgGL2 hg k, map_data (incl_mem_glgGL2 hg k)⟩,
    fun _ hg' => (GMtoGL2.gm_to_gl2 hg').1⟩


/-! ### Item 5: the kernel of the action on `ℋ^{n+1}` -/

/-- The unit vector `i_n ∈ V_{n+1}` in coordinates. -/
def eN (p : ℕ) : E (p + 1) := (0, Pi.single (Fin.last p) 1)

theorem eN_last (p : ℕ) : (eN p).2 (Fin.last p) = 1 := by simp [eN]

/-- **`thm:isometries-and-mobius`, item 5, the kernel** (proof of item 5, auto tex line 4128):
"The kernel of the action is `{±1}`": an element of `SL₂(C_n)` acting trivially on `ℋ^{n+1}` is
`±I₂`.

The proof is not the printed one (which passes through `S^n` and `lem:identity-scalar`): the
identity `ax + b = x(cx + d)` on `ℋ^{n+1}` extends to all of `V_{n+1}` by comparing powers of
`t` along `x + t i_n`; then `lem:identity-scalar` in `C_{n+1}` gives `g = z I₂` with `z` central
in `C_{n+1}`, hence `z ∈ ℝ` (it commutes with `V_n` and `i_n`), and `Δ = z² = 1`. -/
theorem item5_kernel {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgSL2 (Q p))
    (htriv : ∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      gmap (g.map (incl p 1)) x = vec (p + 1) x) :
    g = 1 ∨ g = -1 := by
  obtain ⟨hG, hΔ1⟩ := hg
  set a1 := step p (g 0 0); set b1 := step p (g 0 1)
  set c1 := step p (g 1 0); set d1 := step p (g 1 1)
  set P : C (p + 1) → C (p + 1) := fun X => a1 * X + b1 - X * (c1 * X + d1) with hP
  have hH : ∀ x : E (p + 1), 0 < x.2 (Fin.last p) → P (vec (p + 1) x) = 0 := by
    intro x hx
    have hw := isUnit_of_height hG x hx.ne'
    have h := htriv x hx
    change (a1 * vec (p + 1) x + b1) * Ring.inverse (c1 * vec (p + 1) x + d1) = vec (p + 1) x at h
    change IsUnit (c1 * vec (p + 1) x + d1) at hw
    have : a1 * vec (p + 1) x + b1 = vec (p + 1) x * (c1 * vec (p + 1) x + d1) := by
      calc a1 * vec (p + 1) x + b1 = (a1 * vec (p + 1) x + b1) *
            Ring.inverse (c1 * vec (p + 1) x + d1) * (c1 * vec (p + 1) x + d1) := by
            rw [mul_assoc, Ring.inverse_mul_cancel _ hw, mul_one]
        _ = _ := by rw [h]
    simp only [hP]; rw [this, sub_self]
  have hall : ∀ x : E (p + 1), P (vec (p + 1) x) = 0 := by
    intro x
    set U := vec (p + 1) (eN p)
    set X := vec (p + 1) x
    have hline : ∀ t : ℝ, P (X + t • U) = P X + t • (a1 * U - X * c1 * U - U * c1 * X - U * d1) +
        (t ^ 2) • (-(U * c1 * U)) := by
      intro t
      simp only [hP, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, pow_two, smul_smul,
        smul_add, smul_sub, smul_neg, mul_assoc]
      module
    have hpt : ∀ t : ℝ, |x.2 (Fin.last p)| < t → P X + t • (a1 * U - X * c1 * U - U * c1 * X -
        U * d1) + (t ^ 2) • (-(U * c1 * U)) = 0 := by
      intro t ht
      rw [← hline]
      have : X + t • U = vec (p + 1) (x + t • eN p) := by simp [X, U, map_add, map_smul]
      rw [this]
      apply hH
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, eN_last, smul_eq_mul,
        mul_one]
      have := neg_abs_le (x.2 (Fin.last p)); linarith
    set T := |x.2 (Fin.last p)|
    obtain ⟨h0, -, -⟩ := quad_zero (t1 := T + 1) (t2 := T + 2) (t3 := T + 3) (by linarith)
      (by linarith) (by linarith) (hpt _ (by linarith)) (hpt _ (by linarith)) (hpt _ (by linarith))
    exact h0
  have hcore : ∀ X ∈ Vec (Q (p + 1)), a1 * X + b1 = X * (c1 * X + d1) := by
    intro X hX
    obtain ⟨x, rfl⟩ := GMtoGL2.vec_of_mem hX
    exact sub_eq_zero.1 (hall x)
  obtain ⟨hb, hc, had, hz⟩ := identity_scalar_core (Q (p + 1))
    (isUnit_iff_ne_zero.mpr two_ne_zero) hcore
  have hz' := Subalgebra.mem_center_iff.1 hz
  obtain ⟨r, hr⟩ := eq_algebraMap_of_comm (P := g 0 0)
    (fun w => step_injective p (by rw [map_mul, map_mul, step_ι]; exact (hz' _).symm))
    (hz' _).symm
  have hb0 : g 0 1 = 0 := step_injective p (by rw [map_zero]; exact hb)
  have hc0 : g 1 0 = 0 := step_injective p (by rw [map_zero]; exact hc)
  have hd : g 1 1 = algebraMap ℝ (C p) r := step_injective p (by rw [← hr]; exact had.symm)
  have hrr : r * r = 1 := by
    have : pseudodet (Q p) g = algebraMap ℝ (C p) (r * r) := by
      rw [pseudodet, hr, hd, hc0]; simp [transpose]
    rw [hΔ1, ← map_one (algebraMap ℝ (C p))] at this
    exact (GMtoGL2.algebraMap_C_injective this).symm
  have hr1 : r = 1 ∨ r = -1 := by
    have : (r - 1) * (r + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hr1 with rfl | rfl
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hr, hb0, hc0, hd]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hr, hb0, hc0, hd]

end CliffAuto.Mobius.Isometries

