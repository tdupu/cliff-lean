import CliffAuto.Representability.McInroySpinDegenerate

/-!
# `thm:mcinroy-correction`, Conrad clause, the prime `p = 2`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (label line 788, statement lines 789-790):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

**This file is a PROXY and a negative result. Conrad's notion is not formalized.** It extends
`McInroySpinDegenerate` (odd `p`) and `McInroySpinCorankOne` to `p = 2`.

Conventions as in `McInroySpinDegenerate`: `Q = bigQ M = x^2 - yz + q_M` on
`W = (𝔽_2^m × (𝔽_2 × 𝔽_2)) × 𝔽_2`, the paper's `Clf(Q_{𝔽_2})` is `CliffordAlgebra (Qp M 2)`
with `Qp M 2 = -Q_{𝔽_2}`, `Spin_Q(𝔽_2)` is `glgSpin (Qp M 2)` (`defn:spin`), `m = n - 1`, and
`d_1⋯d_{n-1}` is read as `det(M + Mᵀ)`.

## Why the odd-`p` construction fails at `2`

At odd `p` the construction takes `r ≠ 0` in the polar radical and gets `Q(r) = 0` from
`2 Q(r) = B(r, r) = 0` (`McInroySpinDegenerate.Qp_rVec`, which needs `2 ≠ 0`). At `p = 2` the
polar form is alternating, `B(r, r) = 0` carries no information, and the polar radical always
contains `e_x` with `Q(e_x) = 1` (`exVec_radical`, `Qp_exVec`). So "degenerate" in the polar
sense of `McInroyDegenerate.bigQ_degenerate_iff` holds at `2` for every `q`, but the input of the
construction, a nonzero radical `r` with `Q(r) = 0`, need not exist.

## Results

* `isotropic_radical_iff` (the correct `2`-adic statement): `Q_{𝔽_2}` has a nonzero polar-radical
  vector `r` with `Q(r) = 0` iff `2 ∣ det(M + Mᵀ)`. The witness is `r = r_u + Q(r_u) e_x`
  with `u ∈ ker(M + Mᵀ) mod 2`, using `Q` additive and `c^2 = c` on `𝔽_2`.
* `mcinroy_two_unipotent` (`2 ∣ det(M + Mᵀ)`): `g = 1 + ι(r)ι(w) ∈ Spin_Q(𝔽_2)`, `g ≠ 1`,
  `(g - 1)^2 = 0`, `g` acts on `W` by the nontrivial transvection `v ↦ v + B(w, v) r`, and
  `g ∈` Mathlib's `spinGroup`. Same shape as `mcinroy_spin_unipotent` without `g ≠ -1`
  (`-1 = 1` in characteristic `2`).
* `mcinroy_two_kernel` (`2 ∣ det(M + Mᵀ)`): `g = 1 + ι(r)ι(e_x) ∈ Spin_Q(𝔽_2)`, `g ≠ 1`, commutes
  with every vector. As `μ₂(𝔽_2) = {1}`, the kernel of the vector action on `𝔽_2`-points is
  larger than `μ₂(𝔽_2)`. Unlike odd `p` (corank `≥ 2` needed), this needs only `2 ∣ det`,
  because `e_x` supplies the second radical direction.
* `two_dvd_det_of_odd`: for `m` odd, `2 ∣ det(M + Mᵀ)` always (`M + Mᵀ ≡ M - Mᵀ` mod `2`).
* `two_dvd_det_diagonal`: for diagonal `q` with `m ≥ 1`, `2 ∣ det(M + Mᵀ)`.
* `radical_of_odd`: if `det(M + Mᵀ)` is odd (possible only for `m` even), the polar radical of
  `Q_{𝔽_2}` is exactly `{0, e_x}`, and `Q(e_x) ≠ 0`.
* `mcinroy_two_counterexample`: `q = y₁² + y₁y₂ + y₂²` (positive definite, `n = 3`,
  `det(M + Mᵀ) = 3`) is polar-degenerate at `2`, has radical `{0, e_x}` with `Q(e_x) ≠ 0`, and no
  isotropic radical vector.
* Characteristic-free helpers: `algebraMap_injective_field`, `ι_mul_ι_ne_algebraMap'`,
  `gElt_ne_one'` (the odd-`p` versions assumed `Invertible 2`).

## Divergences and consequences for the manuscript

* Proxy only. Conrad's spin group of a non-degenerate quadratic space is not formalized.
* Background, NOT formalized and NOT checked against the source here: in Conrad's appendix an
  odd-rank quadratic space over a field of characteristic `2` counts as non-degenerate when its
  polar radical is a line on which `Q` is nonzero. `radical_of_odd` proves exactly this shape for
  `Q_{𝔽_2}` when `det(M + Mᵀ)` is odd. If that reading of Conrad is right, `Q` is
  non-degenerate over `ℤ_(2)` for the counterexample, and the clause "at the primes dividing
  `2d_1⋯d_{n-1}` … `Spin_Q` is not the spin group of a non-degenerate quadratic space" is FALSE
  at `p = 2` for that `q`, under the reading `d_1⋯d_{n-1} = det(M + Mᵀ)`. It is consistent with
  the formal results for diagonal `q` (`two_dvd_det_diagonal`), for `m` odd, and whenever
  `2 ∣ det(M + Mᵀ)`.
* "Integral" is read as "given by an integer matrix" (as in `Intro.lean`). If it means a
  classically integral form (even cross terms), then `M + Mᵀ = 2·Gram`, `2 ∣ det` for `m ≥ 1`,
  and the counterexample is excluded.
* The kernel statement is about `𝔽_2`-points; the group-scheme statement (`μ₂` non-étale in
  characteristic `2`) is not formalized.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 54) on 2026-11-15, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.McInroyTwo

open CliffAuto.Intro CliffAuto.Representability.McInroyDegenerate
  CliffAuto.Representability.McInroySpinDegenerate Matrix

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a field, `K → Clf(V, Q)` is injective (no hypothesis on `2`). -/
theorem algebraMap_injective_field (Q : QuadraticForm K V) :
    Function.Injective (algebraMap K (CliffordAlgebra Q)) := by
  classical
  let : LinearOrder (Module.Basis.ofVectorSpaceIndex K V) := linearOrderOfSTO WellOrderingRel
  obtain ⟨Q', rfl⟩ : ∃ Q' : QuadraticForm K V, Q = -Q' := ⟨-Q, (neg_neg Q).symm⟩
  exact algebraMap_injective_of_basis Q' (Module.Basis.ofVectorSpace K V)

variable {Q : QuadraticForm K V}

/-- Characteristic-free version of `McInroySpinDegenerate.ι_mul_ι_ne_algebraMap`. -/
theorem ι_mul_ι_ne_algebraMap' {r w : V} (d d' : Module.Dual K V) (hd : d r ≠ 0)
    (hd'r : d' r = 0) (hd'w : d' w ≠ 0) (c : K) :
    ι Q r * ι Q w ≠ algebraMap K _ c := by
  intro h
  have := congrArg (fun y => contractLeft d (contractLeft d' y)) h
  simp only [contractLeft_ι_mul, contractLeft_ι, contractLeft_algebraMap, hd'r,
    map_zero, Algebra.smul_def] at this
  rw [zero_mul, zero_sub, map_neg, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    contractLeft_ι, Algebra.smul_def, ← map_mul, neg_eq_zero] at this
  exact mul_ne_zero hd'w hd
    (algebraMap_injective_field Q (this.trans (map_zero _).symm))

/-- `g_w = 1 + ι r ι w ≠ 1` under the hypotheses of `ι_mul_ι_ne_algebraMap'`, in every
characteristic. -/
theorem gElt_ne_one' {r w : V} (d d' : Module.Dual K V) (hd : d r ≠ 0)
    (hd'r : d' r = 0) (hd'w : d' w ≠ 0) : gElt Q r w ≠ 1 := by
  intro h
  apply ι_mul_ι_ne_algebraMap' (Q := Q) d d' hd hd'r hd'w 0
  rw [map_zero]
  have := congrArg (· - 1) h
  simpa only [gElt, add_sub_cancel_left, sub_self] using this

end Field

section Two

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

/-- The `x`-direction `e_x = ((0, (0, 0)), 1)`. -/
def exVec : Wp (m := m) 2 := ((0, (0, 0)), 1)

theorem exVec_radical (v : Wp (m := m) 2) : QuadraticMap.polar (Qp M 2) exVec v = 0 := by
  rw [polar_Qp, polar_bigQ, polar_qR]
  simp [exVec, two_eq_zero]

theorem Qp_exVec : Qp M 2 (exVec (m := m)) = 1 := by
  simp [Qp, exVec]

theorem Qp_apply (v : Wp (m := m) 2) :
    Qp M 2 v = -(v.2 ^ 2 - v.1.2.1 * v.1.2.2 + qR M (ZMod 2) v.1.1) := by
  rw [Qp, _root_.neg_apply, bigQ_apply]

/-- Radical vectors of the polar form of `Q_{𝔽_p}` have `y = z = 0` and `u ∈ ker(M + Mᵀ)`. -/
theorem radical_shape {p : ℕ} [Fact p.Prime] {v : Wp (m := m) p}
    (hv : ∀ w, QuadraticMap.polar (Qp M p) v w = 0) :
    v.1.2.1 = 0 ∧ v.1.2.2 = 0 ∧ (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v.1.1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have := hv ((0, (0, 1)), 0)
    rw [polar_Qp, polar_bigQ, polar_qR] at this
    simpa using this
  · have := hv ((0, (1, 0)), 0)
    rw [polar_Qp, polar_bigQ, polar_qR] at this
    simpa using this
  · funext i
    have := hv ((Pi.single i 1, (0, 0)), 0)
    rw [polar_Qp, polar_bigQ, polar_qR] at this
    simpa [single_dotProduct] using this

theorem det_map_two :
    ((M + Mᵀ).map (Int.castRingHom (ZMod 2))).det = (((M + Mᵀ).det : ℤ) : ZMod 2) := by
  have := (Int.castRingHom (ZMod 2)).map_det (M + Mᵀ)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]; rfl


theorem zmod_two_sq (c : ZMod 2) : c ^ 2 = c := ZMod.pow_card c

theorem dvd_iff_det_map_eq_zero :
    (2 : ℤ) ∣ (M + Mᵀ).det ↔ ((M + Mᵀ).map (Int.castRingHom (ZMod 2))).det = 0 := by
  rw [det_map_two, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

/-- The isotropic radical vector at `2`: `r = r_u + Q(r_u) e_x`. -/
noncomputable def rTwo (u : Fin m → ZMod 2) : Wp (m := m) 2 := rVec 2 u + Qp M 2 (rVec 2 u) • exVec

theorem rTwo_radical {u : Fin m → ZMod 2}
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod 2)) *ᵥ u = 0) (v : Wp (m := m) 2) :
    QuadraticMap.polar (Qp M 2) (rTwo M u) v = 0 := by
  rw [rTwo, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, rVec_radical M 2 hu,
    exVec_radical, smul_zero, add_zero]

theorem Qp_rTwo {u : Fin m → ZMod 2}
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod 2)) *ᵥ u = 0) : Qp M 2 (rTwo M u) = 0 := by
  rw [rTwo, QuadraticMap.map_add (Qp M 2), QuadraticMap.map_smul, Qp_exVec, rVec_radical M 2 hu,
    smul_eq_mul, mul_one, add_zero, ← sq, zmod_two_sq, ← two_mul, two_eq_zero, zero_mul]

theorem rTwo_fst (u : Fin m → ZMod 2) : (rTwo M u).1.1 = u := by
  simp [rTwo, rVec, exVec]

/-- **The correct statement at `p = 2`.** The polar radical of `Q_{𝔽_2}` always contains
`e_x` (on which `Q = 1`), and it contains a nonzero vector `r` with `Q(r) = 0` (the input of
the odd-`p` construction) if and only if `2 ∣ det(M + Mᵀ)`. -/
theorem isotropic_radical_iff :
    (∃ r : Wp (m := m) 2, r ≠ 0 ∧ (∀ v, QuadraticMap.polar (Qp M 2) r v = 0) ∧
      Qp M 2 r = 0) ↔ (2 : ℤ) ∣ (M + Mᵀ).det := by
  rw [dvd_iff_det_map_eq_zero]
  constructor
  · rintro ⟨r, hr0, hr, hQ⟩
    obtain ⟨hy, hz, hA⟩ := radical_shape M hr
    by_cases hu : r.1.1 = 0
    · exfalso
      rw [Qp_apply, hu, hy, hz, map_zero, mul_zero, sub_zero, add_zero, neg_eq_zero,
        pow_eq_zero_iff two_ne_zero] at hQ
      apply hr0
      ext <;> simp_all
    · exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨r.1.1, hu, hA⟩
  · intro hdet
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨rTwo M u, ?_, rTwo_radical M hu, Qp_rTwo M hu⟩
    intro h
    exact hu0 ((rTwo_fst M u).symm.trans (congrArg (fun v => v.1.1) h))

/-- When `det(M + Mᵀ)` is odd, the polar radical of `Q_{𝔽_2}` is exactly `{0, e_x}` and `Q`
is nonzero on it: `Q_{𝔽_2}` has a one-dimensional defect on which `Q` does not vanish. -/
theorem radical_of_odd (hodd : ¬ (2 : ℤ) ∣ (M + Mᵀ).det) (v : Wp (m := m) 2)
    (hv : ∀ w, QuadraticMap.polar (Qp M 2) v w = 0) : v = 0 ∨ v = exVec := by
  rw [dvd_iff_det_map_eq_zero] at hodd
  obtain ⟨hy, hz, hA⟩ := radical_shape M hv
  have hu : v.1.1 = 0 := Matrix.eq_zero_of_mulVec_eq_zero hodd hA
  have hx : v.2 = 0 ∨ v.2 = 1 := by
    generalize v.2 = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with hx | hx
  · left; ext <;> simp_all
  · right; ext <;> simp_all [exVec]

/-- **`thm:mcinroy-correction`, `p = 2`, case `2 ∣ det(M + Mᵀ)`**: the analogue of
`McInroySpinDegenerate.mcinroy_spin_unipotent`. -/
theorem mcinroy_two_unipotent (hdvd : (2 : ℤ) ∣ (M + Mᵀ).det) :
    ∃ r w : Wp (m := m) 2, r ≠ 0 ∧ (∀ v, QuadraticMap.polar (Qp M 2) r v = 0) ∧
      Qp M 2 r = 0 ∧
      gElt (Qp M 2) r w ∈ glgSpin (Qp M 2) ∧
      gElt (Qp M 2) r w ≠ 1 ∧
      (gElt (Qp M 2) r w - 1) * (gElt (Qp M 2) r w - 1) = 0 ∧
      (∀ v, gElt (Qp M 2) r w * ι (Qp M 2) v * reverse (gElt (Qp M 2) r w) =
        ι (Qp M 2) (v + QuadraticMap.polar (Qp M 2) w v • r)) ∧
      (∃ v, v + QuadraticMap.polar (Qp M 2) w v • r ≠ v) ∧
      gElt (Qp M 2) r w ∈ spinGroup (Qp M 2) := by
  obtain ⟨u, hu0, hu⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.2 ((dvd_iff_det_map_eq_zero M).1 hdvd)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  have hr := rTwo_radical M hu
  have h0 := Qp_rTwo M hu
  have hr0 : rTwo M u ≠ 0 := fun h =>
    hu0 ((rTwo_fst M u).symm.trans (congrArg (fun v => v.1.1) h))
  have hne := gElt_ne_one' (Q := Qp M 2) (r := rTwo M u) (w := wVec 2)
    (dU 2 (LinearMap.proj i)) (dY 2) (by simpa [dU, rTwo_fst] using hi)
    (by simp [dY, rTwo, rVec, exVec]) (by simp [dY, wVec])
  have hQw : Qp M 2 (wVec 2) = -1 := by simp [Qp, wVec]
  have hpol : QuadraticMap.polar (Qp M 2) (wVec 2) ((0, (0, 1)), 0) = 1 := by
    rw [polar_Qp, polar_bigQ, polar_qR]; simp [wVec]
  refine ⟨rTwo M u, wVec 2, hr0, hr, h0, gElt_mem_glgSpin hr h0 _, hne, ?_,
    gElt_conj hr h0 _, ⟨((0, (0, 1)), 0), ?_⟩, gElt_mem_spinGroup hr h0 ?_⟩
  · simp only [gElt, add_sub_cancel_left]; exact z_mul_z hr h0 _ _
  · rw [hpol, one_smul]; intro h
    exact hr0 (add_eq_left.1 h)
  · rw [hQw]; exact isUnit_one.neg

/-- **`thm:mcinroy-correction`, `p = 2`, case `2 ∣ det(M + Mᵀ)`, kernel**: there is
`g ∈ Spin_Q(𝔽_2)`, `g ≠ 1`, commuting with every vector. Since `μ₂(𝔽_2) = {1}`, the vector
representation of `Spin_Q(𝔽_2)` has kernel strictly larger than `μ₂(𝔽_2)`. -/
theorem mcinroy_two_kernel (hdvd : (2 : ℤ) ∣ (M + Mᵀ).det) :
    ∃ g ∈ glgSpin (Qp M 2), g ≠ 1 ∧ ∀ v, g * ι (Qp M 2) v = ι (Qp M 2) v * g := by
  obtain ⟨u, hu0, hu⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.2 ((dvd_iff_det_map_eq_zero M).1 hdvd)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  have hr := rTwo_radical M hu
  have h0 := Qp_rTwo M hu
  set c := Qp M 2 (rVec 2 u)
  let dX : Module.Dual (ZMod 2) (Wp (m := m) 2) := LinearMap.snd _ _ _
  let d' := dX - (c / u i) • dU 2 (LinearMap.proj i)
  have hne := gElt_ne_one' (Q := Qp M 2) (r := rTwo M u) (w := exVec)
    (dU 2 (LinearMap.proj i)) d' (by simpa [dU, rTwo_fst] using hi)
    (by simp [d', dX, dU, rTwo, rVec, exVec, c, div_mul_cancel₀ _ hi])
    (by simp [d', dX, dU, exVec])
  exact ⟨_, gElt_mem_glgSpin hr h0 _, hne,
    gElt_mul_ι_of_radical hr h0 (exVec_radical M)⟩

/-- For `m` odd (`n` even) the hypothesis `2 ∣ det(M + Mᵀ)` always holds: modulo `2`,
`M + Mᵀ ≡ M - Mᵀ`, which is skew of odd size. -/
theorem two_dvd_det_of_odd (hm : Odd m) : (2 : ℤ) ∣ (M + Mᵀ).det := by
  have hS : (M - Mᵀ).det = 0 := by
    have h1 : (M - Mᵀ)ᵀ = -(M - Mᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
    have h2 := congrArg Matrix.det h1
    rw [det_transpose, det_neg, Fintype.card_fin, hm.neg_one_pow] at h2
    linarith
  rw [dvd_iff_det_map_eq_zero]
  have hmap : (M + Mᵀ).map (Int.castRingHom (ZMod 2)) = (M - Mᵀ).map (Int.castRingHom (ZMod 2)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
      sub_eq_add_neg, Matrix.neg_apply, map_add, map_neg, ZMod.neg_eq_self_mod_two]
  rw [hmap]
  have := (Int.castRingHom (ZMod 2)).map_det (M - Mᵀ)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this, hS, map_zero]

/-- For diagonal `q = d_1 y_1^2 + ⋯ + d_m y_m^2` with `m ≥ 1` (the printed `d_i` case),
`2 ∣ det(M + Mᵀ)`, so `mcinroy_two_unipotent` and `mcinroy_two_kernel` apply at `p = 2`. -/
theorem two_dvd_det_diagonal (d : Fin m → ℤ) (hm : 0 < m) :
    (2 : ℤ) ∣ (Matrix.diagonal d + (Matrix.diagonal d)ᵀ).det := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_add, Matrix.det_diagonal]
  exact (Dvd.intro (d ⟨0, hm⟩) (two_mul _)).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

end Two


section Example

/-- `q(y₁, y₂) = y₁² + y₁ y₂ + y₂²`, with `M + Mᵀ = [[2,1],[1,2]]` of determinant `3`. -/
def Meis : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem det_Meis : (Meis + Meisᵀ).det = 3 := by
  rw [Matrix.det_fin_two]; simp [Meis]

theorem qR_Meis_apply (x : Fin 2 → ℝ) : qR Meis ℝ x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
  simp [qR, Matrix.toLinearMap₂'_apply', Meis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem qR_Meis_posDef : (qR Meis ℝ).PosDef := by
  intro x hx
  rw [qR_Meis_apply]
  have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases h with h | h
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **`p = 2` counterexample to the reading "polar-degenerate at `2` ⇒ defective".** For the
positive definite integral binary form `q = y₁² + y₁y₂ + y₂²` (`n - 1 = 2`), the prime `2`
divides `2 det(M + Mᵀ) = 6`, and `Q_{𝔽_2}` (rank `5`) is degenerate in the polar sense used by
`McInroyDegenerate`, but its polar radical is exactly `{0, e_x}` with `Q(e_x) = 1 ≠ 0`, so it
has no nonzero isotropic radical vector. -/
theorem mcinroy_two_counterexample :
    (qR Meis ℝ).PosDef ∧ (2 : ℤ) ∣ 2 * (Meis + Meisᵀ).det ∧
      (∃ v : Wp (m := 2) 2, v ≠ 0 ∧ ∀ w, QuadraticMap.polar (bigQ Meis (ZMod 2)) v w = 0) ∧
      (∀ v : Wp (m := 2) 2, (∀ w, QuadraticMap.polar (Qp Meis 2) v w = 0) →
        v = 0 ∨ v = exVec) ∧
      Qp Meis 2 exVec ≠ 0 ∧
      ¬ ∃ r : Wp (m := 2) 2, r ≠ 0 ∧ (∀ v, QuadraticMap.polar (Qp Meis 2) r v = 0) ∧
        Qp Meis 2 r = 0 := by
  have hodd : ¬ (2 : ℤ) ∣ (Meis + Meisᵀ).det := by rw [det_Meis]; decide
  refine ⟨qR_Meis_posDef, dvd_mul_right _ _, (bigQ_degenerate_iff Meis 2).2 (dvd_mul_right _ _),
    radical_of_odd Meis hodd, ?_, fun h => hodd ((isotropic_radical_iff Meis).1 h)⟩
  rw [Qp_exVec]; exact one_ne_zero

end Example

end CliffAuto.Representability.McInroyTwo

