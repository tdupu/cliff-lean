import CliffAuto.Domains.FundamentalDomain
import CliffAuto.Algorithms.TidyCusp
import CliffAuto.Algorithms.CopyContains
import CliffAuto.Algorithms.L5712

/-!
# `cor:tidy-cusp`: `T M_s` takes the copy of `D` across a facet on `H_s` back to `D`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`cor:tidy-cusp` (L5885-5889, proof L5891-5905), §`sec:tidy`, with `def:tidy` (L5819),
`def:ms-tidy` (L5841), `prop:cross-tidy-cusp` (L5854), `T:fundamental-domain` (L5123), the
tessellation graph (L5250-5253) and the notation `B_g` (L5704-5709).

Main declarations: `IsFacetOn`, `IsCopyAcross`, `Dbar` (local definitions of facets and copies
across facets) and `tidy_cusp` (the corollary). Auxiliary: `hemi_eq_bubble` (`H_s = B_{M_s}`, the
first sentence of the printed proof), `nval_Ms`, `nval_form`, `sphere_unique` (two hemispheres
sharing a nonempty relatively open piece coincide), `copy_not_inf`.

Reused: `Domains/FundamentalDomain.lean` (`domainD`, `gammaInfSet`, `closure_domainD`, `act_inf`,
`mk_up_mem_interior`, `piV`, `mk`), `Algorithms/TidyCusp.lean` (`Tidy`, `Tidy.Ms`, `Tidy.Ms_eq`,
`Tidy.hemi`, `normSq`), `Algorithms/L5750.lean` (`act`, `act_spec`, `act_comp`, `act_inv`,
`nval_mul_eq_one`, `bubble`, `isSL2O_mul`, `isSL2O_adj`), `Algorithms/L5712.lean`
(`nval_eq_center`, `center`), `Algorithms/CopyContains.lean` (`nval_adj_le_one`,
`adj_one_zero`, `adj_one_zero_ne`), `Domains/BubbleDomain.lean`
(`characterization_of_bubble_domain`, `mem_bubble_iff_core`, `row_of_sl2`).

## Conventions

* As in `Domains/FundamentalDomain.lean`: `ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `Γ = PSL_2(O)`
  is represented by `SL_2(O)` (`IsSL2O`), `γ(x) = act γ x`, `Γ_∞ = gammaInfSet O`,
  `D = domainD O F = {x ∈ B° : π(x) ∈ F}`, and `D̄ = Dbar O F` is its closure in `ℋ^{n+1}`.
* A tidy cusp is `T : Tidy p` (`Algorithms/TidyCusp.lean`): `s = λ/μ`, `M_s = T.Ms` and
  `H_s = hemi s (1/|μ|)`.
* A facet: the manuscript defines facets for convex polyhedra (L5250). "Part of `H_s` is a facet
  `Fa` of the boundary of `D`" is `IsFacetOn D̄ H_s Fa`: `Fa = D̄ ∩ H_s` and `Fa` contains a
  nonempty relatively open subset `U ∩ H_s` of `H_s`.
* The copy `D_{Fa}` of `D` across `Fa` is `γ D` for any `γ ∈ SL_2(O)` with `D̄ ∩ γ D̄ = Fa`
  (`IsCopyAcross`; adjacency in the tessellation graph, L5253: the closed tiles meet in the
  facet). The theorem is proved for every such `γ`.
* "`T M_s` takes `D_{Fa}` to `D`" is the set equality `T(M_s(γ D)) = D`.

## Divergences

* Added hypothesis `hMs : M_s ∈ SL_2(O)`. `Tidy` (from `TidyCusp.lean`) allows real `λ`, `μ`,
  `c`; the tex's integrality (`λ ∈ Vec(O)`, `μ, c ∈ ℤ`) is what puts `M_s` in `SL_2(O)`
  (`rem:need-integers-for-sl2`), and that consequence is assumed directly.
* `F` is an arbitrary subset of `V_n`: that `F` is an open fundamental domain for `Γ_∞` and a
  polytope interior is not used (stronger statement). `O` is a Clifford-stable discrete subring,
  the standing hypotheses of `characterization_of_bubble_domain`.
* `T` is explicit: `T = (M_s γ)^{-1} = Adj(M_s γ)`.
* Proof route. The printed proof uses the second lemma of the section (L5750; `lem:side-pairing` in revision 02) and a local
  argument near the facet `F^∨ = T M_s(F)` (the claim that `F^∨` is a facet of `D` is not part of
  the statement and is not formalized). Here instead: (1) `γ ∉ Γ_∞`, since for `γ ∈ Γ_∞` the
  set `D̄ ∩ γ D̄` is closed under moving up, while `H_s` is not (`copy_not_inf`); (2) on the open
  piece `U ∩ H_s ⊆ Fa`, `|c'x + d'| = 1` for the bottom row of `γ^{-1}`, because `x ∈ D̄ ⊆ B`
  gives `≥ 1` and `x ∈ γ D̄` gives `≤ 1`; (3) so the hemispheres `B_{γ^{-1}}` and `H_s = B_{M_s}`
  share an open piece and coincide, with `|c'x + d'| = |μx - λ|` on `ℋ^{n+1}`
  (`sphere_unique`); (4) hence `M_s γ` preserves the height of a point of `D ⊆ B°`, which by the
  strict part of `T:characterization-of-bubble-domain` forces `M_s γ ∈ Γ_∞`. The tidiness of `s`
  enters only through the explicit `M_s` and `H_s = B_{M_s}`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Algorithms.L5750
open CliffAuto.Domains.FundamentalDomain

noncomputable section

namespace CliffAuto.Algorithms.TidyCor

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)
local notation "Nrm" => CliffAuto.Algorithms.TidyCusp.normSq

/-! ### Euclidean coordinates -/

/-- The Hermitian norm of a Clifford vector is its Euclidean norm. -/
theorem hnormSq_vec (y : E p) : normSq (ι := Fin p) (vec p y) = Nrm y := by
  have h := nrd_vec_E y
  exact algebraMap_inj' ((nrd_eq_normSq ⟨_, h⟩).symm.trans h)

/-- `|x - s|² = |π(x) - s|² + x_n²` for `x ∈ V_{n+1}`, `s ∈ V_n`. -/
theorem nrm_sub_stepE (x : E (p + 1)) (s : E p) :
    Nrm (x - stepE p s) = Nrm (piV x - s) + ht x ^ 2 := by
  simp only [CliffAuto.Algorithms.TidyCusp.normSq, Q_apply, piV, ht, stepE,
    LinearMap.prodMap_apply, LinearMap.id_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Fin.sum_univ_castSucc, snocL_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  ring

theorem nrm_eq_zero {w : E p} (h : Nrm w = 0) : w = 0 := by
  simp only [CliffAuto.Algorithms.TidyCusp.normSq, Q_apply] at h
  have h1 : 0 ≤ ∑ i, w.2 i * w.2 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h0 : w.1 = 0 := by nlinarith [sq_nonneg w.1]
  have h2 : ∑ i, w.2 i * w.2 i = 0 := by nlinarith [sq_nonneg w.1]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (w.2 i)).1 h2
  refine Prod.ext h0 (funext fun i => ?_)
  exact mul_self_eq_zero.1 (h3 i (Finset.mem_univ _))

/-- The difference of two squared distances is affine: moving `u` by `ε (a₁ - a₂)` changes
`|u - a₂|² - |u - a₁|²` by `2ε |a₁ - a₂|²`. -/
theorem nrm_diff_shift (u a₁ a₂ : E p) (ε : ℝ) :
    (Nrm (u + ε • (a₁ - a₂) - a₂) - Nrm (u + ε • (a₁ - a₂) - a₁)) -
      (Nrm (u - a₂) - Nrm (u - a₁)) = 2 * ε * Nrm (a₁ - a₂) := by
  simp only [CliffAuto.Algorithms.TidyCusp.normSq, Q_apply, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hs : (∑ x, (u.2 x + ε * (a₁.2 x - a₂.2 x) - a₂.2 x) * (u.2 x + ε * (a₁.2 x - a₂.2 x) - a₂.2 x) -
      ∑ x, (u.2 x + ε * (a₁.2 x - a₂.2 x) - a₁.2 x) * (u.2 x + ε * (a₁.2 x - a₂.2 x) - a₁.2 x)) -
      (∑ x, (u.2 x - a₂.2 x) * (u.2 x - a₂.2 x) - ∑ x, (u.2 x - a₁.2 x) * (u.2 x - a₁.2 x)) =
      2 * ε * ∑ x, (a₁.2 x - a₂.2 x) * (a₁.2 x - a₂.2 x) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linear_combination hs

/-! ### `H_s = B_{M_s}` and the shape of `|cx + d|²` -/

open CliffAuto.Algorithms.TidyCusp in
/-- `|μx - λ|² = μ² (|π(x) - s|² + x_n²)`, for the bottom row `(μ, -λ)` of `M_s`. -/
theorem nval_Ms (T : Tidy p) (x : E (p + 1)) :
    Nval (T.Ms 1 0) (T.Ms 1 1) x = T.μ ^ 2 * (Nrm (piV x - T.s) + ht x ^ 2) := by
  have e : algebraMap ℝ (C p) T.μ * zpart x + -vec p T.lam = vec p (T.μ • (piV x - T.s)) := by
    rw [zpart_eq, ← Algebra.smul_def, Tidy.s, smul_sub, smul_smul, mul_inv_cancel₀ T.hμ, one_smul,
      map_sub, map_smul, sub_eq_add_neg]
  rw [Tidy.Ms_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h1 : normSq (ι := Fin p) (algebraMap ℝ (C p) T.μ) = T.μ ^ 2 :=
    normSq_algebraMap (ι := Fin p) _
  rw [Nval, e, hnormSq_vec, CliffAuto.Algorithms.TidyCusp.normSq_smul, h1]
  ring

open CliffAuto.Algorithms.TidyCusp in
/-- The hemisphere `H_s` (centre `s`, radius `1/|μ|`) is `B_{M_s}` (proof of `cor:tidy-cusp`). -/
theorem hemi_eq_bubble (T : Tidy p) : Tidy.hemi T.s (|T.μ|⁻¹) = bubble T.Ms := by
  have hμ2 : 0 < T.μ ^ 2 := by have := T.hμ; positivity
  ext x
  simp only [Tidy.hemi, Tidy.Hyp, bubble, Set.mem_ofPred_eq, nval_Ms, inv_pow, sq_abs]
  rw [nrm_sub_stepE]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h; rw [h, mul_inv_cancel₀ hμ2.ne']
  · intro h; exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)

/-- For `c ≠ 0`, `|cx + d|² = A (|π(x) - a|² + x_n²)` with `A = |c|² > 0` and `a ∈ V_n` the
centre of `B_g`. -/
theorem nval_form {g : M₂} (hg : IsSL2 (Q p) g) (hc : g 1 0 ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ a : E p, ∀ x : E (p + 1),
      Nval (g 1 0) (g 1 1) x = A * (Nrm (piV x - a) + ht x ^ 2) := by
  have hcu := CliffAuto.Algorithms.L5712.isUnit_of_inMon (hg.mon 1 0) hc
  have hV := (Vec (Q p)).neg_mem (CliffAuto.Mobius.Isometries.cinv_d_mem (isSL2_glg hg) hcu)
  obtain ⟨r0, w0, hrw⟩ := (mem_Vec_iff (Q p) _).1 hV
  have ha : CliffAuto.Algorithms.L5712.center g = vec p (r0, w0) := by
    rw [vec_apply]; exact hrw
  refine ⟨_, normSq_pos (ι := Fin p) hc, (r0, w0), fun x => ?_⟩
  rw [CliffAuto.Algorithms.L5712.nval_eq_center hg hc x, ha]
  congr 1
  show Real.sqrt (normSq (ι := Fin p) (zpart x - vec p (r0, w0)) + ht x ^ 2) ^ 2 = _
  have h0 : 0 ≤ normSq (ι := Fin p) (zpart x - vec p (r0, w0)) + ht x ^ 2 :=
    add_nonneg (normSq_nonneg (ι := Fin p) _) (sq_nonneg _)
  rw [Real.sq_sqrt h0, zpart_eq, ← map_sub, hnormSq_vec]

/-! ### Two hemispheres sharing an open piece coincide -/

theorem continuous_nrm : Continuous (Nrm : E p → ℝ) := by
  show Continuous fun y : E p => y.1 ^ 2 + Q p y.2
  simp only [Q_apply]
  fun_prop

/-- If the hemisphere `{A (|π(x) - a₁|² + x_n²) = 1}` and the hemisphere
`{B (|π(x) - a₂|² + x_n²) = 1}` share a nonempty relatively open piece, they are the same:
`A = B` and `a₁ = a₂`. -/
theorem sphere_unique {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {a₁ a₂ : E p} {U : Set (E (p + 1))}
    (hU : IsOpen U) {P : E (p + 1)} (hPU : P ∈ U) (hP : 0 < ht P)
    (hP1 : A * (Nrm (piV P - a₁) + ht P ^ 2) = 1)
    (H : ∀ x ∈ U, 0 < ht x → A * (Nrm (piV x - a₁) + ht x ^ 2) = 1 →
      B * (Nrm (piV x - a₂) + ht x ^ 2) = 1) : A = B ∧ a₁ = a₂ := by
  set φ : E p → E (p + 1) := fun u => mk u (Real.sqrt (A⁻¹ - Nrm (u - a₁))) with hφdef
  have hφ : Continuous φ := by
    show Continuous fun u => stepE p u +
      Real.sqrt (A⁻¹ - Nrm (u - a₁)) • CliffAuto.Mobius.Isometries.eN p
    exact (stepE p).continuous_of_finiteDimensional.add
      ((Real.continuous_sqrt.comp (continuous_const.sub
        (continuous_nrm.comp (continuous_id.sub continuous_const)))).smul continuous_const)
  set u0 := piV P
  have hu0 : A⁻¹ - Nrm (u0 - a₁) = ht P ^ 2 := by
    have h' : (Nrm (u0 - a₁) + ht P ^ 2) * A = 1 := by rw [mul_comm]; exact hP1
    have := eq_inv_of_mul_eq_one_left h'
    linarith
  have hφ0 : φ u0 = P := by
    simp only [hφdef, hu0, Real.sqrt_sq hP.le, u0, mk_piV_ht]
  set V := {u : E p | 0 < A⁻¹ - Nrm (u - a₁)} ∩ φ ⁻¹' U
  have hVo : IsOpen V := (isOpen_lt continuous_const (continuous_const.sub
    (continuous_nrm.comp (continuous_id.sub continuous_const)))).inter (hU.preimage hφ)
  have hu0V : u0 ∈ V := ⟨by show 0 < A⁻¹ - Nrm (u0 - a₁); rw [hu0]; positivity,
    by show φ u0 ∈ U; rw [hφ0]; exact hPU⟩
  have hV : ∀ u ∈ V, B * (Nrm (u - a₂) + (A⁻¹ - Nrm (u - a₁))) = 1 := by
    rintro u ⟨h1, h2⟩
    have h1' : 0 < A⁻¹ - Nrm (u - a₁) := h1
    have hht : ht (φ u) = Real.sqrt (A⁻¹ - Nrm (u - a₁)) := ht_mk _ _
    have hsq : ht (φ u) ^ 2 = A⁻¹ - Nrm (u - a₁) := by rw [hht, Real.sq_sqrt h1'.le]
    have hpi : piV (φ u) = u := piV_mk _ _
    have := H (φ u) h2 (by rw [hht]; exact Real.sqrt_pos.2 h1') (by
      rw [hpi, hsq, add_sub_cancel, mul_inv_cancel₀ hA.ne'])
    rwa [hpi, hsq] at this
  -- move along `a₁ - a₂`
  set ψ : ℝ → E p := fun ε => u0 + ε • (a₁ - a₂)
  have hψ : Continuous ψ := continuous_const.add (continuous_id.smul continuous_const)
  have hψ0 : ψ 0 = u0 := by simp [ψ]
  have hpre : ψ ⁻¹' V ∈ nhds (0 : ℝ) :=
    hψ.continuousAt.preimage_mem_nhds (by rw [hψ0]; exact hVo.mem_nhds hu0V)
  obtain ⟨ε0, hε0, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem : ε0 / 2 ∈ Metric.ball (0 : ℝ) ε0 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε0)]; linarith
  have e1 := hV _ (hball hmem)
  have e0 := hV u0 hu0V
  have hd := nrm_diff_shift u0 a₁ a₂ (ε0 / 2)
  have hk : Nrm (u0 + (ε0 / 2) • (a₁ - a₂) - a₂) - Nrm (u0 + (ε0 / 2) • (a₁ - a₂) - a₁) =
      Nrm (u0 - a₂) - Nrm (u0 - a₁) := by
    have : B * ((Nrm (u0 + (ε0 / 2) • (a₁ - a₂) - a₂) -
        Nrm (u0 + (ε0 / 2) • (a₁ - a₂) - a₁)) - (Nrm (u0 - a₂) - Nrm (u0 - a₁))) = 0 := by
      simp only [ψ] at e1; linarith
    have := (mul_eq_zero.1 this).resolve_left hB.ne'
    linarith
  have hw : Nrm (a₁ - a₂) = 0 := by
    have : 2 * (ε0 / 2) * Nrm (a₁ - a₂) = 0 := by linarith
    have h2 : 2 * (ε0 / 2) ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_left h2
  have ha : a₁ = a₂ := sub_eq_zero.1 (nrm_eq_zero hw)
  subst ha
  refine ⟨?_, rfl⟩
  rw [add_sub_cancel] at e0
  field_simp at e0
  linarith

/-! ### Facets and copies across facets -/

/-- `D̄`, the closure of `D = domainD O F` in `ℋ^{n+1}`. -/
def Dbar (O : Subring (C p)) (F : Set (E p)) : Set (E (p + 1)) :=
  closure (domainD O F) ∩ {x | 0 < ht x}

/-- "Part of the hyperplane `H` is a facet `Fa` of the boundary of `S`": `Fa = S ∩ H`, and `Fa`
contains a nonempty relatively open subset of `H` (it is `n`-dimensional). -/
def IsFacetOn (S H Fa : Set (E (p + 1))) : Prop :=
  Fa = S ∩ H ∧ ∃ U : Set (E (p + 1)), IsOpen U ∧ (U ∩ H).Nonempty ∧ U ∩ H ⊆ S

/-- `γ D` is the copy `D_{Fa}` of `D` across the facet `Fa`: `γ ∈ Γ` and the closed tiles `D̄`
and `γ D̄` meet exactly in `Fa` (adjacency in the tessellation graph, L5253). -/
def IsCopyAcross (O : Subring (C p)) (F : Set (E p)) (Fa : Set (E (p + 1))) (γ : M₂) : Prop :=
  IsSL2O (Q p) O γ ∧ Dbar O F ∩ act γ '' Dbar O F = Fa

theorem Dbar_eq {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (F : Set (E p)) : Dbar O F = bubbleDomain O ∩ piV ⁻¹' closure F :=
  closure_domainD hO hdisc F

theorem up_mem_Dbar {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} {x : E (p + 1)} (hx : x ∈ Dbar O F) {t : ℝ} (ht0 : 0 < t) :
    mk (piV x) (ht x + t) ∈ Dbar O F := by
  rw [Dbar_eq hO hdisc] at hx ⊢
  exact ⟨interior_subset (mk_up_mem_interior hO hdisc hx.1 ht0),
    by rw [Set.mem_preimage, piV_mk]; exact hx.2⟩

/-- The copy across a facet on `B_{M_s}` is not a `Γ_∞`-translate: `γ ∉ Γ_∞`. -/
theorem copy_not_inf {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (T : CliffAuto.Algorithms.TidyCusp.Tidy p) {Fa : Set (E (p + 1))}
    (hFa : IsFacetOn (Dbar O F) (bubble T.Ms) Fa) {γ : M₂} (hγ : IsCopyAcross O F Fa γ) :
    γ 1 0 ≠ 0 := by
  intro hc0
  obtain ⟨hFeq, U, -, ⟨P, hPU, hPH⟩, hUsub⟩ := hFa
  have hPF : P ∈ Fa := hFeq ▸ ⟨hUsub ⟨hPU, hPH⟩, hPH⟩
  rw [← hγ.2] at hPF
  obtain ⟨hPD, z, hzD, hzP⟩ := hPF
  have hz := act_inf hO hdisc hγ.1 hc0 hzD.2
  rw [hzP] at hz
  have hz' := act_inf hO hdisc hγ.1 hc0 (up_mem_Dbar hO hdisc hzD one_pos).2
  rw [piV_mk, ht_mk] at hz'
  have hpi : piV P = bact γ (piV z) := by rw [hz, piV_mk]
  have hht : ht P = ht z := by rw [hz, ht_mk]
  have hP'F : mk (piV P) (ht P + 1) ∈ Fa := by
    rw [← hγ.2]
    refine ⟨up_mem_Dbar hO hdisc hPD one_pos, _, up_mem_Dbar hO hdisc hzD one_pos, ?_⟩
    rw [hz', hpi, hht]
  have h1 := (hFeq ▸ hP'F).2.2
  have h0 := hPH.2
  rw [CliffAuto.Algorithms.TidyCor.nval_Ms, piV_mk, ht_mk] at h1
  rw [CliffAuto.Algorithms.TidyCor.nval_Ms] at h0
  have hμ2 : 0 < T.μ ^ 2 := by have := T.hμ; positivity
  have hp := hPH.1
  nlinarith

open CliffAuto.Algorithms.TidyCusp in
/-- **`cor:tidy-cusp`** (auto tex `cliff-revised-revision-01-auto.tex`, label `cor:tidy-cusp`,
line 5885, §`sec:tidy` "Generators of `SL_2(O)` (algorithms)"):

> Suppose that `s` is a tidy cusp such that part of `H_s` is a facet `F` of the boundary of the
> fundamental domain `D`. Then there is `T ∈ Γ_∞` such that the matrix `T M_s` takes the copy
> `D_F` of `D` across `F` to `D`.

Formalized: `D = domainD O F` (`T:fundamental-domain`), `H_s = hemi T.s |μ|⁻¹`, the facet `Fa`
satisfies `IsFacetOn D̄ H_s Fa`, the copy is `D_{Fa} = γ D` with `IsCopyAcross O F Fa γ`, and the
conclusion is `T M_s (γ D) = D` with `T ∈ gammaInfSet O`. See the module docstring for the
divergences (notably the added hypothesis `M_s ∈ SL_2(O)`). -/
theorem tidy_cusp {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (F : Set (E p)) (T : Tidy p) (hMs : IsSL2O (Q p) O T.Ms) {Fa : Set (E (p + 1))}
    (hFa : IsFacetOn (Dbar O F) (Tidy.hemi T.s (|T.μ|⁻¹)) Fa) {γ : M₂}
    (hγ : IsCopyAcross O F Fa γ) :
    ∃ T' ∈ gammaInfSet O,
      (fun x => act T' (act T.Ms x)) '' (act γ '' domainD O F) = domainD O F := by
  rw [hemi_eq_bubble] at hFa
  have hc := copy_not_inf hO hdisc T hFa hγ
  obtain ⟨hFeq, U, hU, ⟨P, hPU, hPH⟩, hUsub⟩ := hFa
  set γ' := cliffordAdj (Q p) γ
  have hγ' : IsSL2O (Q p) O γ' := isSL2O_adj hO hγ.1
  have hc' : γ' 1 0 ≠ 0 := CliffAuto.Algorithms.CopyContains.adj_one_zero_ne hc
  obtain ⟨A', hA', a', hform⟩ := nval_form hγ'.1 hc'
  have hμ2 : 0 < T.μ ^ 2 := by have := T.hμ; positivity
  -- on the facet, `|c'x + d'| = 1`
  have hsph : ∀ x ∈ U, 0 < ht x → T.μ ^ 2 * (Nrm (piV x - T.s) + ht x ^ 2) = 1 →
      A' * (Nrm (piV x - a') + ht x ^ 2) = 1 := by
    intro x hxU hx h1
    have hxH : x ∈ bubble T.Ms := ⟨hx, by rw [nval_Ms]; exact h1⟩
    have hxF : x ∈ Fa := hFeq ▸ ⟨hUsub ⟨hxU, hxH⟩, hxH⟩
    rw [← hγ.2] at hxF
    obtain ⟨hxD, z, hzD, rfl⟩ := hxF
    have hxB : act γ z ∈ bubbleDomain O := by rw [Dbar_eq hO hdisc] at hxD; exact hxD.1
    have hzB : z ∈ bubbleDomain O := by rw [Dbar_eq hO hdisc] at hzD; exact hzD.1
    have hge : 1 ≤ Nval (γ' 1 0) (γ' 1 1) (act γ z) :=
      (mem_bubble_iff_core hO hdisc hxB.1).1 hxB _ _ (row_of_sl2 hγ')
    have hle := CliffAuto.Algorithms.CopyContains.nval_adj_le_one hO hdisc hγ.1 hzB
    rw [← hform]; linarith
  obtain ⟨hAeq, haeq⟩ := sphere_unique hμ2 hA' hU hPU hPH.1 (by rw [← nval_Ms]; exact hPH.2) hsph
  have hfg : ∀ x, Nval (γ' 1 0) (γ' 1 1) x = Nval (T.Ms 1 0) (T.Ms 1 1) x := by
    intro x; rw [hform, nval_Ms, ← hAeq, ← haeq]
  -- `h = M_s γ ∈ Γ_∞`
  have hPD : P ∈ closure (domainD O F) := (hUsub ⟨hPU, hPH⟩).1
  obtain ⟨z0, hz0⟩ := closure_nonempty_iff.1 ⟨P, hPD⟩
  have hz0pos : 0 < ht z0 := (domainD_subset hz0).1
  have hh := isSL2O_mul hMs hγ.1
  have e1 := nval_mul_eq_one hγ.1.1 hγ'.1 (adj_mul_one hγ.1.1) hz0pos
  rw [hfg] at e1
  obtain ⟨-, hy1, -, hypos⟩ := act_spec hγ.1.1 hz0pos
  obtain ⟨-, hy2, -, -⟩ := act_spec hMs.1 hypos
  have hheight : ht (act (T.Ms * γ) z0) = ht z0 := by
    rw [← act_comp hMs.1 hγ.1.1 hz0pos, hy2, hy1, ← mul_assoc, ← mul_inv, e1, inv_one, one_mul]
  have hinf : CliffAuto.Cusps.moeb (Q p) (T.Ms * γ) none = none := by
    by_contra hne
    have := ((characterization_of_bubble_domain hO hdisc z0 hz0pos).2).1 hz0.1 _ hh hne _
      (act_spec hh.1 hz0pos).1
    linarith
  have hc0 : (T.Ms * γ) 1 0 = 0 := (CliffAuto.Domains.moeb_none_iff (q := Q p) _).1 hinf
  set h := T.Ms * γ
  have hT' : IsSL2O (Q p) O (cliffordAdj (Q p) h) := isSL2O_adj hO hh
  refine ⟨cliffordAdj (Q p) h, ⟨hT', (CliffAuto.Domains.moeb_none_iff (q := Q p) _).2 (by
    rw [CliffAuto.Algorithms.CopyContains.adj_one_zero, hc0, map_zero, neg_zero])⟩, ?_⟩
  have key : ∀ z, 0 < ht z → act (cliffordAdj (Q p) h) (act T.Ms (act γ z)) = z := by
    intro z hz
    rw [act_comp hMs.1 hγ.1.1 hz, act_inv hT'.1 hh.1 (adj_mul_one hh.1) hz]
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    show act (cliffordAdj (Q p) h) (act T.Ms (act γ z)) ∈ _
    rw [key z (domainD_subset hz).1]; exact hz
  · intro hy
    exact ⟨act γ y, ⟨y, hy, rfl⟩, key y (domainD_subset hy).1⟩

end CliffAuto.Algorithms.TidyCor
