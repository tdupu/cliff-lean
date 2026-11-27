import CliffAuto.Mobius.IsometriesSpecial

/-!
# `thm:isometries-and-mobius`, item 2 on `S^n = V_n ∪ {∞}`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item `item:factorization-in-gm` (line 3903):

> Every element of `GM(n)` is a composition of translations, inversions, dilatations, special
> orthogonal transformations, and the reflection `x ↦ -x`.

with the list of basic maps from the remark after the proof: translations `x ↦ x + μ`
(`μ ∈ V_n`), the inversion `x ↦ -x^{-1}`, dilatations `x ↦ λ² x` (`λ > 0`), rotations
`x ↦ a x (a')^{-1}` (`a ∈ C_n^×`), and the reflection `x ↦ -x`.

`Isometries.item2` proves the factorization as an identity of formulas on
`D_n = {x ∈ V_n : cx + d ∈ C_n^×}`, with the basic maps written as maps `C_n → C_n`
(`Ring.inverse`, so the inversion sends `0 ↦ 0`), and `IsometriesSpecial` proves that the
rotations are special orthogonal. This file proves the statement on `S^n` itself: the
homeomorphism `g_n : S^n → S^n` of an element of `GM(n)` is EQUAL to a composite of
homeomorphisms of `S^n`, each a basic map (`item2_sphere`).

## Model of `S^n`

As in `def:moebius` (`Inverses.IsMoebiusMatrix`), `S^n = OnePoint (E p)` (`p = n - 1`), with
`V_n` parametrised by `E p = ℝ × ℝ^p` via `vec`. The basic maps on `S^n` (`IsBasicS`):

* translation by `μ` (`vec μ ∈ V_n`), dilatation by `λ²`, reflection `x ↦ -x`, and the rotation
  `T` of `a ∈ C_n^×` (with `vec (T x) = a x (a')^{-1}`, `|T x| = |x|`, `det T = 1`) act on
  `V_n` by these formulas and fix `∞` (`OnePoint.map`);
* the inversion `invS` sends `0 ↦ ∞`, `∞ ↦ 0`, and `x ↦ invE x` for `x ≠ 0`, where
  `vec (invE x) = -(vec x)^{-1}` (`vec_invE`).

Every basic map is shown to be a homeomorphism of `S^n` (for the inversion: `continuous_invS`,
`invS_invS`).

## Method

Both `g_n` and the composite are continuous maps into the Hausdorff space `S^n`, and they agree
on `D_n ⊂ V_n ⊂ S^n` (the algebra of `Isometries.item2`, redone so that the inversion is applied
only at points `x + c^{-1}d ≠ 0`). `D_n` is `V_n` minus at most the one pole `-c^{-1}d`
(`Isometries.map_data`), so it is dense in `S^n` (`dense_D`), and the two maps are equal
(`Continuous.ext_on`).

## Divergences

* The statement is about the homeomorphism `g_n` of `S^n` only (the case `m = n` of
  `def:moebius`); the maps `g_m` for `m > n` are not considered.
* `item2_sphere_of_gl2` is stronger than printed: it applies to any homeomorphism of `S^n` that
  agrees with `x ↦ (ax+b)(cx+d)^{-1}` on `D_n` for some `g ∈ GL₂(C_n)`.
* The factorization is the classical one (as in `Isometries.item2`), not quoted from
  `[Waterman1993, Lemma 10]`.

No counterexample: the printed statement holds as stated.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code, NIGHT-QUEUE item 51) on 2026-11-15, working for Taylor Dupuy. All Lean statements
and proofs are AI-generated; the algebraic identities in `item2_sphere_of_gl2` are copied from
`Isometries.item2`. The proofs are checked by the Lean kernel; the fidelity of the statements to
the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.IsometriesSphere

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Mobius.IsometriesSO CliffAuto.Mobius.IsometriesSpecial
open Filter Topology OnePoint

variable {p : ℕ}

/-- `S^n = V_n ∪ {∞}`, in the coordinates `E p` of `V_n`. -/
abbrev S (p : ℕ) : Type := OnePoint (E p)

/-! ### The Euclidean norm of `V_n` -/

/-- The coordinate isomorphism `E p ≃ ℝ^{p+1}` as a continuous linear equivalence. -/
def eL (p : ℕ) : E p ≃L[ℝ] EuclideanSpace ℝ (Fin (p + 1)) := (toEuclid p).toContinuousLinearEquiv

/-- The Euclidean norm `|x|` of `x ∈ V_n`. -/
def nu (x : E p) : ℝ := ‖eL p x‖

theorem nu_sq (x : E p) : nu x ^ 2 = x.1 ^ 2 + Q p x.2 := norm_toEuclid_sq x

theorem continuous_nu : Continuous (nu (p := p)) := continuous_norm.comp (eL p).continuous

theorem nu_zero : nu (0 : E p) = 0 := by simp [nu]

theorem nu_pos {x : E p} (hx : x ≠ 0) : 0 < nu x :=
  norm_pos_iff.2 ((eL p).map_ne_zero_iff.2 hx)

theorem nu_smul (r : ℝ) (x : E p) : nu (r • x) = |r| * nu x := by
  simp [nu, norm_smul]

theorem nu_neg_fst (x : E p) : nu ((-x.1, x.2) : E p) = nu x := by
  have h : nu ((-x.1, x.2) : E p) ^ 2 = nu x ^ 2 := by rw [nu_sq, nu_sq, neg_sq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem tendsto_cocompact_of_nu {α : Type*} {l : Filter α} {f : α → E p}
    (h : Tendsto (fun z => nu (f z)) l atTop) : Tendsto f l (cocompact (E p)) := by
  have h1 : Tendsto (fun z => eL p (f z)) l (cocompact _) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 h
  have h2 : Tendsto (eL p).symm.toHomeomorph (cocompact _) (cocompact (E p)) :=
    (eL p).symm.toHomeomorph.map_cocompact.le
  simpa [Function.comp_def] using h2.comp h1

theorem tendsto_nu_cocompact : Tendsto (nu (p := p)) (cocompact (E p)) atTop :=
  tendsto_norm_cocompact_atTop.comp (eL p).toHomeomorph.map_cocompact.le

theorem tendsto_zero_of_nu {α : Type*} {l : Filter α} {f : α → E p}
    (h : Tendsto (fun z => nu (f z)) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h1 : Tendsto (fun z => eL p (f z)) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 h
  have h2 : Tendsto (eL p).symm (𝓝 0) (𝓝 0) := by
    have := (eL p).symm.continuous.tendsto 0
    rwa [map_zero] at this
  simpa [Function.comp_def] using h2.comp h1

/-! ### The inversion `x ↦ -x^{-1}` of `S^n` -/

/-- `-x^{-1}` for `x ∈ V_n ∖ {0}`, in coordinates: `(-x₀, x') / |x|²`. -/
def invE (x : E p) : E p := (nu x ^ 2)⁻¹ • ((-x.1, x.2) : E p)

theorem nu_invE (x : E p) : nu (invE x) = (nu x)⁻¹ := by
  rw [invE, nu_smul, nu_neg_fst, abs_of_nonneg (by positivity)]
  rcases eq_or_ne (nu x) 0 with h | h
  · simp [h]
  · rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem invE_ne_zero {x : E p} (hx : x ≠ 0) : invE x ≠ 0 := by
  intro h
  have := nu_invE x
  rw [h, nu_zero] at this
  exact (inv_ne_zero (nu_pos hx).ne') this.symm

theorem invE_invE {x : E p} (hx : x ≠ 0) : invE (invE x) = x := by
  have h : nu x ≠ 0 := (nu_pos hx).ne'
  have e : ((-(invE x).1, (invE x).2) : E p) = (nu x ^ 2)⁻¹ • x := by
    refine Prod.ext ?_ ?_ <;> simp [invE]
  rw [invE, nu_invE, e, smul_smul]
  rw [show ((nu x)⁻¹ ^ 2)⁻¹ * (nu x ^ 2)⁻¹ = 1 by field_simp, one_smul]

/-- `x x̄ = |x|²` in the form `vec x · vec (-x₀, x') = -|x|²`. -/
theorem vec_neg_fst_mul (x : E p) :
    vec p x * vec p ((-x.1, x.2) : E p) = -algebraMap ℝ (C p) (x.1 ^ 2 + Q p x.2) := by
  obtain ⟨r, w⟩ := x
  have h1 : clfι (Q p) w * clfι (Q p) w = (-(Q p w)) • (1 : C p) := by
    rw [clfι_sq, Algebra.algebraMap_eq_smul_one, neg_smul]
  simp only [vec_apply, Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h1]
  module

/-- `vec (invE x) = -(vec x)^{-1}`: `invE` is the inversion `x ↦ -x^{-1}` of `V_n ∖ {0}`. -/
theorem vec_invE {x : E p} (hx : x ≠ 0) : vec p (invE x) = -Ring.inverse (vec p x) := by
  have hn : nu x ^ 2 ≠ 0 := pow_ne_zero 2 (nu_pos hx).ne'
  have h : vec p x * (-vec p (invE x)) = 1 := by
    rw [invE, _root_.map_smul, mul_neg, mul_smul_comm, vec_neg_fst_mul, ← nu_sq, smul_neg, neg_neg,
      Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  rw [inverse_eq_of_mul_eq_one h, neg_neg]

/-- The inversion of `S^n`: `0 ↦ ∞`, `∞ ↦ 0`, `x ↦ -x^{-1}` otherwise. -/
def invS (z : S p) : S p :=
  z.elim ((0 : E p) : S p) fun x => if x = 0 then ∞ else ((invE x : E p) : S p)

theorem invS_infty : invS (∞ : S p) = ((0 : E p) : S p) := rfl

theorem invS_coe (x : E p) :
    invS (x : S p) = if x = 0 then ∞ else ((invE x : E p) : S p) := rfl

theorem invS_zero : invS ((0 : E p) : S p) = ∞ := by simp [invS_coe]

theorem invS_coe_of_ne {x : E p} (hx : x ≠ 0) : invS (x : S p) = ((invE x : E p) : S p) := by
  simp [invS_coe, hx]

theorem invS_invS (z : S p) : invS (invS z) = z := by
  induction z using OnePoint.rec with
  | infty => rw [invS_infty, invS_zero]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; rw [invS_zero, invS_infty]
    · rw [invS_coe_of_ne hx, invS_coe_of_ne (invE_ne_zero hx), invE_invE hx]

theorem tendsto_invE_nhdsNE : Tendsto (invE (p := p)) (𝓝[≠] 0) (cocompact (E p)) := by
  apply tendsto_cocompact_of_nu
  simp only [nu_invE]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have := (continuous_nu (p := p)).tendsto 0
    rw [nu_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using nu_pos hx

theorem tendsto_invE_cocompact : Tendsto (invE (p := p)) (cocompact (E p)) (𝓝 0) :=
  tendsto_zero_of_nu (by simp only [nu_invE]; exact tendsto_inv_atTop_zero.comp tendsto_nu_cocompact)

theorem continuous_invS : Continuous (invS (p := p)) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact, invS_infty]
    have hev : (fun x : E p => ((invE x : E p) : S p)) =ᶠ[cocompact (E p)]
        fun x => invS (x : S p) := by
      filter_upwards [(isCompact_singleton (x := (0 : E p))).compl_mem_cocompact] with x hx
      rw [invS_coe_of_ne hx]
    exact ((continuous_coe.tendsto 0).comp tendsto_invE_cocompact).congr' hev
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      show Tendsto _ (𝓝 0) (𝓝 (invS ((0 : E p) : S p)))
      rw [invS_zero, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hev : (fun x : E p => ((invE x : E p) : S p)) =ᶠ[𝓝[≠] 0]
            fun x => invS (x : S p) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [invS_coe_of_ne hx]
        have h := tendsto_invE_nhdsNE (p := p)
        rw [← coclosedCompact_eq_cocompact] at h
        exact (tendsto_coe_infty.comp h).congr' hev
      · rw [tendsto_pure_left]
        intro s hs
        show invS ((0 : E p) : S p) ∈ s
        rw [invS_zero]
        exact mem_of_mem_nhds hs
    · have hev : (fun y : E p => ((invE y : E p) : S p)) =ᶠ[𝓝 x] fun y => invS (y : S p) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
        rw [invS_coe_of_ne hy]
      have hc : ContinuousAt invE x := by
        have h1 : ContinuousAt (fun y : E p => (nu y ^ 2)⁻¹) x :=
          ((continuous_nu.pow 2).continuousAt).inv₀ (pow_ne_zero 2 (nu_pos hx).ne')
        have h2 : Continuous (fun y : E p => ((-y.1, y.2) : E p)) :=
          (continuous_fst.neg).prodMk continuous_snd
        exact h1.smul h2.continuousAt
      exact (continuous_coe.continuousAt.comp hc).congr hev

/-! ### The basic homeomorphisms of `S^n` -/

/-- The basic maps of item 2 as maps `S^n → S^n`. -/
def IsBasicS (f : S p → S p) : Prop :=
  (∃ μ : E p, f = OnePoint.map fun x => x + μ) ∨ f = invS ∨
    (∃ l : ℝ, 0 < l ∧ f = OnePoint.map fun x => (l ^ 2) • x) ∨
    (∃ a ∈ cliffordGroup (Q p), ∃ T : E p →ₗ[ℝ] E p,
      (∀ x, vec p (T x) = a * vec p x * Ring.inverse (involute a)) ∧
      (∀ x, eNorm (T x) = eNorm x) ∧ LinearMap.det T = 1 ∧ f = OnePoint.map T) ∨
    f = OnePoint.map fun x => -x

/-- The composite `f₁ ∘ ⋯ ∘ f_k` of a list of homeomorphisms of `S^n`. -/
def compS (fs : List (S p ≃ₜ S p)) : S p → S p := fs.foldr (fun (f : S p ≃ₜ S p) (acc : S p → S p) => ⇑f ∘ acc) id

theorem compS_cons (f : S p ≃ₜ S p) (fs : List (S p ≃ₜ S p)) (z : S p) :
    compS (f :: fs) z = f (compS fs z) := rfl

theorem compS_singleton (f : S p ≃ₜ S p) (z : S p) : compS [f] z = f z := rfl

theorem compS_append (fs gs : List (S p ≃ₜ S p)) (z : S p) :
    compS (fs ++ gs) z = compS fs (compS gs z) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append, compS_cons, compS_cons, ih]

theorem continuous_compS (fs : List (S p ≃ₜ S p)) : Continuous (compS fs) := by
  induction fs with
  | nil => exact continuous_id
  | cons f fs ih => exact f.continuous.comp ih

/-- The translation `x ↦ x + μ`. -/
def transH (μ : E p) : S p ≃ₜ S p := (Homeomorph.addRight μ).onePointCongr

theorem transH_coe (μ x : E p) : transH μ (x : S p) = ((x + μ : E p) : S p) := rfl

theorem isBasic_transH (μ : E p) : IsBasicS ⇑(transH μ) := Or.inl ⟨μ, rfl⟩

/-- The dilatation `x ↦ λ² x`, `λ > 0`. -/
def dilH (l : ℝ) (hl : 0 < l) : S p ≃ₜ S p :=
  (LinearEquiv.smulOfNeZero ℝ (E p) (l ^ 2) (pow_pos hl 2).ne').toContinuousLinearEquiv.toHomeomorph.onePointCongr

theorem dilH_coe (l : ℝ) (hl : 0 < l) (x : E p) :
    dilH l hl (x : S p) = (((l ^ 2) • x : E p) : S p) := rfl

theorem isBasic_dilH (l : ℝ) (hl : 0 < l) : IsBasicS ⇑(dilH (p := p) l hl) :=
  Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))

/-- The reflection `x ↦ -x`. -/
def negH : S p ≃ₜ S p := (Homeomorph.neg (E p)).onePointCongr

theorem negH_coe (x : E p) : negH (x : S p) = ((-x : E p) : S p) := rfl

theorem isBasic_negH : IsBasicS ⇑(negH (p := p)) := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The inversion `x ↦ -x^{-1}` as a homeomorphism of `S^n`. -/
def invH : S p ≃ₜ S p where
  toFun := invS
  invFun := invS
  left_inv := invS_invS
  right_inv := invS_invS
  continuous_toFun := continuous_invS
  continuous_invFun := continuous_invS

theorem invH_coe {x : E p} (hx : x ≠ 0) : invH (x : S p) = ((invE x : E p) : S p) :=
  invS_coe_of_ne hx

theorem isBasic_invH : IsBasicS ⇑(invH (p := p)) := Or.inr (Or.inl rfl)

/-- The rotation `x ↦ a x (a')^{-1}` of `a ∈ C_n^×` as a basic homeomorphism of `S^n`. -/
theorem exists_rotH {a : C p} (ha : a ∈ cliffordGroup (Q p)) :
    ∃ f : S p ≃ₜ S p, IsBasicS ⇑f ∧ ∀ x : E p, ∃ y : E p, f (x : S p) = y ∧
      vec p y = a * vec p x * Ring.inverse (involute a) := by
  obtain ⟨T, h1, -, h3, h4⟩ := rotation_special ha
  have hbij : Function.Bijective T :=
    (Module.End.isUnit_iff T).1 ((LinearMap.isUnit_iff_isUnit_det T).2 (by rw [h4]; exact isUnit_one))
  let L := (LinearEquiv.ofBijective T hbij).toContinuousLinearEquiv.toHomeomorph
  exact ⟨L.onePointCongr, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, T, h1, h3, h4, rfl⟩))),
    fun x => ⟨T x, rfl, h1 x⟩⟩

/-- A real scaling `x ↦ s x`, `s ≠ 0`, of `S^n` is a dilatation, possibly followed by
`x ↦ -x`. -/
theorem scaling_S {s : ℝ} (hs : s ≠ 0) :
    ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧
      ∀ x : E p, compS fs (x : S p) = ((s • x : E p) : S p) := by
  rcases hs.lt_or_gt with hneg | hpos
  · have hl : 0 < Real.sqrt (-s) := Real.sqrt_pos.2 (neg_pos.2 hneg)
    refine ⟨[negH, dilH (Real.sqrt (-s)) hl], ?_, fun x => ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact isBasic_negH
      · exact isBasic_dilH _ hl
    · show negH (dilH _ hl (x : S p)) = _
      rw [dilH_coe, negH_coe, Real.sq_sqrt (neg_pos.2 hneg).le, neg_smul, neg_neg]
  · have hl : 0 < Real.sqrt s := Real.sqrt_pos.2 hpos
    refine ⟨[dilH (Real.sqrt s) hl], ?_, fun x => ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact isBasic_dilH _ hl
    · show dilH _ hl (x : S p) = _
      rw [dilH_coe, Real.sq_sqrt hpos.le]

/-! ### Density of `D_n` in `S^n` -/

/-- For `g ∈ GL₂(C_n)`, `D_n = {x ∈ V_n : cx + d ∈ C_n^×}` is dense in `S^n`. -/
theorem dense_D {g : Matrix (Fin 2) (Fin 2) (C p)} (hG : g ∈ glgGL2 (Q p)) :
    Dense (((↑) : E p → S p) '' {x | IsUnit (g 1 0 * vec p x + g 1 1)}) := by
  have hD : Dense {x : E p | IsUnit (g 1 0 * vec p x + g 1 1)} := by
    obtain ⟨x0, hx0⟩ : ∃ x0 : E p, {x0}ᶜ ⊆ {x : E p | IsUnit (g 1 0 * vec p x + g 1 1)} := by
      by_cases h : ∃ x1 : E p, ¬ IsUnit (g 1 0 * vec p x1 + g 1 1)
      · obtain ⟨x1, hx1⟩ := h
        refine ⟨x1, fun x hx => ?_⟩
        by_contra hnx
        apply hx
        obtain ⟨-, h1⟩ := (map_data hG).2.1 x hnx
        obtain ⟨-, h2⟩ := (map_data hG).2.1 x1 hx1
        exact vec_injective' (h1.trans h2.symm)
      · simp only [not_exists, not_not] at h
        exact ⟨0, fun x _ => h x⟩
    exact (dense_compl_singleton x0).mono hx0
  exact denseRange_coe.dense_image continuous_coe hD

/-! ### The main result -/

/-- Item 2 on `S^n` for any homeomorphism of `S^n` that agrees with `x ↦ (ax+b)(cx+d)^{-1}` on
`D_n`, for `g ∈ GL₂(C_n)`. The algebra is that of `Isometries.item2`. -/
theorem item2_sphere_of_gl2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hG : g ∈ glgGL2 (Q p))
    (Gh : S p ≃ₜ S p)
    (hGh : ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, Gh (x : S p) = y ∧ vec p y = gmap g x) :
    ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧ ⇑Gh = compS fs := by
  suffices h : ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧
      ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) → compS fs (x : S p) = Gh x by
    obtain ⟨fs, hfs, hfx⟩ := h
    refine ⟨fs, hfs, Continuous.ext_on (dense_D hG) Gh.continuous (continuous_compS fs) ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hfx x hx).symm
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
    have key : ∀ x : E p, gmap g x =
        (Na / Δ) • (a * vec p x * Ring.inverse (involute a)) + b * Ring.inverse d := by
      intro x
      have e : a * vec p x * Ring.inverse d =
          (Na / Δ) • (a * vec p x * Ring.inverse (involute a)) := by
        rw [hdinv, reverse_eq_smul_inv hNa hNa0, smul_smul, mul_smul_comm, div_eq_inv_mul]
      rw [gmap, show g 1 0 = c from rfl, hc0, zero_mul, zero_add, add_mul]
      change a * vec p x * Ring.inverse d + b * Ring.inverse d = _
      rw [e]
    obtain ⟨μ, hμ⟩ := GMtoGL2.vec_of_mem hbd
    obtain ⟨fs, hfs, hfx⟩ := scaling_S (p := p) (div_ne_zero hNa0 hΔ0)
    obtain ⟨fr, hfr, hfrx⟩ := exists_rotH (p := p) (a := a) ⟨(entries_mon hG).1, hau⟩
    refine ⟨[transH μ] ++ fs ++ [fr], ?_, fun x hx => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl
      · exact isBasic_transH μ
      · exact hfs f hf
      · exact hfr
    · obtain ⟨y, hyG, hy⟩ := hGh x hx
      obtain ⟨y1, hy1G, hy1⟩ := hfrx x
      rw [compS_append, compS_append, compS_singleton, compS_singleton, hy1G, hfx, transH_coe,
        hyG]
      exact congrArg _ (vec_injective' (by rw [map_add, _root_.map_smul, hy1, hμ, hy, key]))
  · -- `c ≠ 0`
    have hcd : Ring.inverse c * d ∈ Vec (Q p) := cinv_d_mem hG hcu
    have hac' : a * Ring.inverse c ∈ Vec (Q p) := by
      rw [hcinv, mul_smul_comm]; exact Submodule.smul_mem _ _ hac
    have hc'g : involute c ∈ cliffordGroup (Q p) :=
      involute_mem_group ⟨(entries_mon hG).2.2.1, hcu⟩
    have key : ∀ x : E p, IsUnit (c * vec p x + d) → gmap g x =
        (Δ / N) • (involute c * -Ring.inverse (vec p x + Ring.inverse c * d) * Ring.inverse c) +
          a * Ring.inverse c := by
      intro x hw
      set X := vec p x
      have hw' : c * X + d = c * (X + Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
      have hinvw : Ring.inverse (c * X + d) =
          Ring.inverse (X + Ring.inverse c * d) * Ring.inverse c := by
        rw [hw', Ring.inverse_mul (Or.inl hcu)]
      have hnum : a * X + b = a * Ring.inverse c * (c * X + d) + (b - a * Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc (a * Ring.inverse c), mul_assoc a, Ring.inverse_mul_cancel _ hcu,
          mul_one]; abel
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
    obtain ⟨wE, hwE⟩ := GMtoGL2.vec_of_mem hcd
    obtain ⟨aE, haE⟩ := GMtoGL2.vec_of_mem hac'
    obtain ⟨fs, hfs, hfx⟩ := scaling_S (p := p) (div_ne_zero hΔ0 hN0)
    obtain ⟨fr, hfr, hfrx⟩ := exists_rotH hc'g
    refine ⟨[transH aE] ++ fs ++ [fr, invH, transH wE], ?_, fun x hx => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl | rfl | rfl
      · exact isBasic_transH aE
      · exact hfs f hf
      · exact hfr
      · exact isBasic_invH
      · exact isBasic_transH wE
    · obtain ⟨y, hyG, hy⟩ := hGh x hx
      have hne : x + wE ≠ 0 := by
        intro h0
        have h1' : c * vec p (x + wE) = c * vec p x + d := by
          rw [map_add, hwE, mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
        rw [← h1', h0, map_zero, mul_zero] at hx
        exact not_isUnit_zero hx
      obtain ⟨y2, hy2G, hy2⟩ := hfrx (invE (x + wE))
      rw [compS_append, compS_append, compS_singleton]
      change transH aE (compS fs (fr (invH (transH wE (x : S p))))) = Gh x
      rw [transH_coe, invH_coe hne, hy2G, hfx, transH_coe, hyG]
      refine congrArg _ (vec_injective' ?_)
      rw [map_add, _root_.map_smul, hy2, vec_invE hne, map_add, hwE, haE, involute_involute, hy,
        key x hx]

/-- **`thm:isometries-and-mobius`, item 2, on `S^n`** (auto tex
`cliff-revised-revision-01-auto.tex`, theorem `thm:isometries-and-mobius` line 3899, item
`item:factorization-in-gm` line 3903):

> Every element of `GM(n)` is a composition of translations, inversions, dilatations, special
> orthogonal transformations, and the reflection `x ↦ -x`.

Let `g` be as in `def:moebius` (`IsMoebiusMatrix p g`) and let `g_n : S^n ≃ₜ S^n` be the
homeomorphism it induces (any homeomorphism of `S^n = OnePoint (E p)` with
`g_n(x) = (ax+b)(cx+d)^{-1}` on `D_n`; one exists by `def:moebius`, see `exists_homeo`). Then
`g_n` equals, as a map of `S^n`, a composite of homeomorphisms of `S^n` each of which is a basic
map (`IsBasicS`): a translation `x ↦ x + μ`, the inversion `x ↦ -x^{-1}` (with `0 ↔ ∞`), a
dilatation `x ↦ λ² x` (`λ > 0`), a rotation `x ↦ a x (a')^{-1}` (`a ∈ C_n^×`) which is a
special orthogonal transformation of `V_n` (norm-preserving, `det = 1`), or `x ↦ -x`; all but
the inversion fix `∞`.

Divergences: only the map `g_n` of `S^n` is factored (not the `g_m`, `m > n`); `S^n` and the
basic maps are in the coordinates `E p` of `V_n`. -/
theorem item2_sphere {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g)
    (Gh : S p ≃ₜ S p)
    (hGh : ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, Gh (x : S p) = y ∧ vec p y = gmap g x) :
    ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧ ⇑Gh = compS fs :=
  item2_sphere_of_gl2 (GMtoGL2.gm_to_gl2 hg).1 Gh hGh

/-- The homeomorphism `g_n` of `S^n` in `item2_sphere` exists for every `g` as in
`def:moebius` (the case `m = n` of `IsMoebiusMatrix.homeo`). -/
theorem exists_homeo {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    ∃ Gh : S p ≃ₜ S p, ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, Gh (x : S p) = y ∧ vec p y = gmap g x := by
  obtain ⟨Gh, hGh⟩ := hg.homeo 0
  exact ⟨Gh, fun x hx => hGh x hx⟩

/-- `item2_sphere` with the homeomorphism `g_n` supplied by `def:moebius`: every element of
`GM(n)`, given by `g` as in `def:moebius`, has a homeomorphism `g_n` of `S^n` agreeing with
`(ax+b)(cx+d)^{-1}` on `D_n`, and `g_n` is a composite of basic homeomorphisms of `S^n`. -/
theorem item2_sphere' {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    ∃ Gh : S p ≃ₜ S p, (∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, Gh (x : S p) = y ∧ vec p y = gmap g x) ∧
      ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧ ⇑Gh = compS fs := by
  obtain ⟨Gh, hGh⟩ := exists_homeo hg
  exact ⟨Gh, hGh, item2_sphere hg Gh hGh⟩

end CliffAuto.Mobius.IsometriesSphere
