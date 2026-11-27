import CliffAuto.Orders.Basic
import CliffAuto.Orders.Clifford

/-!
# `thm:maximal-orders-algo`: maximal orders containing the Clifford order

Target: `cliff-revised-revision-01-auto.tex`, `thm:maximal-orders-algo` (line 2745). This file
proves, with no `sorry`, the two auxiliary facts left open in `CliffAuto.Orders.Clifford`
(`cliffordOrder_isOrder`, `cliffordOrder_disc_ne_zero`) and the theorem
`maximal_orders_algo` (same statement as the `sorry`-dependent one there).

Proof outline. The Clifford order `ℤ[i_1, …, i_k]` is the `ℤ`-span of the `2^k` monomials
`i_s` (`s ⊆ {1, …, k}`, increasing products): left multiplication by a generator permutes
the monomials up to integer factors. For `s ≠ t`, the coordinate reflection `σ_j` (with
`j ∈ s Δ t`) negates `i_s i_t`, so `tr(i_s i_t) = 0`; and `i_s^2` is a nonzero scalar, so
`tr(i_s^2) ≠ 0`. Hence the monomials are a `ℤ`-basis with diagonal, nonsingular trace matrix,
and `lem:discriminant-basics` (4) (`exists_maximal_and_finite`) applies.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-09.
The statements are AI translations of the manuscript statement, with the divergences recorded
in the docstring of `maximal_orders_algo`; the proofs were produced by the agent and are
checked by Lean. No human has reviewed this file yet. Responsibility for the mathematics
remains with the human authors of the manuscript.
-/

namespace CliffAuto.Orders.MaxAlgo

open CliffordAlgebra
open CliffAuto.Orders.Clifford (mathlibForm Clf gen cliffordOrder)

variable {k : ℕ}

/-! ### The generators -/

theorem form_single (d : Fin k → ℚ) (i : Fin k) (c : ℚ) :
    mathlibForm d (Pi.single i c) = -d i * (c * c) := by
  simp [mathlibForm, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

/-- `i_j^2 = -d_j`. -/
theorem gen_mul_self (d : Fin k → ℚ) (i : Fin k) :
    gen d i * gen d i = algebraMap ℚ (Clf d) (-d i) := by
  rw [gen, ι_sq_scalar, form_single]
  simp

theorem gen_isOrtho (d : Fin k → ℚ) {i j : Fin k} (h : i ≠ j) :
    (mathlibForm d).IsOrtho (Pi.single i 1) (Pi.single j 1) := by
  rw [QuadraticMap.IsOrtho]
  simp only [mathlibForm, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hi : x = i <;> by_cases hj : x = j <;> subst_vars <;> simp_all

/-- `i_a i_b = - i_b i_a` for `a ≠ b`. -/
theorem gen_anticomm (d : Fin k → ℚ) {i j : Fin k} (h : i ≠ j) :
    gen d i * gen d j = -(gen d j * gen d i) :=
  ι_mul_ι_comm_of_isOrtho (gen_isOrtho d h)

/-! ### Monomials in the generators -/

/-- The product `i_{a_1} ⋯ i_{a_r}` along a list `[a_1, …, a_r]`. -/
noncomputable def mono (d : Fin k → ℚ) (l : List (Fin k)) : Clf d := (l.map (gen d)).prod

@[simp] theorem mono_nil (d : Fin k → ℚ) : mono d [] = 1 := rfl

@[simp] theorem mono_cons (d : Fin k → ℚ) (a : Fin k) (l : List (Fin k)) :
    mono d (a :: l) = gen d a * mono d l := by
  simp [mono]

theorem mono_mul_gen (d : Fin k → ℚ) (a : Fin k) (l : List (Fin k)) (h : a ∉ l) :
    mono d l * gen d a = ((-1 : ℚ) ^ l.length) • (gen d a * mono d l) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.mem_cons, not_or] at h
    rw [mono_cons, mul_assoc, ih h.2, mul_smul_comm, ← mul_assoc,
      gen_anticomm d (Ne.symm h.1), List.length_cons, pow_succ]
    simp [mul_assoc]

/-- The square of a monomial in distinct generators is a nonzero scalar. -/
theorem mono_sq (d : Fin k → ℚ) (hd : ∀ j, d j ≠ 0) (l : List (Fin k)) (h : l.Nodup) :
    ∃ c : ℚ, c ≠ 0 ∧ mono d l * mono d l = algebraMap ℚ (Clf d) c := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons a t ih =>
    rw [List.nodup_cons] at h
    obtain ⟨c, hc, hsq⟩ := ih h.2
    refine ⟨(-1) ^ t.length * (-d a) * c, by simp [hc, hd a], ?_⟩
    calc mono d (a :: t) * mono d (a :: t)
        = gen d a * (mono d t * gen d a) * mono d t := by simp [mul_assoc]
      _ = ((-1 : ℚ) ^ t.length) • (algebraMap ℚ (Clf d) (-d a) * algebraMap ℚ (Clf d) c) := by
        rw [mono_mul_gen d a t h.1, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
          gen_mul_self, mul_assoc, hsq]
      _ = _ := by
        rw [Algebra.smul_def, ← map_mul, ← map_mul]
        congr 1
        ring

/-! ### The coordinate reflections `σ_j : i_j ↦ -i_j` -/

/-- Negate the `j`-th coordinate. -/
noncomputable def negCoord (j : Fin k) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
  LinearMap.pi fun i => if i = j then -LinearMap.proj i else LinearMap.proj i

theorem negCoord_apply (j : Fin k) (x : Fin k → ℚ) (i : Fin k) :
    negCoord j x i = if i = j then -x i else x i := by
  by_cases h : i = j <;> simp [negCoord, h]

theorem negCoord_negCoord (j : Fin k) (x : Fin k → ℚ) : negCoord j (negCoord j x) = x := by
  funext i
  by_cases h : i = j <;> simp [negCoord_apply, h]

/-- The sign `ε_j(i) = -1` if `i = j`, else `1`. -/
def eps (j i : Fin k) : ℚ := if i = j then -1 else 1

theorem negCoord_single (j i : Fin k) :
    negCoord j (Pi.single i 1) = eps j i • (Pi.single i 1 : Fin k → ℚ) := by
  funext x
  rw [negCoord_apply, eps]
  by_cases h : i = j <;> by_cases hx : x = i <;> by_cases hxj : x = j <;>
    subst_vars <;> simp_all

/-- `negCoord j` is an isometry of the form. -/
noncomputable def negCoordIso (d : Fin k → ℚ) (j : Fin k) : mathlibForm d →qᵢ mathlibForm d where
  toLinearMap := negCoord j
  map_app' x := by
    simp only [mathlibForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change -d i * (negCoord j x i * negCoord j x i) = -d i * (x i * x i)
    rw [negCoord_apply]
    split_ifs <;> ring

/-- The algebra endomorphism `σ_j` of `Clf d` with `σ_j(i_j) = -i_j` and `σ_j(i_l) = i_l`. -/
noncomputable def sig (d : Fin k → ℚ) (j : Fin k) : Clf d →ₐ[ℚ] Clf d :=
  CliffordAlgebra.map (negCoordIso d j)

theorem sig_ι (d : Fin k → ℚ) (j : Fin k) (v : Fin k → ℚ) :
    sig d j (ι _ v) = ι _ (negCoord j v) :=
  map_apply_ι _ _

theorem sig_sig (d : Fin k → ℚ) (j : Fin k) (x : Clf d) : sig d j (sig d j x) = x := by
  have h : (sig d j).comp (sig d j) = AlgHom.id ℚ _ := by
    apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun v => ?_
    simp [sig_ι, negCoord_negCoord]
  exact AlgHom.congr_fun h x

theorem sig_gen (d : Fin k → ℚ) (j i : Fin k) : sig d j (gen d i) = eps j i • gen d i := by
  rw [gen, sig_ι, negCoord_single, map_smul]

theorem sig_mono (d : Fin k → ℚ) (j : Fin k) (l : List (Fin k)) :
    sig d j (mono d l) = (l.map (eps j)).prod • mono d l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [mono_cons, map_mul, sig_gen, ih, smul_mul_smul_comm, List.map_cons, List.prod_cons]

theorem prod_eps (j : Fin k) (l : List (Fin k)) (h : l.Nodup) :
    (l.map (eps j)).prod = if j ∈ l then -1 else 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, ih h.2]
    by_cases hj : j = a
    · subst hj
      simp [eps, h.1]
    · simp [eps, Ne.symm hj, hj]

/-- The monomial `i_s` attached to `s ⊆ {1, …, k}`: the product of the `i_j`, `j ∈ s`, in
increasing order. -/
noncomputable def monoF (d : Fin k → ℚ) (s : Finset (Fin k)) : Clf d :=
  mono d (s.sort (· ≤ ·))

theorem sort_pairwise_lt (s : Finset (Fin k)) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem sig_monoF (d : Fin k → ℚ) (j : Fin k) (s : Finset (Fin k)) :
    sig d j (monoF d s) = (if j ∈ s then (-1 : ℚ) else 1) • monoF d s := by
  rw [monoF, sig_mono, prod_eps j _ (Finset.sort_nodup _ _)]
  simp [Finset.mem_sort]

/-! ### Traces -/

section trace

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem ltrace_eq_lin (x : A) :
    ltrace x = ((LinearMap.trace ℚ A).comp (LinearMap.mul ℚ A)) x := rfl

theorem ltrace_neg (x : A) : ltrace (-x) = -ltrace x := by
  rw [ltrace_eq_lin, map_neg]; rfl

theorem ltrace_smul (c : ℚ) (x : A) : ltrace (c • x) = c * ltrace x := by
  rw [ltrace_eq_lin, map_smul]; rfl

theorem ltrace_zsmul (n : ℤ) (x : A) : ltrace (n • x) = (n : ℚ) * ltrace x := by
  rw [ltrace_eq_lin, map_zsmul, zsmul_eq_mul]; rfl

theorem ltrace_zero : ltrace (0 : A) = 0 := by
  rw [ltrace_eq_lin, map_zero]

theorem ltrace_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    ltrace (∑ i ∈ s, f i) = ∑ i ∈ s, ltrace (f i) := by
  rw [ltrace_eq_lin, map_sum]; rfl

end trace

/-- The left-regular trace is invariant under `σ_j` (it is an algebra automorphism). -/
theorem ltrace_sig (d : Fin k → ℚ) (j : Fin k) (x : Clf d) : ltrace (sig d j x) = ltrace x := by
  let e : Clf d ≃ₗ[ℚ] Clf d := LinearEquiv.ofInvolutive (sig d j).toLinearMap (sig_sig d j)
  have he : ∀ y, e y = sig d j y := fun y => rfl
  have hs : ∀ y, e.symm y = sig d j y := fun y => by
    rw [LinearEquiv.symm_apply_eq, he, sig_sig]
  have h : LinearMap.mulLeft ℚ (sig d j x) = e.conj (LinearMap.mulLeft ℚ x) := by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply, hs, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, he,
      map_mul, sig_sig]
  rw [ltrace, ltrace, h, LinearMap.trace_conj']

/-- `tr(i_s i_t) = 0` for `s ≠ t`: some `σ_j` negates `i_s i_t`. -/
theorem ltrace_monoF_mul_of_ne (d : Fin k → ℚ) {s t : Finset (Fin k)} (h : s ≠ t) :
    ltrace (monoF d s * monoF d t) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ s ↔ j ∈ t) := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (Finset.ext hc)
  have hs : sig d j (monoF d s * monoF d t) = -(monoF d s * monoF d t) := by
    rw [map_mul, sig_monoF, sig_monoF, smul_mul_smul_comm]
    by_cases h1 : j ∈ s <;> by_cases h2 : j ∈ t <;> simp_all
  have := ltrace_sig d j (monoF d s * monoF d t)
  rw [hs, ltrace_neg] at this
  linarith

/-- `tr(i_s i_s) ≠ 0`: `i_s^2` is a nonzero scalar and `tr(1) = dim ≠ 0`. -/
theorem ltrace_monoF_mul_self (d : Fin k → ℚ) (hd : ∀ j, d j ≠ 0)
    [Module.Finite ℚ (Clf d)] (s : Finset (Fin k)) :
    ltrace (monoF d s * monoF d s) ≠ 0 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨c, hc, hsq⟩ := mono_sq d hd _ (Finset.sort_nodup s (· ≤ ·))
  rw [monoF, hsq, Algebra.algebraMap_eq_smul_one, ltrace_smul, ltrace, LinearMap.mulLeft_one,
    LinearMap.trace_id]
  exact mul_ne_zero hc (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

/-! ### The Clifford order is the `ℤ`-span of the monomials -/

/-- The rational structure constants: `d` cast to `ℚ`. -/
abbrev dq (d : Fin k → ℤ) : Fin k → ℚ := fun j => (d j : ℚ)

/-- The `ℤ`-span of the `2^k` monomials `i_s`. -/
noncomputable def cliffSpan (d : Fin k → ℤ) : Submodule ℤ (Clf (dq d)) :=
  Submodule.span ℤ (Set.range (monoF (dq d)))

theorem mono_mem_cliffSpan (d : Fin k → ℤ) {l : List (Fin k)} (hl : l.Pairwise (· < ·)) :
    mono (dq d) l ∈ cliffSpan d := by
  refine Submodule.subset_span ⟨l.toFinset, ?_⟩
  unfold monoF
  rw [(List.toFinset_sort _ hl.nodup).2 (hl.imp le_of_lt)]

theorem one_mem_cliffSpan (d : Fin k → ℤ) : (1 : Clf (dq d)) ∈ cliffSpan d :=
  mono_mem_cliffSpan d (l := []) List.Pairwise.nil

/-- `i_i · i_l` for a strictly increasing list `l` is an integer combination of monomials
in strictly increasing lists drawn from `i :: l`. -/
theorem gen_mul_mono (d : Fin k → ℤ) (i : Fin k) (l : List (Fin k)) (hl : l.Pairwise (· < ·)) :
    gen (dq d) i * mono (dq d) l ∈ Submodule.span ℤ
      {y | ∃ l' : List (Fin k), l'.Pairwise (· < ·) ∧ (∀ x ∈ l', x = i ∨ x ∈ l) ∧
        y = mono (dq d) l'} := by
  induction l with
  | nil =>
    exact Submodule.subset_span ⟨[i], by simp, by simp, by simp⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases lt_trichotomy i a with h | h | h
    · refine Submodule.subset_span ⟨i :: a :: t, List.pairwise_cons.2 ⟨fun x hx => ?_,
        List.pairwise_cons.2 hl⟩, fun x hx => List.mem_cons.1 hx, by simp⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact h.trans (hl.1 x hx)
    · subst h
      have heq : gen (dq d) i * mono (dq d) (i :: t) = (-(d i)) • mono (dq d) t := by
        rw [mono_cons, ← mul_assoc, gen_mul_self, ← Algebra.smul_def,
          show (-(dq d i)) = (((-(d i)) : ℤ) : ℚ) by simp [dq], Int.cast_smul_eq_zsmul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨t, hl.2, fun x hx => Or.inr (List.mem_cons_of_mem _ hx), rfl⟩)
    · have key : ∀ y ∈ Submodule.span ℤ {y | ∃ l' : List (Fin k), l'.Pairwise (· < ·) ∧
            (∀ x ∈ l', x = i ∨ x ∈ t) ∧ y = mono (dq d) l'},
          gen (dq d) a * y ∈ Submodule.span ℤ {y | ∃ l' : List (Fin k), l'.Pairwise (· < ·) ∧
            (∀ x ∈ l', x = i ∨ x ∈ a :: t) ∧ y = mono (dq d) l'} := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨l', hl', hsub, rfl⟩ := hy
          refine Submodule.subset_span ⟨a :: l', List.pairwise_cons.2 ⟨fun x hx => ?_, hl'⟩,
            fun x hx => ?_, by simp⟩
          · rcases hsub x hx with hx' | hx'
            · rw [hx']; exact h
            · exact hl.1 x hx'
          · rcases List.mem_cons.1 hx with hx' | hx'
            · rw [hx']; exact Or.inr (by simp)
            · rcases hsub x hx' with h' | h'
              · exact Or.inl h'
              · exact Or.inr (List.mem_cons_of_mem _ h')
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hx
      rw [mono_cons, ← mul_assoc, gen_anticomm (dq d) h.ne', neg_mul, mul_assoc]
      exact Submodule.neg_mem _ (key _ (ih hl.2))

theorem gen_mul_mem_cliffSpan (d : Fin k → ℤ) (i : Fin k) {y : Clf (dq d)}
    (hy : y ∈ cliffSpan d) : gen (dq d) i * y ∈ cliffSpan d := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    refine (Submodule.span_le.2 ?_) (gen_mul_mono d i _ (sort_pairwise_lt s))
    rintro _ ⟨l', hl', -, rfl⟩
    exact mono_mem_cliffSpan d hl'
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hx

theorem mem_cliffSpan_of_mem (d : Fin k → ℤ) {x : Clf (dq d)}
    (hx : x ∈ cliffordOrder (dq d)) : x ∈ cliffSpan d := by
  have h : ∀ y ∈ cliffSpan d, x * y ∈ cliffSpan d := by
    unfold cliffordOrder at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun y hy => gen_mul_mem_cliffSpan d i hy
    | zero => intro y _; simp
    | one => intro y hy; simpa using hy
    | add x y _ _ hx hy => intro z hz; rw [add_mul]; exact add_mem (hx z hz) (hy z hz)
    | neg x _ hx => intro z hz; rw [neg_mul]; exact neg_mem (hx z hz)
    | mul x y _ _ hx hy => intro z hz; rw [mul_assoc]; exact hx _ (hy z hz)
  simpa using h 1 (one_mem_cliffSpan d)

theorem mono_mem_cliffordOrder (d : Fin k → ℚ) (l : List (Fin k)) :
    mono d l ∈ cliffordOrder d := by
  induction l with
  | nil => exact (cliffordOrder d).one_mem
  | cons a t ih =>
    rw [mono_cons]
    exact (cliffordOrder d).mul_mem (Subring.subset_closure ⟨a, rfl⟩) ih

theorem mem_cliffordOrder_of_mem (d : Fin k → ℤ) {x : Clf (dq d)} (hx : x ∈ cliffSpan d) :
    x ∈ cliffordOrder (dq d) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact mono_mem_cliffordOrder _ _
  | zero => exact (cliffordOrder _).zero_mem
  | add x y _ _ hx hy => exact (cliffordOrder _).add_mem hx hy
  | smul n x _ hx => exact (cliffordOrder _).toAddSubgroup.zsmul_mem hx n

theorem mem_cliffSpan_iff (d : Fin k → ℤ) (x : Clf (dq d)) :
    x ∈ cliffSpan d ↔ x ∈ cliffordOrder (dq d) :=
  ⟨mem_cliffordOrder_of_mem d, mem_cliffSpan_of_mem d⟩

/-! ### The two auxiliary facts and the theorem -/

/-- The Clifford order `ℤ[i_1, …, i_k]` is an order: it is the `ℤ`-span of the `2^k`
monomials `i_s` (so a finitely generated `ℤ`-module), and it contains the generators of the
algebra. (The hypothesis `d_j ≠ 0` is not needed for this half.) -/
theorem cliffordOrder_isOrder (d : Fin k → ℤ) (_hd : ∀ j, d j ≠ 0) :
    IsOrder (cliffordOrder (fun j => (d j : ℚ))) := by
  refine ⟨?_, ?_⟩
  · have heq : (cliffordOrder (dq d)).toAddSubgroup = (cliffSpan d).toAddSubgroup := by
      ext x
      exact (mem_cliffSpan_iff d x).symm
    change (cliffordOrder (dq d)).toAddSubgroup.FG
    rw [heq, ← Submodule.fg_iff_addSubgroup_fg]
    exact Submodule.fg_span (Set.finite_range _)
  · rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, rfl⟩
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin k → ℚ) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hv, map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [map_smul]
    have hi : gen (dq d) i ∈ cliffordOrder (dq d) := Subring.subset_closure ⟨i, rfl⟩
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin hi) _

theorem finite_of_isOrder {d : Fin k → ℚ} {O : Subring (Clf d)} (hO : IsOrder O) :
    Module.Finite ℚ (Clf d) := by
  obtain ⟨κ, _, _, ⟨b⟩⟩ := exists_basis hO
  exact Module.Finite.of_basis (basisQ hO b)

/-- The monomials are `ℤ`-linearly independent (by the trace pairing). -/
theorem monoF_linearIndependent (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    LinearIndependent ℤ (monoF (dq d)) := by
  have := finite_of_isOrder (cliffordOrder_isOrder d hd)
  have hdq : ∀ j, dq d j ≠ 0 := fun j => Int.cast_ne_zero.2 (hd j)
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have h1 : ltrace (monoF (dq d) s * ∑ t, g t • monoF (dq d) t) = 0 := by
    rw [hg, mul_zero, ltrace_zero]
  rw [Finset.mul_sum, ltrace_sum, Finset.sum_eq_single s] at h1
  · rw [mul_smul_comm, ltrace_zsmul] at h1
    exact Int.cast_eq_zero.1
      ((mul_eq_zero.1 h1).resolve_right (ltrace_monoF_mul_self (dq d) hdq s))
  · intro t _ hts
    rw [mul_smul_comm, ltrace_zsmul, ltrace_monoF_mul_of_ne (dq d) (Ne.symm hts), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- The Clifford order has a `ℤ`-basis with nonzero discriminant: the monomials `i_s` form a
`ℤ`-basis, and their trace matrix is diagonal with entries `tr(i_s^2) ≠ 0`. -/
theorem cliffordOrder_disc_ne_zero (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (b : Module.Basis κ ℤ (cliffordOrder (fun j => (d j : ℚ)))),
      disc (fun i => (b i : Clf (fun j => (d j : ℚ)))) ≠ 0 := by
  have := finite_of_isOrder (cliffordOrder_isOrder d hd)
  have hdq : ∀ j, dq d j ≠ 0 := fun j => Int.cast_ne_zero.2 (hd j)
  let bS := Module.Basis.span (monoF_linearIndependent d hd)
  let e : cliffSpan d ≃+ cliffordOrder (dq d) :=
    { toFun := fun x => ⟨x.1, (mem_cliffSpan_iff d _).1 x.2⟩
      invFun := fun y => ⟨y.1, (mem_cliffSpan_iff d _).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let b : Module.Basis (Finset (Fin k)) ℤ (cliffordOrder (dq d)) := bS.map e.toIntLinearEquiv
  have hbS : ∀ s, ((bS s : cliffSpan d) : Clf (dq d)) = monoF (dq d) s := fun s => by
    simp [bS]
  have hb : (fun s => (b s : Clf (dq d))) = monoF (dq d) := by
    funext s
    rw [show b s = e.toIntLinearEquiv (bS s) from Module.Basis.map_apply _ _ _]
    exact hbS s
  refine ⟨Finset (Fin k), inferInstance, inferInstance, b, ?_⟩
  change disc (fun s => (b s : Clf (dq d))) ≠ 0
  rw [hb]
  have hM : Matrix.of (fun s t => ltrace (monoF (dq d) s * monoF (dq d) t)) =
      Matrix.diagonal fun s => ltrace (monoF (dq d) s * monoF (dq d) s) := by
    ext s t
    by_cases h : s = t
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h, ltrace_monoF_mul_of_ne (dq d) h]
  rw [disc, hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun s _ => ltrace_monoF_mul_self (dq d) hdq s

/-- `thm:maximal-orders-algo` (auto tex line 2745): "There exists an algorithm to compute all
maximal orders containing the Clifford order."

DIVERGENCES:
(i) The algorithmic content is replaced by its mathematical core: the Clifford order is an
order, it lies in a maximal order, and only finitely many maximal orders contain it (so they
can be enumerated, as the paper does with Algorithm `alg:p-maximal` and the preceding
Corollary). The existence of an *algorithm* is not formalized.
(ii) The paper's Clifford order is `ℤ[i_1, …, i_{n-1}] ⊂ C_n`, i.e. all `d_j = 1` (auto tex
line 2471); here the `d_j` are arbitrary nonzero integers (`i_j^2 = -d_j`), which contains
the paper's case.
(iii) The paper's convention `v^2 = -q(v)` is realized as Mathlib's `CliffordAlgebra (-q)`
(see `CliffAuto.Orders.Clifford`).

The proof is `lem:discriminant-basics` (4) (`exists_maximal_and_finite`) applied to the two
auxiliary facts `cliffordOrder_isOrder` and `cliffordOrder_disc_ne_zero`. -/
theorem maximal_orders_algo (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    IsOrder (cliffordOrder (fun j => (d j : ℚ))) ∧
      (∃ M, IsMaximalOrder M ∧ cliffordOrder (fun j => (d j : ℚ)) ≤ M) ∧
      {M | IsMaximalOrder M ∧ cliffordOrder (fun j => (d j : ℚ)) ≤ M}.Finite := by
  obtain ⟨κ, _, _, b, hb⟩ := cliffordOrder_disc_ne_zero d hd
  have h1 := cliffordOrder_isOrder d hd
  exact ⟨h1, exists_maximal_and_finite h1 b hb _ h1⟩

end CliffAuto.Orders.MaxAlgo

