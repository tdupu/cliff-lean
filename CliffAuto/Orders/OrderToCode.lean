import CliffAuto.Orders.Clifford

/-!
# `lem:order-to-code`: integral Clifford vectors of orders in `(-1, …, -1 / ℚ)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `lem:order-to-code`
(lines 3441–3448; `Λ_C` defined at line 3436 as the preimage of `C` under `ℤ^n → 𝔽_2^n`).
Main declaration: `CliffAuto.Orders.OrderToCode.order_to_code_full`.

Supporting results:
* `trace_int_of_quadratic`: an element integral over `ℤ`, not in `ℚ`, satisfying
  `w² - t w + s = 0` has `t ∈ ℤ` (Gauss's lemma, `IsIntegrallyClosed.eq_map_mul_C_of_dvd`).
* `two_mul_scalar_int`, `two_mul_coord_int`, `exists_half_of_mem`: every `v ∈ Vec(𝒪)` is
  `(c·I)/2` with `c ∈ ℤ^n`.
* `four_dvd_weight`: the code is doubly even.
* `code`: the code `C = {c mod 2 : (c·I)/2 ∈ 𝒪}` of `𝒪`.

The second conjunct of `order_to_code_full` is literally the statement of the ported
`CliffAuto.Orders.Clifford.order_to_code` (`STATED_SORRY`, not edited here).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements
and proofs are AI-generated and checked by the Lean kernel; their fidelity to the manuscript
has NOT been reviewed by a human.
-/

namespace CliffAuto.Orders.OrderToCode

open CliffordAlgebra Polynomial CliffAuto.Orders CliffAuto.Orders.Clifford

section General

variable {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A]

/-- A rational number that is integral over `ℤ` is an integer. -/
theorem int_of_isIntegral {r : ℚ} (h : IsIntegral ℤ r) : ∃ z : ℤ, (z : ℚ) = r := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z, by simpa using hz⟩

/-- If `w` is integral over `ℤ`, not a scalar, and satisfies `w² - t w + s = 0` with
`t, s ∈ ℚ`, then `t ∈ ℤ` (Gauss's lemma applied to the minimal polynomial of `w` over `ℚ`). -/
theorem trace_int_of_quadratic {w : A} (hw : IsIntegral ℤ w) {t s : ℚ}
    (hq : w * w - t • w + algebraMap ℚ A s = 0) (hns : w ∉ (algebraMap ℚ A).range) :
    ∃ z : ℤ, (z : ℚ) = t := by
  set m : ℚ[X] := X ^ 2 - C t * X + C s with hm
  have hmdeg : m.natDegree = 2 := by rw [hm]; compute_degree!
  have hmmon : m.Monic := by
    rw [Monic, leadingCoeff, hmdeg, hm]; simp
  have hwQ : IsIntegral ℚ w := hw.tower_top
  have hmw : aeval w m = 0 := by
    rw [hm]; simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, map_pow]
    rw [← hq, Algebra.smul_def, sq]
  have hdvd : minpoly ℚ w ∣ m := minpoly.dvd ℚ w hmw
  have h2 : 2 ≤ (minpoly ℚ w).natDegree := (minpoly.two_le_natDegree_iff hwQ).mpr hns
  have heq : m = minpoly ℚ w :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hwQ) hmmon hdvd (by omega)
  obtain ⟨f, hfmon, hf⟩ := hw
  have hdvd' : minpoly ℚ w ∣ f.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_def, hf]
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hfmon hdvd'
  rw [← heq, hmmon.leadingCoeff, C_1, mul_one] at hg
  refine ⟨-g.coeff 1, ?_⟩
  have := congrArg (fun p => p.coeff 1) hg
  simp only [coeff_map, eq_intCast, hm, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at this
  push_cast
  norm_num at this
  linarith

/-- A scalar `r ∈ ℚ` whose image lies in a subring that is finitely generated as a group is
an integer. -/
theorem int_of_algebraMap_mem {O : Subring A} (hO : O.toAddSubgroup.FG) {r : ℚ}
    (hr : algebraMap ℚ A r ∈ O) : ∃ z : ℤ, (z : ℚ) = r := by
  apply int_of_isIntegral
  have : IsIntegral ℤ (algebraMap ℚ A r) :=
    IsIntegral.of_mem_of_fg (subalgebraOfSubring O)
      ((Submodule.fg_iff_addSubgroup_fg _).mpr hO) _ hr
  exact (isIntegral_algebraMap_iff).mp this

end General

section Clifford

variable {k : ℕ}

/-- The paper's `ℚ[i_1, …, i_k] = (-1, …, -1 / ℚ)`, with `i_j^2 = -1`. -/
abbrev Q1 (k : ℕ) := Clf (fun _ : Fin k => (1 : ℚ))

/-- The Mathlib quadratic form of `Q1 k`: `Q(u) = -∑ u_j^2`. -/
noncomputable abbrev form1 (k : ℕ) := mathlibForm (fun _ : Fin k => (1 : ℚ))

/-- `(c · I)/2 = ½ ∑_j c_j i_j` (with `i_0 = 1`) for an integer vector `c` of length `k + 1`. -/
noncomputable def half (c : Fin (k + 1) → ℤ) : Q1 k :=
  (1 / 2 : ℚ) • ∑ j, (c j : ℚ) • basisVec _ j

theorem form1_apply (u : Fin k → ℚ) : form1 k u = -∑ j, u j * u j := by
  simp [form1, mathlibForm, QuadraticMap.weightedSumSquares_apply]

theorem form1_nonpos (u : Fin k → ℚ) : form1 k u ≤ 0 := by
  rw [form1_apply, neg_nonpos]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem polar_form1_single (u : Fin k → ℚ) (j : Fin k) :
    QuadraticMap.polar (form1 k) u (Pi.single j 1) = -2 * u j := by
  simp only [QuadraticMap.polar, form1_apply, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem gen_eq (j : Fin k) : gen _ j = ι (form1 k) (Pi.single j 1) := rfl

theorem half_eq (c : Fin (k + 1) → ℤ) :
    half c = algebraMap ℚ (Q1 k) ((c 0 : ℚ) / 2) +
      ι (form1 k) (fun j => (c j.succ : ℚ) / 2) := by
  have hu : (fun j : Fin k => (c j.succ : ℚ) / 2) =
      (1 / 2 : ℚ) • ∑ j, (c j.succ : ℚ) • (Pi.single j 1 : Fin k → ℚ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]; ring
  rw [hu, map_smul, map_sum, half, Fin.sum_univ_succ, smul_add]
  simp only [basisVec, Fin.cases_zero, Fin.cases_succ, gen_eq, map_smul]
  rw [Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 2; ring

theorem basisVec_mem {O : Subring (Q1 k)} (hgen : ∀ j, gen _ j ∈ O) (j : Fin (k + 1)) :
    basisVec _ j ∈ O := by
  cases j using Fin.cases with
  | zero => simp [basisVec]
  | succ j => simpa [basisVec] using hgen j

theorem basisVec_mem_Vec (j : Fin (k + 1)) : basisVec (fun _ : Fin k => (1 : ℚ)) j ∈ Vec _ := by
  cases j using Fin.cases with
  | zero => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  | succ j => exact Submodule.mem_sup_right ⟨_, rfl⟩

theorem intSum_mem {O : Subring (Q1 k)} (hgen : ∀ j, gen _ j ∈ O) (e : Fin (k + 1) → ℤ) :
    ∑ j, (e j : ℚ) • basisVec _ j ∈ O := by
  refine O.sum_mem fun j _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact O.zsmul_mem (basisVec_mem hgen j) _

theorem intSum_mem_Vec (e : Fin (k + 1) → ℤ) :
    ∑ j, (e j : ℚ) • basisVec (fun _ : Fin k => (1 : ℚ)) j ∈ Vec _ :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (basisVec_mem_Vec j)

theorem half_mem_Vec (c : Fin (k + 1) → ℤ) : half c ∈ Vec (fun _ : Fin k => (1 : ℚ)) :=
  Submodule.smul_mem _ _ (intSum_mem_Vec c)

/-- If `c ≡ l (mod 2)`, then `(c · I)/2 - (l · I)/2 ∈ ℤ + ℤ i_1 + ⋯ + ℤ i_k`. -/
theorem half_eq_of_congr (c l : Fin (k + 1) → ℤ) (h : ∀ j, (c j : ZMod 2) = l j) :
    ∃ e : Fin (k + 1) → ℤ, half c = half l + ∑ j, (e j : ℚ) • basisVec _ j := by
  have hd : ∀ j, (2 : ℤ) ∣ c j - l j := fun j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h j, sub_self])
  choose e he using hd
  refine ⟨e, ?_⟩
  rw [half, half, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  have hej := he j
  have : (c j : ℚ) = l j + 2 * e j := by exact_mod_cast (by omega : c j = l j + 2 * e j)
  rw [this]; ring

theorem half_mem_of_congr {O : Subring (Q1 k)} (hgen : ∀ j, gen _ j ∈ O)
    {c l : Fin (k + 1) → ℤ} (h : ∀ j, (c j : ZMod 2) = l j) (hl : half l ∈ O) :
    half c ∈ O := by
  obtain ⟨e, he⟩ := half_eq_of_congr c l h
  rw [he]; exact O.add_mem hl (intSum_mem hgen e)

/-- The quadratic relation of a Clifford vector `v = a + ι u`:
`v² - 2a v + (a² - Q(u)) = 0`, i.e. `v² - 2a v + nrd(v) = 0`. -/
theorem vec_quadratic (a : ℚ) (u : Fin k → ℚ) :
    let v := algebraMap ℚ (Q1 k) a + ι (form1 k) u
    v * v - (2 * a) • v + algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u) = 0 := by
  intro v
  have hx := ι_sq_scalar (form1 k) u
  have hc := Algebra.commutes a (ι (form1 k) u)
  simp only [v, Algebra.smul_def, map_sub, map_pow, map_mul, map_ofNat, add_mul, mul_add, hx]
  noncomm_ring
  rw [hc]; abel

/-- The scalar coordinate of an integral Clifford vector is a half-integer. -/
theorem two_mul_scalar_int {O : Subring (Q1 k)} (hO : IsOrder O) {a : ℚ} {u : Fin k → ℚ}
    (hv : algebraMap ℚ (Q1 k) a + ι (form1 k) u ∈ O) : ∃ z : ℤ, (z : ℚ) = 2 * a := by
  by_cases hs : algebraMap ℚ (Q1 k) a + ι (form1 k) u ∈ (algebraMap ℚ (Q1 k)).range
  · obtain ⟨r, hr⟩ := hs
    have hι : ι (form1 k) u = algebraMap ℚ (Q1 k) (r - a) := by rw [map_sub, hr]; abel
    have h1 : algebraMap ℚ (Q1 k) (form1 k u) = algebraMap ℚ (Q1 k) ((r - a) ^ 2) := by
      rw [← ι_sq_scalar, hι, ← map_mul, sq]
    have h2 := (algebraMap ℚ (Q1 k)).injective h1
    have h3 : r - a = 0 := by nlinarith [form1_nonpos u, sq_nonneg (r - a)]
    obtain ⟨z, hz⟩ := int_of_algebraMap_mem hO.1 (hr ▸ hv)
    exact ⟨2 * z, by push_cast; rw [hz]; linarith⟩
  · have hw : IsIntegral ℤ (algebraMap ℚ (Q1 k) a + ι (form1 k) u) :=
      IsIntegral.of_mem_of_fg (subalgebraOfSubring O)
        ((Submodule.fg_iff_addSubgroup_fg _).mpr hO.1) _ hv
    exact trace_int_of_quadratic hw (vec_quadratic a u) hs

/-- The `i_j`-coordinates of an integral Clifford vector are half-integers. -/
theorem two_mul_coord_int {O : Subring (Q1 k)} (hO : IsOrder O) (hgen : ∀ j, gen _ j ∈ O)
    {a : ℚ} {u : Fin k → ℚ} (hv : algebraMap ℚ (Q1 k) a + ι (form1 k) u ∈ O) (j : Fin k) :
    ∃ z : ℤ, (z : ℚ) = 2 * u j := by
  obtain ⟨z0, hz0⟩ := two_mul_scalar_int hO hv
  set v := algebraMap ℚ (Q1 k) a + ι (form1 k) u
  set g := ι (form1 k) (Pi.single j 1 : Fin k → ℚ)
  have hg : g ∈ O := hgen j
  have key : algebraMap ℚ (Q1 k) (-2 * u j) = v * g + g * v - (z0 : Q1 k) * g := by
    have h1 := ι_mul_ι_add_swap (Q := form1 k) u (Pi.single j 1)
    rw [polar_form1_single] at h1
    have hc := Algebra.commutes a g
    rw [← h1, ← map_intCast (algebraMap ℚ (Q1 k)), hz0]
    simp only [v, add_mul, mul_add, map_mul, map_ofNat]
    noncomm_ring
    rw [hc]; abel
  have hmem : algebraMap ℚ (Q1 k) (-2 * u j) ∈ O := by
    rw [key]
    exact O.sub_mem (O.add_mem (O.mul_mem hv hg) (O.mul_mem hg hv))
      (O.mul_mem (intCast_mem O z0) hg)
  obtain ⟨z, hz⟩ := int_of_algebraMap_mem hO.1 hmem
  exact ⟨-z, by push_cast; rw [hz]; ring⟩

/-- Every integral Clifford vector is `(c · I)/2` for an integer vector `c`. -/
theorem exists_half_of_mem {O : Subring (Q1 k)} (hO : IsOrder O) (hgen : ∀ j, gen _ j ∈ O)
    {v : Q1 k} (hv : v ∈ vecO O) : ∃ c : Fin (k + 1) → ℤ, v = half c := by
  obtain ⟨hvO, hvV⟩ := hv
  obtain ⟨y, hy, x, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hvV
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← Algebra.algebraMap_eq_smul_one] at hvO ⊢
  obtain ⟨z0, hz0⟩ := two_mul_scalar_int hO hvO
  choose z hz using two_mul_coord_int hO hgen hvO
  refine ⟨Fin.cons z0 z, ?_⟩
  rw [half_eq]
  simp only [Fin.cons_zero, Fin.cons_succ, hz0, hz]
  congr 2
  · ring
  · ext j; ring

/-- The `0/1` lift `ℤ`-vector of a binary word. -/
def lift {m : ℕ} (c : Fin m → ZMod 2) : Fin m → ℤ := fun j => ((c j).val : ℤ)

theorem lift_cast {m : ℕ} (c : Fin m → ZMod 2) (j : Fin m) : ((lift c j : ℤ) : ZMod 2) = c j := by
  simp [lift]

theorem weight_eq_sum {m : ℕ} (c : Fin m → ZMod 2) :
    (weight c : ℚ) = ∑ j, ((lift c j : ℤ) : ℚ) ^ 2 := by
  have h : ∀ x : ZMod 2, (((x.val : ℕ) : ℤ) : ℚ) ^ 2 = if x ≠ 0 then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have h1 := ZMod.val_lt x
      have h2 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
      have : x.val = 1 := by omega
      simp [hx, this]
  simp only [lift, h, weight]
  rw [Finset.sum_boole]

/-- Integrality of the reduced norm: if `(c · I)/2 ∈ O` for the `0/1` lift of `c`, then
`4 ∣ wt(c)`. -/
theorem four_dvd_weight {O : Subring (Q1 k)} (hO : IsOrder O) (c : Fin (k + 1) → ZMod 2)
    (hc : half (lift c) ∈ O) : 4 ∣ weight c := by
  set l := lift c
  set a : ℚ := (l 0 : ℚ) / 2
  set u : Fin k → ℚ := fun j => (l j.succ : ℚ) / 2
  have hv : half l = algebraMap ℚ (Q1 k) a + ι (form1 k) u := half_eq l
  have hq : (algebraMap ℚ (Q1 k) a + ι (form1 k) u) * (algebraMap ℚ (Q1 k) a + ι (form1 k) u)
      - (2 * a) • (algebraMap ℚ (Q1 k) a + ι (form1 k) u)
      + algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u) = 0 := vec_quadratic a u
  set v := algebraMap ℚ (Q1 k) a + ι (form1 k) u
  have hvO : v ∈ O := hv ▸ hc
  have h2a : algebraMap ℚ (Q1 k) (2 * a) = (l 0 : Q1 k) := by
    rw [← map_intCast (algebraMap ℚ (Q1 k))]; congr 1; simp only [a]; ring
  have hprod : v * (algebraMap ℚ (Q1 k) (2 * a) - v) =
      algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u) := by
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
    calc (2 * a) • v - v * v
        = -(v * v - (2 * a) • v + algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u))
          + algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u) := by abel
      _ = _ := by rw [hq, neg_zero, zero_add]
  have hmem : algebraMap ℚ (Q1 k) (a ^ 2 - form1 k u) ∈ O := by
    rw [← hprod, h2a]; exact O.mul_mem hvO (O.sub_mem (intCast_mem O _) hvO)
  obtain ⟨z, hz⟩ := int_of_algebraMap_mem hO.1 hmem
  have hN : a ^ 2 - form1 k u = (weight c : ℚ) / 4 := by
    rw [form1_apply, weight_eq_sum, Fin.sum_univ_succ]
    simp only [a, u]
    rw [sub_neg_eq_add, add_div, Finset.sum_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have : (weight c : ℤ) = 4 * z := by
    have h' : (weight c : ℚ) = 4 * z := by rw [hz, hN]; ring
    exact_mod_cast h'
  have h4 : ((4 : ℕ) : ℤ) ∣ (weight c : ℤ) := ⟨z, by exact_mod_cast this⟩
  exact Int.natCast_dvd_natCast.mp h4

/-- `c ↦ (c · I)/2` as an additive map. -/
noncomputable def halfHom : (Fin (k + 1) → ℤ) →+ Q1 k where
  toFun := half
  map_zero' := by simp [half]
  map_add' c c' := by simp [half, add_smul, Finset.sum_add_distrib, smul_add]

/-- Reduction modulo `2`, `ℤ^{k+1} → 𝔽_2^{k+1}`. -/
def red : (Fin (k + 1) → ℤ) →+ (Fin (k + 1) → ZMod 2) :=
  AddMonoidHom.pi fun j => (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) j)

theorem red_apply (c : Fin (k + 1) → ℤ) (j : Fin (k + 1)) : red c j = (c j : ZMod 2) := rfl

/-- The code of `O`: `C = {c mod 2 : (c · I)/2 ∈ O}`. -/
noncomputable def code (O : Subring (Q1 k)) : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2 ((O.toAddSubgroup.comap halfHom).map red)

theorem mem_code {O : Subring (Q1 k)} {c : Fin (k + 1) → ZMod 2} :
    c ∈ code O ↔ ∃ x : Fin (k + 1) → ℤ, half x ∈ O ∧ ∀ j, (x j : ZMod 2) = c j := by
  simp only [code, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, fun j => rfl⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, funext h⟩

theorem half_lift_mem {O : Subring (Q1 k)} (hgen : ∀ j, gen _ j ∈ O)
    {c : Fin (k + 1) → ZMod 2} (hc : c ∈ code O) : half (lift c) ∈ O := by
  obtain ⟨x, hx, h⟩ := mem_code.mp hc
  exact half_mem_of_congr hgen (fun j => by rw [lift_cast, h]) hx

/-- **`lem:order-to-code`** (auto tex, `cliff-revised-revision-01-auto.tex`, lines 3441–3448).

> For every order `𝒪` in `ℚ[i_1,…,i_{n-1}]` containing all the `i_j`, we have
> `Vec(𝒪) = ½ Λ_C` for some doubly even binary code of length `n`. More precisely, if
> `v ∈ Vec(𝒪)` then `v = (c_0 + c_1 i_1 + ⋯ + c_{n-1} i_{n-1})/2` where `c_j ∈ ℤ`.
> Moreover, `Vec(𝒪)` is generated by `ℤ + ℤ i_1 + ⋯ + ℤ i_{n-1}` together with the vectors
> `(c·I)/2` for `c ∈ C`, where `C ⊆ {0,1}^n = 𝔽_2^n` is a doubly even code.

Here `Λ_C = {c ∈ ℤ^n : c mod 2 ∈ C}` (the preimage of `C`, auto tex line 3436), `I = (i_0,…,i_{n-1})`
with `i_0 = 1` (`basisVec`), and `Vec(𝒪) = 𝒪 ∩ Vec` (`vecO`). The four conjuncts are:
(1) `C` is doubly even; (2) `Vec(𝒪) = ½ Λ_C`; (3) every `v ∈ Vec(𝒪)` is `(c·I)/2` with
`c ∈ ℤ^n`; (4) `Vec(𝒪)` is the additive group generated by
`ℤ + ℤ i_1 + ⋯ + ℤ i_{n-1}` and the `(c·I)/2`, `c ∈ C` (identified with its `0/1` lift).

Conventions and divergences:
* The paper's `n` is `k + 1`; the algebra `ℚ[i_1,…,i_k] = (-1,…,-1 / ℚ)` is
  `Clf (fun _ => 1)` (Mathlib's `CliffordAlgebra` of `-∑ x_j^2`, so `i_j^2 = -1`).
* "Order" is `CliffAuto.Orders.IsOrder` (f.g. `ℤ`-module generating the algebra over `ℚ`);
  only the finite generation is used. "Containing all the `i_j`" is `hgen`.
* No divergence in the statement. The proof is the paper's for the trace bound
  (`2 a_j ∈ ℤ`, via Gauss's lemma on the minimal polynomial of `v`, and then
  `v i_j + i_j v = 2a_0 i_j - 2a_j`) and for double evenness (`nrd(v) = v(c_0 - v) ∈ 𝒪 ∩ ℚ = ℤ`
  with `nrd((c·I)/2) = wt(c)/4` for the `0/1` lift); it does not use the `γ_S` basis.
-/
theorem order_to_code_full {O : Subring (Q1 k)} (hO : IsOrder O) (hgen : ∀ j, gen _ j ∈ O) :
    ∃ C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2),
      (∀ c ∈ C, 4 ∣ weight c) ∧
      vecO O = {v | ∃ c : Fin (k + 1) → ℤ, (fun j => (c j : ZMod 2)) ∈ C ∧
        v = (1 / 2 : ℚ) • ∑ j, (c j : ℚ) • basisVec _ j} ∧
      (∀ v ∈ vecO O, ∃ c : Fin (k + 1) → ℤ, v = (1 / 2 : ℚ) • ∑ j, (c j : ℚ) • basisVec _ j) ∧
      (((AddSubgroup.closure
          (Set.range (fun e : Fin (k + 1) → ℤ => ∑ j, (e j : ℚ) • basisVec _ j) ∪
            (fun c : Fin (k + 1) → ZMod 2 =>
              (1 / 2 : ℚ) • ∑ j, (((c j).val : ℤ) : ℚ) • basisVec _ j) '' (C : Set _)) :
          AddSubgroup (Q1 k)) : Set (Q1 k)) = vecO O) := by
  refine ⟨code O, fun c hc => four_dvd_weight hO c (half_lift_mem hgen hc), ?_,
    fun v hv => exists_half_of_mem hO hgen hv, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := exists_half_of_mem hO hgen hv
      exact ⟨c, mem_code.mpr ⟨c, hc ▸ hv.1, fun j => rfl⟩, hc⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, hx, h⟩ := mem_code.mp hc
      exact ⟨half_mem_of_congr hgen (fun j => (h j).symm) hx, half_mem_Vec c⟩
  · apply Set.Subset.antisymm
    · intro x hx
      refine (AddSubgroup.closure_le (O.toAddSubgroup ⊓ (Vec _).toAddSubgroup)).mpr ?_ hx
      rintro y (⟨e, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨intSum_mem hgen e, intSum_mem_Vec e⟩
      · exact ⟨half_lift_mem hgen hc, half_mem_Vec _⟩
    · intro v hv
      obtain ⟨c, rfl⟩ := exists_half_of_mem hO hgen hv
      set r : Fin (k + 1) → ZMod 2 := fun j => (c j : ZMod 2)
      have hr : r ∈ code O := mem_code.mpr ⟨c, hv.1, fun j => rfl⟩
      obtain ⟨e, he⟩ := half_eq_of_congr c (lift r) (fun j => (lift_cast r j).symm)
      rw [he]
      exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure (Or.inr ⟨r, hr, rfl⟩))
        (AddSubgroup.subset_closure (Or.inl ⟨e, rfl⟩))

end Clifford

end CliffAuto.Orders.OrderToCode

