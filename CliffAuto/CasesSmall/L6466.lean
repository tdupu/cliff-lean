import CliffAuto.CasesSmall.Hamilton
import CliffAuto.Domains.FundamentalDomain

/-!
# `L6466-theorem`: the fundamental domain of `Γ_∞` in `V_3` for the Hurwitz order

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
theorem at L6466-6468 (§`S:hurwitz`, "Fundamental Domain for `Γ_∞`"), proof L6469-6478:

"The fundamental domain for `Γ_∞` in `V_3` can be described as the collection `F` of
`x + yi + zj` where `z ∈ [0,1/2]` and `0 ≤ x ≤ z` and `0 ≤ |y| ≤ z`."

Here `Γ = PSL_2(𝒪_3)`, `𝒪_3` the Hurwitz order of `(-1,-1/ℚ)`.

Main declarations: `gammaInf` (`Γ_∞`), `mob` (its action on `V_3`), `F`, `Fint`,
`L6466_theorem`.

## Model and conventions

* The Clifford algebra `(-1,-1/ℚ)` and `𝒪_3` are the quaternion model of
  `CasesSmall/Hamilton.lean`: `ℍ[ℚ]` with `i₁ = i`, `i₂ = j`, and `InO3` (all coordinates in
  `ℤ`, or all in `ℤ + 1/2`). The reversion `*` is `CasesSmall.rev`.
* `V_3 = ℝ + ℝ i + ℝ j` is `ℝ × ℝ × ℝ` (`P3`), the point `(x, y, z)` being `x + yi + zj`;
  it sits in `ℍ[ℝ]` through `toH`.
* `Γ_∞` (`gammaInf`) is the set of matrices `τ_s σ_t` with `τ_s = (1 s; 0 1)`,
  `σ_t = (t 0; 0 t^{*-1})`, `s ∈ Vec(𝒪_3)` (`InO3 s`, `k`-part `0`) and `t ∈ 𝒪_3^×`
  (`InO3 t` with an inverse in `𝒪_3`). This is the description of the stabilizer given by
  `lem:stabilizer-of-infinity` (L4617), formalized abstractly in `Domains/Stabilizer.lean`
  (`mem_stab_iff`).
* `Γ_∞` acts on `V_3` by the Möbius map `v ↦ (av + b)(cv + d)^{-1}` (`mob`); for `τ_s σ_t`
  this is `v ↦ t v t^* + s` (`mob_tau_sigma`).
* "Fundamental domain" is `defn:fundamentalDomain` (L5038-5044), through
  `IsOpenFundamentalDomain` of `Domains/FundamentalDomain.lean`, with `E = V_3`. The
  printed `F` is closed; the theorem is read as: `F°` is an open fundamental domain, and
  `F = closure F°`. An element of `Γ = PSL_2` is the identity when its matrix is `±1`.

## Divergences

* `Γ_∞` is taken in the `τ_s σ_t` form of `lem:stabilizer-of-infinity`, not rederived inside
  the quaternion model from "`g ∈ SL_2(𝒪_3)`, `g ∞ = ∞`" (the abstract derivation is
  `Domains/Stabilizer.lean`). The Clifford-group condition on `t` is not imposed: all 24
  units of `𝒪_3` preserve `V_3` under `v ↦ t v t^*` (`rot_mem_V`).
* The coordinates of `F` are taken in `ℝ` (`V_3` real), the order in `ℍ[ℚ]`; the coefficients
  are cast along `castQ : ℍ[ℚ] → ℍ[ℝ]`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CasesSmall.L6466

open CasesSmall CasesSmall.Hamilton.Hurwitz Filter Topology
open scoped Quaternion

/-- `V_3 = ℝ + ℝ i + ℝ j`, in coordinates `(x, y, z) ↦ x + yi + zj`. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- The inclusion `ℍ[ℚ] → ℍ[ℝ]`. -/
def castQ (x : ℍ[ℚ]) : ℍ[ℝ] := ⟨x.re, x.imI, x.imJ, x.imK⟩

theorem castQ_mul (x y : ℍ[ℚ]) : castQ (x * y) = castQ x * castQ y := by
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [castQ, QuaternionAlgebra.mk_mul_mk]
  ext <;> push_cast <;> ring

theorem castQ_one : castQ 1 = 1 := by
  ext <;> simp [castQ]

theorem castQ_zero : castQ 0 = 0 := by
  ext <;> simp [castQ]

theorem rev_one : rev (1 : ℍ[ℚ]) = 1 := by
  ext <;> simp [rev]

/-- `x + yi + zj ∈ ℍ[ℝ]`. -/
def toH (v : P3) : ℍ[ℝ] := ⟨v.1, v.2.1, v.2.2, 0⟩

/-- The `V_3`-coordinates `(re, i, j)` of a quaternion. -/
def ofH (w : ℍ[ℝ]) : P3 := (w.re, w.imI, w.imJ)

theorem ofH_add (a b : ℍ[ℝ]) : ofH (a + b) = ofH a + ofH b := rfl

/-- `τ_s = (1 s; 0 1)`. -/
def tauQ (s : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![1, s; 0, 1]

/-- `σ_t = (t 0; 0 t^{*-1})`, with `t^{*-1} = (t⁻¹)^*`. -/
def sigmaQ (t : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) ℍ[ℚ] := !![t, 0; 0, rev t⁻¹]

/-- `Γ_∞ ⊂ PSL_2(𝒪_3)`, through its representing matrices `τ_s σ_t`, `s ∈ Vec(𝒪_3)`,
`t ∈ 𝒪_3^×` (`lem:stabilizer-of-infinity`, L4617). -/
def gammaInf : Set (Matrix (Fin 2) (Fin 2) ℍ[ℚ]) :=
  {g | ∃ s t : ℍ[ℚ], InO3 s ∧ s.imK = 0 ∧ InO3 t ∧ (∃ y, InO3 y ∧ t * y = 1) ∧
    g = tauQ s * sigmaQ t}

/-- The Möbius action `v ↦ (av + b)(cv + d)^{-1}` of `g = (a b; c d)` on `V_3`. -/
noncomputable def mob (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ]) (v : P3) : P3 :=
  ofH ((castQ (g 0 0) * toH v + castQ (g 0 1)) * (castQ (g 1 0) * toH v + castQ (g 1 1))⁻¹)

/-- The identity of `PSL_2`: `g = ±1`. -/
def IsPMOne (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ]) : Prop := g = 1 ∨ g = -1

/-- `v ↦ t v t^*`. -/
def rot (t : ℍ[ℚ]) (v : P3) : P3 := ofH (castQ t * toH v * castQ (rev t))

/-- The printed set `F` (L6467). -/
def F : Set P3 :=
  {p | p.2.2 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ 0 ≤ |p.2.1| ∧ |p.2.1| ≤ p.2.2}

/-- The interior of `F`. -/
def Fint : Set P3 := {p | 0 < p.1 ∧ p.1 < p.2.2 ∧ |p.2.1| < p.2.2 ∧ p.2.2 < 1 / 2}

/-- For `t ≠ 0`, `τ_s σ_t` acts by `v ↦ t v t^* + s`. -/
theorem mob_tau_sigma (s t : ℍ[ℚ]) (ht : t ≠ 0) (v : P3) :
    mob (tauQ s * sigmaQ t) v = rot t v + ofH (castQ s) := by
  have hm : tauQ s * sigmaQ t = !![t, s * rev t⁻¹; 0, rev t⁻¹] := by
    simp [tauQ, sigmaQ]
  have hd : castQ (rev t⁻¹) * castQ (rev t) = 1 := by
    rw [← castQ_mul, ← rev_mul, mul_inv_cancel₀ ht, rev_one, castQ_one]
  simp only [mob, hm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, castQ_zero, zero_mul,
    zero_add]
  rw [inv_eq_of_mul_eq_one_right hd, castQ_mul, add_mul, mul_assoc (castQ s), hd, mul_one,
    ofH_add, rot]

/-! ### The set `F` -/

theorem mem_F_iff (p : P3) :
    p ∈ F ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ -p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 2 := by
  simp only [F, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3, -, h4, h5⟩
    exact ⟨h2, h3, h4, h5, h1⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨by linarith, h5⟩, h1, h2, abs_nonneg _, h3, h4⟩

theorem isOpen_Fint : IsOpen Fint := by
  have : Fint = {p : P3 | 0 < p.1} ∩ {p | p.1 < p.2.2} ∩ {p | |p.2.1| < p.2.2} ∩
      {p | p.2.2 < 1 / 2} := by
    ext p; simp [Fint, and_assoc]
  rw [this]
  refine (((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter (isOpen_lt ?_ ?_)).inter
    (isOpen_lt ?_ ?_) <;> fun_prop

theorem Fint_subset_F : Fint ⊆ F := by
  rintro p ⟨h1, h2, h3, h4⟩
  rw [mem_F_iff]
  obtain ⟨h5, h6⟩ := abs_lt.mp h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem isClosed_F : IsClosed F := by
  have : F = {p : P3 | 0 ≤ p.1} ∩ {p | p.1 ≤ p.2.2} ∩ {p | -p.2.2 ≤ p.2.1} ∩
      {p | p.2.1 ≤ p.2.2} ∩ {p | p.2.2 ≤ 1 / 2} := by
    ext p; rw [mem_F_iff]; simp [and_assoc]
  rw [this]
  refine ((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_) <;> fun_prop

/-- A point of `interior F` can be moved a little in any direction inside `F`. -/
theorem exists_add_smul_mem {p : P3} (hp : p ∈ interior F) (e : P3) :
    ∃ δ : ℝ, 0 < δ ∧ p + δ • e ∈ F := by
  have hc : Continuous fun s : ℝ => p + s • e := by fun_prop
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • e ∈ F := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by positivity, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem interior_F : interior F = Fint := by
  apply le_antisymm
  · intro p hp
    obtain ⟨d1, hd1, h1⟩ := exists_add_smul_mem hp (-1, 0, 0)
    obtain ⟨d2, hd2, h2⟩ := exists_add_smul_mem hp (1, 0, 0)
    obtain ⟨d3, hd3, h3⟩ := exists_add_smul_mem hp (0, 1, 0)
    obtain ⟨d4, hd4, h4⟩ := exists_add_smul_mem hp (0, -1, 0)
    obtain ⟨d5, hd5, h5⟩ := exists_add_smul_mem hp (0, 0, 1)
    rw [mem_F_iff] at h1 h2 h3 h4 h5
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, mul_neg] at h1 h2 h3 h4 h5
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
    obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := h2
    obtain ⟨h3a, h3b, h3c, h3d, h3e⟩ := h3
    obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := h4
    obtain ⟨h5a, h5b, h5c, h5d, h5e⟩ := h5
    refine ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  · exact interior_maximal Fint_subset_F isOpen_Fint

theorem closure_Fint : closure Fint = F := by
  apply le_antisymm
  · exact closure_minimal Fint_subset_F isClosed_F
  · intro p hp
    rw [mem_F_iff] at hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    let c : P3 := (1 / 8, 0, 1 / 4)
    have hc : Continuous fun s : ℝ => p + s • (c - p) := by fun_prop
    have ht : Tendsto (fun s : ℝ => p + s • (c - p)) (𝓝[>] 0) (𝓝 p) := by
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    simp only [Fint, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, c]
    have hu : 0 < 1 - s := by linarith
    refine ⟨?_, ?_, abs_lt.mpr ⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_nonneg hu.le h1]
    · nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h2)]
    · nlinarith [mul_nonneg hu.le (show 0 ≤ p.2.2 + p.2.1 by linarith)]
    · nlinarith [mul_nonneg hu.le (show 0 ≤ p.2.2 - p.2.1 by linarith)]
    · nlinarith [mul_nonneg hu.le (show 0 ≤ 1 / 2 - p.2.2 by linarith)]

/-! ### The rotations `v ↦ t v t^*` -/

/-- Normalizes `rot t v` for an explicit `t`. -/
macro "rot_simp" : tactic => `(tactic| (
  simp only [rot, castQ, toH, ofH, rev_mk, QuaternionAlgebra.mk_mul_mk, Prod.mk.injEq]
  <;> push_cast <;> ring_nf))

/-- Each unit `t ∈ 𝒪_3^×` maps `V_3` to itself under `v ↦ t v t^*` (so `rot`, which reads off
the `V_3`-coordinates, loses nothing, and `t` lies in the Clifford group's action on `V_3`). -/
theorem rot_mem_V (t : ℍ[ℚ]) (ht : t ∈ unitList) (v : P3) :
    (castQ t * toH v * castQ (rev t)).imK = 0 := by
  obtain ⟨x, y, z⟩ := v
  simp only [unitList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [castQ, toH, rev_mk, QuaternionAlgebra.mk_mul_mk]
    push_cast
    ring

theorem int_eq_zero {a : ℤ} (h1 : (a : ℝ) < 1) (h2 : -1 < (a : ℝ)) : a = 0 := by
  have h1' : a < 1 := by exact_mod_cast h1
  have h2' : -1 < a := by exact_mod_cast h2
  omega

set_option maxHeartbeats 1000000 in
/-- Disjointness: if `t v t^* + s` and `v` both lie in `F°`, with `t ∈ 𝒪_3^×` and
`s ∈ ℤ³`, then `t = ±1` and `s = 0`. -/
theorem disjoint_aux (t : ℍ[ℚ]) (ht : t ∈ unitList) (a b c : ℤ) (p : P3) (hp : p ∈ Fint)
    (h : rot t p + ((a : ℝ), (b : ℝ), (c : ℝ)) ∈ Fint) :
    (t = 1 ∨ t = -1) ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [Fint, Set.mem_ofPred_eq] at hp h
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hp3
  simp only [unitList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rot, castQ, toH, ofH, rev_mk, QuaternionAlgebra.mk_mul_mk, Prod.mk_add_mk] at h
    push_cast at h
    ring_nf at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
    have hc : c = 0 := int_eq_zero (by linarith) (by linarith)
    have ha : a = 0 := int_eq_zero (by linarith) (by linarith)
    have hb : b = 0 := int_eq_zero (by linarith) (by linarith)
    subst ha hb hc
    simp only [Int.cast_zero, add_zero] at h1 h2 h3a h3b h4
    first
      | (exfalso; linarith)
      | exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
      | (refine ⟨Or.inr ?_, rfl, rfl, rfl⟩; ext <;> simp)

/-- Every point of the cube `[-1/2, 1/2]³` is `t y t^*` with `t ∈ 𝒪_3^×` and `y ∈ F`
(the twelve cases of the proof, L6472-6477: the largest coordinate is moved to the `z` slot by
a cyclic permutation, then two signs are flipped). -/
theorem cover_cube (a b c : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hc : |c| ≤ 1 / 2) :
    ∃ t ∈ unitList, ∃ y ∈ F, rot t y = (a, b, c) := by
  have la := abs_le.mp ha; have lb := abs_le.mp hb; have lc := abs_le.mp hc
  have ra := le_abs_self a; have rb := le_abs_self b; have rc := le_abs_self c
  have na := neg_abs_le a; have nb := neg_abs_le b; have nc := neg_abs_le c
  have hmax : (|a| ≤ |c| ∧ |b| ≤ |c|) ∨ (|b| ≤ |a| ∧ |c| ≤ |a|) ∨ (|c| ≤ |b| ∧ |a| ≤ |b|) := by
    rcases le_total |a| |c| with h1 | h1 <;> rcases le_total |b| |c| with h2 | h2 <;>
      rcases le_total |a| |b| with h3 | h3
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases hmax with ⟨u1, u2⟩ | ⟨u1, u2⟩ | ⟨u1, u2⟩
  all_goals have v1 := abs_le.mp u1; have v2 := abs_le.mp u2
  · -- `c` has the largest absolute value
    rcases le_total 0 c with hm | hm <;> rcases le_total 0 a with h1 | h1
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨1, 0, 0, 0⟩, by norm_num [unitList], (a, b, c), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨0, 1, 0, 0⟩, by norm_num [unitList], (-a, -b, c), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨0, 0, 0, 1⟩, by norm_num [unitList], (a, -b, -c), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨0, 0, 1, 0⟩, by norm_num [unitList], (-a, b, -c), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
  · -- `a` has the largest absolute value
    rcases le_total 0 a with hm | hm <;> rcases le_total 0 b with h1 | h1
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨1/2, 1/2, -1/2, 1/2⟩, by norm_num [unitList], (b, c, a), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨1/2, -1/2, -1/2, -1/2⟩, by norm_num [unitList], (-b, -c, a), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨1/2, 1/2, 1/2, -1/2⟩, by norm_num [unitList], (b, -c, -a), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨1/2, -1/2, 1/2, 1/2⟩, by norm_num [unitList], (-b, c, -a), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
  · -- `b` has the largest absolute value
    rcases le_total 0 b with hm | hm <;> rcases le_total 0 c with h1 | h1
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨1/2, -1/2, 1/2, -1/2⟩, by norm_num [unitList], (c, a, b), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonneg hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨1/2, 1/2, -1/2, -1/2⟩, by norm_num [unitList], (-c, -a, b), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonneg h1
      refine ⟨⟨1/2, 1/2, 1/2, 1/2⟩, by norm_num [unitList], (c, -a, -b), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp
    · have e1 := abs_of_nonpos hm; have e2 := abs_of_nonpos h1
      refine ⟨⟨1/2, -1/2, -1/2, 1/2⟩, by norm_num [unitList], (-c, a, -b), ?_, ?_⟩
      · rw [mem_F_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · rot_simp; simp

/-! ### The theorem -/

theorem ofH_castQ_int (a b c : ℤ) :
    ofH (castQ ⟨(a : ℚ), (b : ℚ), (c : ℚ), 0⟩) = ((a : ℝ), (b : ℝ), (c : ℝ)) := by
  simp [ofH, castQ]

theorem ne_zero_of_unit {t : ℍ[ℚ]} (h : ∃ y, InO3 y ∧ t * y = 1) : t ≠ 0 := by
  rintro rfl
  obtain ⟨y, -, hy⟩ := h
  simp at hy

theorem tau_sigma_pm_one {t : ℍ[ℚ]} (ht : t = 1 ∨ t = -1) :
    IsPMOne (tauQ ⟨((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), 0⟩ * sigmaQ t) := by
  have h0 : (⟨((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), ((0 : ℤ) : ℚ), 0⟩ : ℍ[ℚ]) = 0 := by
    ext <;> simp
  have hneg : rev (-1 : ℍ[ℚ]) = -1 := by ext <;> simp [rev]
  rw [h0]
  rcases ht with rfl | rfl
  · left
    simp [tauQ, sigmaQ, rev_one, Matrix.one_fin_two]
  · right
    simp [tauQ, sigmaQ, hneg, Matrix.one_fin_two]

/-- **`L6466-theorem`** (unlabelled theorem, `cliff-revised-revision-01-auto.tex` L6466-6468).

"The fundamental domain for `Γ_∞` in `V_3` can be described as the collection `F` of
`x + yi + zj` where `z ∈ [0,1/2]` and `0 ≤ x ≤ z` and `0 ≤ |y| ≤ z`."

Formalized as: the interior `F°` of `F` is an open fundamental domain for the action of
`Γ_∞ ⊂ PSL_2(𝒪_3)` on `V_3` (`defn:fundamentalDomain`, L5038, with `E = V_3`), `F` is its
closure, and `F° = {0 < x < z, |y| < z, z < 1/2}`.

Divergences (module docstring): `Γ_∞` is given in the form `τ_s σ_t` of
`lem:stabilizer-of-infinity` (`s ∈ Vec(𝒪_3)`, `t ∈ 𝒪_3^×`) in the quaternion model of
`CasesSmall/Hamilton.lean`, without the Clifford-group condition on `t` (satisfied by all 24
units); the printed closed `F` is read as the closure of an open fundamental domain. -/
theorem L6466_theorem :
    CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain (Set.univ : Set P3) gammaInf
        mob IsPMOne (interior F) ∧
      closure (interior F) = F ∧ interior F = Fint := by
  rw [interior_F, closure_Fint]
  refine ⟨⟨isOpen_Fint, Set.subset_univ _, fun _ _ _ _ => trivial, ?_, ?_⟩, rfl, rfl⟩
  · intro x _
    obtain ⟨t, ht, y, hy, hrot⟩ := cover_cube (x.1 - round x.1) (x.2.1 - round x.2.1)
      (x.2.2 - round x.2.2) (abs_sub_round _) (abs_sub_round _) (abs_sub_round _)
    have htu := (units_O3 t).mpr ht
    refine ⟨tauQ ⟨(round x.1 : ℚ), (round x.2.1 : ℚ), (round x.2.2 : ℚ), 0⟩ * sigmaQ t,
      ⟨_, t, ⟨round x.1, round x.2.1, round x.2.2, 0, Or.inl (by simp)⟩, rfl, htu.1, htu.2, rfl⟩,
      y, ⟨by rw [closure_Fint]; exact hy, trivial⟩, ?_⟩
    rw [mob_tau_sigma _ _ (ne_zero_of_unit htu.2), hrot, ofH_castQ_int]
    obtain ⟨x1, x2, x3⟩ := x
    simp
  · rintro γ ⟨s, t, hs, hsk, htO, htu, rfl⟩ d hd hγ
    obtain ⟨a, b, c, rfl⟩ := vec_O3 s hs hsk
    rw [mob_tau_sigma _ _ (ne_zero_of_unit htu), ofH_castQ_int] at hγ
    obtain ⟨ht1, rfl, rfl, rfl⟩ :=
      disjoint_aux t ((units_O3 t).mp ⟨htO, htu⟩) a b c d hd hγ
    exact tau_sigma_pm_one ht1

end CasesSmall.L6466
