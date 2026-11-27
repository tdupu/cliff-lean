import CliffAuto.Mobius.Inverses
import CliffAuto.Clifford.Generation
import CliffAuto.Clifford.GLGroup

/-!
# `lem:affine-moebius`: an affine Möbius matrix lies in `GL₂(C_n)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`lem:affine-moebius`, line 3968 (§`sec:mobius`):

> If `c = 0`, then `a, d ∈ C_n^×`, `b ∈ C_n^× ∪ {0}` and `g ∈ GL₂(C_n)`.

Here `g = (a b; c d) ∈ M₂(C_n)` is as in `def:moebius`, in the weakest sense fixed before
`lem:inverses` (`IsMoebiusMatrix`, from `CliffAuto/Mobius/Inverses.lean`).

Main result: `affine_moebius`.

The proof follows the tex. `d` is invertible because `D_n ≠ ∅`; `lem:inverses` gives
`d^* a = Δ`, so `a = Δ f` with `f = (d^*)^{-1}`; the formula `g_m(x) - g_m(0) = Δ f x f^*`
gives `f V_m f^* ⊆ V_m` for `m = n` and `m = n + 1`; for `m = n + 1` and `x = i_n` this gives
`f f̄ ∈ ℝ` (`nrd_scalar_of_step`, read off through the auxiliary representation
`psi : C_{n+1} → M₂(C_n)` of `Inverses.lean`, in place of the tex's decomposition
`C_{n+1} = C_n ⊕ i_n C_n`). So `f` is in the Clifford group. Closure of the Clifford group
of `C_n` under inverses and under `x ↦ x^*` is derived from `lem:generated-by-clifford-vectors`
(`generated_by_clifford_vectors`). Instead of quoting `thm:gl2-short`, which is not formalized
in this workspace, the six conditions of `def:gl2` (`glgGL2`) are checked directly.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.AffineMoebius

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation CliffAuto.Mobius.Inverses

noncomputable section

local instance instInvertibleTwoAM : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

variable {p : ℕ}

/-! ### The Clifford group of `C_n` -/

theorem Q_nondegenerate (p : ℕ) : (Q p).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro m hm
  have h0 := (QuadraticMap.mem_radical_iff'.mp hm).1
  rw [Q_apply] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (m i))).mp h0
  rw [Submodule.mem_bot]
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

theorem Q_anisotropic (p : ℕ) (r : ℝ) (w : W p) (h : r * r + Q p w = 0) : r = 0 ∧ w = 0 := by
  rw [Q_apply] at h
  have hs : 0 ≤ ∑ i, w i * w i := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hr : r * r = 0 := le_antisymm (by linarith [mul_self_nonneg r]) (mul_self_nonneg r)
  have hw : ∑ i, w i * w i = 0 := by linarith [mul_self_nonneg r]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).mp hw
  exact ⟨mul_self_eq_zero.mp hr, funext fun i => mul_self_eq_zero.mp (hall i (Finset.mem_univ i))⟩

theorem mem_closure_of_mem {u : (C p)ˣ} (hu : (u : C p) ∈ cliffordGroup (Q p)) :
    u ∈ Subgroup.closure (vecUnits (Q p)) := by
  have h := generated_by_clifford_vectors (Q p) two_ne_zero (Q_nondegenerate p)
  have : u ∈ {x : (C p)ˣ | (x : C p) ∈ cliffordGroup (Q p)} := hu
  rw [h] at this
  exact this

theorem mem_of_mem_closure {u : (C p)ˣ} (hu : u ∈ Subgroup.closure (vecUnits (Q p))) :
    (u : C p) ∈ cliffordGroup (Q p) := by
  have h := generated_by_clifford_vectors (Q p) two_ne_zero (Q_nondegenerate p)
  have : u ∈ {x : (C p)ˣ | (x : C p) ∈ cliffordGroup (Q p)} := by
    rw [h]; exact hu
  exact this

/-- The Clifford group of `C_n` is closed under inverses. -/
theorem inv_mem_cliffordGroup {u : (C p)ˣ} (hu : (u : C p) ∈ cliffordGroup (Q p)) :
    ((u⁻¹ : (C p)ˣ) : C p) ∈ cliffordGroup (Q p) :=
  mem_of_mem_closure (inv_mem (mem_closure_of_mem hu))

theorem reverse_of_mem_Vec {x : C p} (hx : x ∈ Vec (Q p)) : reverse x = x := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (Q p) x).1 hx
  exact transpose_para (Q p) r w

/-- The Clifford group of `C_n` is closed under `x ↦ x^*`. -/
theorem reverse_mem_cliffordGroup {x : C p} (hx : x ∈ cliffordGroup (Q p)) :
    reverse x ∈ cliffordGroup (Q p) := by
  obtain ⟨u, rfl⟩ := hx.2
  have hcl := mem_closure_of_mem hx
  clear hx
  induction hcl using Subgroup.closure_induction'' with
  | mem x hx' =>
    rw [reverse_of_mem_Vec hx']; exact vecUnit_mem_cliffordGroup (Q p) hx'
  | inv_mem x hx' =>
    have h' := inv_mem_vecUnits (Q p) hx'
    rw [reverse_of_mem_Vec h']; exact vecUnit_mem_cliffordGroup (Q p) h'
  | one => rw [Units.val_one, reverse.map_one]; exact (cliffordGroup (Q p)).one_mem
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, reverse.map_mul]
    exact mul_mem ihy ihx

/-! ### `V_{n+1} ∩ i_n C_n = ℝ i_n` -/

theorem psi_vec (y : E (p + 1)) : psi p (vec (p + 1) y) 0 1 = -(y.2 (Fin.last p)) • 1 := by
  rw [vec_apply, map_add, AlgHom.commutes, psi, lift_ι_apply]
  simp [psiL, Matrix.algebraMap_matrix_apply]

theorem psi_e : psi p (e p) = !![0, -1; 1, 0] := by
  rw [e, psi, lift_ι_apply]
  have h0 : LinearMap.funLeft ℝ ℝ Fin.castSucc (Pi.single (Fin.last p) (1 : ℝ) : W (p + 1)) =
      0 := by
    funext k; simp [LinearMap.funLeft_apply, Fin.castSucc_ne_last]
  ext i j; fin_cases i <;> fin_cases j <;> simp [psiL, h0]

/-- If `z i_n ∈ V_{n+1}` for `z ∈ C_n`, then `z ∈ ℝ` (the tex: `C_{n+1} = C_n ⊕ i_n C_n` and
`V_{n+1} ∩ i_n C_n = ℝ i_n`). -/
theorem scalar_of_step_mul_e {z : C p} {y : E (p + 1)} (h : step p z * e p = vec (p + 1) y) :
    z = algebraMap ℝ (C p) (y.2 (Fin.last p)) := by
  have h1 := congrArg (fun M => psi p M 0 1) h
  simp only [map_mul, psi_step, psi_e, psi_vec] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
  rw [Algebra.algebraMap_eq_smul_one]
  exact h1

theorem vec_mem_Vec (y : E p) : vec p y ∈ Vec (Q p) := by
  rw [vec_apply]; exact add_mem (algebraMap_mem_Vec _ _) (clfι_mem_Vec _ _)

theorem nrd_mem_one_of_mem {x : C p} (hx : x ∈ cliffordMonoid (Q p)) :
    nrd (Q p) x ∈ (1 : Submodule ℝ (C p)) := by
  obtain ⟨⟨r, hr⟩, -⟩ := hx
  rw [hr]; exact Submodule.mem_one.mpr ⟨r, rfl⟩

/-! ### `lem:affine-moebius` -/

/-- **`lem:affine-moebius`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`lem:affine-moebius`, line 3968): if `g = (a b; c d) ∈ M₂(C_n)` is as in `def:moebius` (in the
weakest sense stated before `lem:inverses`, `IsMoebiusMatrix`) and `c = 0`, then
`a, d ∈ C_n^×`, `b ∈ C_n^× ∪ {0}` and `g ∈ GL₂(C_n)`.

Conventions (as in `CliffAuto/Mobius/Inverses.lean`): `C_n` is `C p = Clf (Q p)`, `p = n - 1`;
the Clifford group `C_n^×` is `cliffordGroup (Q p)` (`defn:CliffordGroup`: invertible elements
of the Clifford monoid); `GL₂(C_n)` is `glgGL2 (Q p)` (`def:gl2`, six conditions).

Divergences: none in the statement. In the proof, `thm:gl2-short` is replaced by a direct check
of the six conditions of `def:gl2`, and `C_{n+1} = C_n ⊕ i_n C_n` by the representation
`psi : C_{n+1} → M₂(C_n)`. -/
theorem affine_moebius {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g)
    (hc : g 1 0 = 0) :
    g 0 0 ∈ cliffordGroup (Q p) ∧ g 1 1 ∈ cliffordGroup (Q p) ∧
      (g 0 1 ∈ cliffordGroup (Q p) ∨ g 0 1 = 0) ∧ g ∈ glgGL2 (Q p) := by
  obtain ⟨Δ, hΔ, -, -, -, -, h3, -, h5, h6, -⟩ := inverses_relations hg
  obtain ⟨x0, hx0⟩ := hg.nonempty
  have hx0' : IsUnit (g 1 0 * vec p x0 + g 1 1) := hx0
  rw [hc] at h5 h6 hx0'
  simp only [map_zero, mul_zero, sub_zero, zero_mul, zero_add] at h5 h6 hx0'
  set a := g 0 0 with ha
  set b := g 0 1 with hb
  set d := g 1 1 with hd
  -- `a = Δ f` with `f = (d^*)^{-1}`
  obtain ⟨f, hf⟩ : ∃ f : C p, f = Δ⁻¹ • a := ⟨_, rfl⟩
  have hfa : a = Δ • f := by rw [hf, smul_smul, mul_inv_cancel₀ hΔ, one_smul]
  have hdf1 : reverse d * f = 1 := by
    rw [hf, mul_smul_comm, h5, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hΔ,
      one_smul]
  have hfd1 : f * reverse d = 1 := by
    rw [hf, smul_mul_assoc, h6, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hΔ,
      one_smul]
  have hrf1 : reverse f * d = 1 := by
    have := congrArg reverse hdf1
    rwa [reverse.map_mul, reverse_reverse, reverse.map_one] at this
  have hrf2 : d * reverse f = 1 := by
    have := congrArg reverse hfd1
    rwa [reverse.map_mul, reverse_reverse, reverse.map_one] at this
  -- `g_m(x) = a x f^* + b f^*` on all of `V_m`
  have hkey : ∀ k (x : E (p + k)), ∃ y : E (p + k),
      vec (p + k) y = incl p k a * vec (p + k) x * incl p k (reverse f) +
        incl p k b * incl p k (reverse f) := by
    intro k x
    obtain ⟨G, hG⟩ := hg.homeo k
    have hu : IsUnit (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) := by
      rw [hc, map_zero, zero_mul, zero_add]; exact hx0'.map _
    obtain ⟨y, -, hy⟩ := hG x hu
    refine ⟨y, ?_⟩
    have hinv : Ring.inverse (incl p k d) = incl p k (reverse f) :=
      Ring.inverse_unit (⟨incl p k d, incl p k (reverse f), by rw [← map_mul, hrf2, map_one],
        by rw [← map_mul, hrf1, map_one]⟩ : (C (p + k))ˣ)
    rw [hy, hc, map_zero, zero_mul, zero_add, hinv, add_mul]
  -- `f V_m f^* ⊆ V_m`
  have hconj : ∀ k (x : E (p + k)), ∃ y : E (p + k),
      incl p k f * vec (p + k) x * incl p k (reverse f) = vec (p + k) y := by
    intro k x
    obtain ⟨y, hy⟩ := hkey k x
    obtain ⟨y0, hy0⟩ := hkey k 0
    refine ⟨Δ⁻¹ • (y - y0), ?_⟩
    rw [map_smul, map_sub, hy, hy0, map_zero, mul_zero, zero_mul, zero_add, add_sub_cancel_right,
      hfa, map_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  have hconj0 : ∀ x ∈ Vec (Q p), f * x * reverse f ∈ Vec (Q p) := by
    intro x hx
    obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (Q p) x).1 hx
    obtain ⟨y, hy⟩ : ∃ y : E p, f * vec p (r, w) * reverse f = vec p y := hconj 0 (r, w)
    have hrw : algebraMap ℝ (C p) r + clfι (Q p) w = vec p (r, w) := by
      rw [vec_apply]
    rw [hrw, hy]; exact vec_mem_Vec y
  -- `f f̄ ∈ ℝ`, from `m = n + 1`, `x = i_n`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, nrd (Q p) f = algebraMap ℝ (C p) t := by
    obtain ⟨y, hy⟩ := hconj 1 (0, Pi.single (Fin.last p) 1)
    rw [← e_eq_vec, incl_one, incl_one, mul_assoc, e_mul_step, ← mul_assoc, ← map_mul] at hy
    exact ⟨_, scalar_of_step_mul_e hy⟩
  have hfM : f ∈ cliffordMonoid (Q p) := ⟨⟨t, ht⟩, hconj0⟩
  let fu : (C p)ˣ := ⟨f, reverse d, hfd1, hdf1⟩
  have hfG : f ∈ cliffordGroup (Q p) := ⟨hfM, fu.isUnit⟩
  have haG : a ∈ cliffordGroup (Q p) := by
    rw [hfa, Algebra.smul_def]
    exact mul_mem ⟨para_mem_cliffordMonoid _ (algebraMap_mem_Vec _ Δ),
      (isUnit_iff_ne_zero.mpr hΔ).map _⟩ hfG
  have hdG : d ∈ cliffordGroup (Q p) :=
    inv_mem_cliffordGroup (u := ⟨reverse f, d, hrf1, hrf2⟩) (reverse_mem_cliffordGroup hfG)
  -- `b = v d` with `v = g_n(0) ∈ V_n`
  obtain ⟨v, hvdef⟩ : ∃ v : C p, v = b * reverse f := ⟨_, rfl⟩
  have hvVec : v ∈ Vec (Q p) := by
    obtain ⟨y0, hy0⟩ : ∃ y : E p, vec p y = a * vec p 0 * reverse f + b * reverse f := hkey 0 0
    rw [map_zero, mul_zero, zero_mul, zero_add] at hy0
    rw [hvdef, ← hy0]; exact vec_mem_Vec y0
  have hbvd : b = v * d := by rw [hvdef, mul_assoc, hrf1, mul_one]
  have hbG : b ∈ cliffordGroup (Q p) ∨ b = 0 := by
    by_cases hv0 : v = 0
    · right; rw [hbvd, hv0, zero_mul]
    · left
      rw [hbvd]
      exact mul_mem ⟨para_mem_cliffordMonoid _ hvVec,
        isUnit_of_mem_Vec_of_ne_zero (Q p) (Q_anisotropic p) hvVec hv0⟩ hdG
  -- `d̄ = t⁻¹ f^*`
  obtain ⟨ht0, hbf⟩ := bar_eq_of_nrd (Q p) fu ht
  have hbard : bar (Q p) d = t⁻¹ • reverse f := by
    have h1 : bar (Q p) f = t • reverse d := by
      rw [hbf, mul_algebraMap_eq_smul]; rfl
    have h2 := congrArg involute h1
    rw [bar_apply, involute_involute, map_smul] at h2
    rw [h2, smul_smul, inv_mul_cancel₀ ht0, one_smul, bar_apply]
  have hu : ∀ x ∈ Vec (Q p), a * x * bar (Q p) d ∈ Vec (Q p) := by
    intro x hx
    rw [hbard, hfa, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
    exact Submodule.smul_mem _ _ (hconj0 x hx)
  refine ⟨haG, hdG, hbG, ?_⟩
  refine ⟨⟨Units.mk0 Δ hΔ, ?_⟩, ⟨h3, ?_⟩, ⟨nrd_mem_one_of_mem haG.1, ?_, ?_,
    nrd_mem_one_of_mem hdG.1⟩, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩ <;>
    try simp only [← ha, ← hb, ← hd]
  · simp only [pseudodet, hc, map_zero, mul_zero, sub_zero]; exact h6
  · rw [hc]; simp
  · rcases hbG with hbG | hbG
    · exact nrd_mem_one_of_mem hbG.1
    · rw [hbG]; simp [nrd]
  · rw [hc]; simp [nrd]
  · rw [hc]; simp
  · obtain ⟨⟨s, hs⟩, -⟩ := hdG.1
    rw [hbvd, mul_assoc]
    change v * nrd (Q p) d ∈ Vec (Q p)
    rw [hs, mul_algebraMap_eq_smul]
    exact Submodule.smul_mem _ _ hvVec
  · have : a * x * bar (Q p) b + b * bar (Q p) x * bar (Q p) a =
        trd (Q p) (a * x * bar (Q p) d * bar (Q p) v) := by
      rw [hbvd]; simp only [trd, bar_mul, bar_bar, mul_assoc]
    rw [this]
    exact trd_mul_mem_one (Q p) (hu x hx) (bar_mem_Vec (Q p) hvVec)
  · rw [hc]; simp
  · rw [hc, map_zero, mul_zero, add_zero]; exact hu x hx

end

end CliffAuto.Mobius.AffineMoebius
