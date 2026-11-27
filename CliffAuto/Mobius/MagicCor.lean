import CliffAuto.Mobius.Magic
import CliffAuto.Mobius.GMtoGL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# `cor:magic-corollaries`: corollaries of Ahlfors's Magic Formula

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`cor:magic-corollaries`, line 4041 (§`sec:mobius`, right after `thm:magic`, line 4033).

Main results:
* `magic_corollaries`: items (1) `g(y) = g(y)^*`, (2) the derivative
  `g'(x) u = Δ(g)(xc^*+d^*)^{-1} u (cx+d)^{-1}` with values in `V_m`, and (3) the conformality
  `|g'(x) u| = |Δ(g)| |cx+d|^{-2} |u|`, for `g ∈ GL₂(C_n)` and `x ∈ V_m`, `m ≥ n`.
* `magic_corollaries_height`: item (4), `g(x)_n / x_n = (Δ(g)/|Δ(g)|) |g'(x)|` for
  `x ∈ V_{n+1}`.

Auxiliary results proved here and reusable: `point` (for `g ∈ GL₂(C_n)` and `X ∈ V_n`,
`(aX+b)\overline{(cX+d)} ∈ V_n` and `(cX+d)\overline{(cX+d)} ∈ ℝ`), `gx_mem_Vec`
(`g(X) ∈ V_n`), `w_mem_group` (`cX + d ∈ C_n^×`), `nrd_pos_of_group`, `step_mem_glgGL2` and
`incl_mem_glgGL2` (`GL₂(C_n) ⊂ GL₂(C_m)`).

The derivative uses the norm `normedRingC` on `C_n` (left regular representation into real
matrices with the `L^∞` operator norm). It is a local instance; a file that uses the statement
of item (2) must activate it with `attribute [local instance] normedRingC normedAlgebraC`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.MagicCor

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.Magic

noncomputable section

variable {p : ℕ}

/-- The basis of `C_n` used to put a norm on it. -/
def cBasis (p : ℕ) := Module.finBasis ℝ (C p)

/-- A normed ring structure on `C_n`, induced by the left regular representation into real
matrices with the `L^∞` operator norm. Every norm on the finite-dimensional space `C_n` gives the
same topology, so derivatives do not depend on this choice. -/
@[instance_reducible]
def normedRingC (p : ℕ) : NormedRing (C p) :=
  letI : NormedRing (Matrix (Fin (Module.finrank ℝ (C p))) (Fin (Module.finrank ℝ (C p))) ℝ) :=
    Matrix.linftyOpNormedRing
  NormedRing.induced (C p) _ (Algebra.leftMulMatrix (cBasis p))
    (Algebra.leftMulMatrix_injective (cBasis p))

attribute [local instance] normedRingC

@[instance_reducible]
def normedAlgebraC (p : ℕ) : NormedAlgebra ℝ (C p) :=
  letI : NormedRing (Matrix (Fin (Module.finrank ℝ (C p))) (Fin (Module.finrank ℝ (C p))) ℝ) :=
    Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin (Module.finrank ℝ (C p))) (Fin (Module.finrank ℝ (C p))) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  NormedAlgebra.induced ℝ (C p) _ (Algebra.leftMulMatrix (cBasis p))

attribute [local instance] normedAlgebraC

theorem completeSpaceC (p : ℕ) : CompleteSpace (C p) := FiniteDimensional.complete ℝ (C p)

attribute [local instance] completeSpaceC

/-! ### Algebra at one level `C_n` -/

local instance instInvertibleTwoMC : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

theorem pseudodet_real {G : Matrix (Fin 2) (Fin 2) (C p)} (hG : G ∈ glgGL2 (Q p)) :
    ∃ Δ : ℝ, Δ ≠ 0 ∧ pseudodet (Q p) G = algebraMap ℝ (C p) Δ := by
  obtain ⟨u, hu⟩ := hG.1
  exact ⟨u, u.ne_zero, hu⟩

/-- `(aX + b) \overline{(cX + d)}` expanded, when `X X̄ = n`. -/
theorem mul_bar_expand {a b c d X : C p} {n : ℝ} (hn : X * bar (Q p) X = algebraMap ℝ (C p) n) :
    (a * X + b) * bar (Q p) (c * X + d) =
      a * X * bar (Q p) d + b * bar (Q p) X * bar (Q p) c + n • (a * bar (Q p) c) +
        (1 : ℝ) • (b * bar (Q p) d) := by
  have h : a * X * (bar (Q p) X * bar (Q p) c) = n • (a * bar (Q p) c) := by
    rw [show a * X * (bar (Q p) X * bar (Q p) c) = a * (X * bar (Q p) X) * bar (Q p) c by
      noncomm_ring, hn, mul_algebraMap_eq_smul, smul_mul_assoc]
  rw [map_add, bar_mul, add_mul, mul_add, mul_add, h, one_smul, ← mul_assoc b]
  abel

/-- The point matrix `(X;1)(1, X̄) ∈ X` is moved by `g ∈ GL₂` to
`(u w̄, u ū; w w̄, w ū)`, with `u = aX + b`, `w = cX + d`. Hence `u w̄ ∈ V_n` and `w w̄ ∈ ℝ`. -/
theorem point {G : Matrix (Fin 2) (Fin 2) (C p)} (hG : G ∈ glgGL2 (Q p)) {X : C p}
    (hX : X ∈ Vec (Q p)) :
    (G 0 0 * X + G 0 1) * bar (Q p) (G 1 0 * X + G 1 1) ∈ Vec (Q p) ∧
      ∃ r : ℝ, (G 1 0 * X + G 1 1) * bar (Q p) (G 1 0 * X + G 1 1) = algebraMap ℝ (C p) r := by
  obtain ⟨n, hn, -, -⟩ := GMtoGL2.vec_norm hX
  have hM : !![X, algebraMap ℝ (C p) n; algebraMap ℝ (C p) 1, bar (Q p) X] ∈ glgX (Q p) :=
    (glgX_mem_iff (Q p) _).2 ⟨X, hX, n, 1, rfl⟩
  have h := ((glgGL2_iff (Q p) G).1 hG).2 _ hM
  rw [glg_tconj] at h
  obtain ⟨h1, -, -, h4⟩ := h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h1 h4
  refine ⟨by rw [mul_bar_expand hn]; exact h1, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 h4
  exact ⟨r, by rw [mul_bar_expand hn, hr]⟩

/-- If `w` is a unit and `w w̄ = r ∈ ℝ`, then `r ≠ 0`, `w̄ w = r` and `w^{-1} = r^{-1} w̄`. -/
theorem inv_of_nrd {w : C p} (hw : IsUnit w) {r : ℝ}
    (hr : w * bar (Q p) w = algebraMap ℝ (C p) r) :
    r ≠ 0 ∧ bar (Q p) w * w = algebraMap ℝ (C p) r ∧ Ring.inverse w = r⁻¹ • bar (Q p) w := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    have hb : bar (Q p) w = 0 := by
      have := congrArg (Ring.inverse w * ·) hr
      simpa [← mul_assoc, Ring.inverse_mul_cancel _ hw] using this
    have : w = 0 := by rw [← bar_bar (Q p) w, hb, map_zero]
    exact not_isUnit_zero (this ▸ hw)
  have hz : w * (r⁻¹ • bar (Q p) w) = 1 := by
    rw [mul_smul_comm, hr, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr0, map_one]
  have hinv : Ring.inverse w = r⁻¹ • bar (Q p) w := by
    calc Ring.inverse w = Ring.inverse w * (w * (r⁻¹ • bar (Q p) w)) := by rw [hz, mul_one]
      _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hw, one_mul]
  refine ⟨hr0, ?_, hinv⟩
  have h2 : (r⁻¹ • bar (Q p) w) * w = 1 := by rw [← hinv, Ring.inverse_mul_cancel _ hw]
  rw [smul_mul_assoc] at h2
  have := congrArg (r • ·) h2
  simp only [smul_smul, mul_inv_cancel₀ hr0, one_smul] at this
  rw [this, Algebra.algebraMap_eq_smul_one]

variable {G : Matrix (Fin 2) (Fin 2) (C p)}

/-- `g(X) ∈ V_n` for `X ∈ V_n` with `cX + d` invertible. -/
theorem gx_mem_Vec (hG : G ∈ glgGL2 (Q p)) {X : C p} (hX : X ∈ Vec (Q p))
    (hw : IsUnit (G 1 0 * X + G 1 1)) :
    (G 0 0 * X + G 0 1) * Ring.inverse (G 1 0 * X + G 1 1) ∈ Vec (Q p) := by
  obtain ⟨h1, r, hr⟩ := point hG hX
  obtain ⟨-, -, hinv⟩ := inv_of_nrd hw hr
  rw [hinv, mul_smul_comm]
  exact Submodule.smul_mem _ _ h1

/-- For `X ∈ V_n` with `w = cX + d` invertible, `w V_n w^* ⊆ V_n` (via `GMtoGL2.core`). -/
theorem w_conj (hG : G ∈ glgGL2 (Q p)) {X : C p} (hX : X ∈ Vec (Q p))
    (hw : IsUnit (G 1 0 * X + G 1 1)) {v : C p} (hv : v ∈ Vec (Q p)) :
    (G 1 0 * X + G 1 1) * v * reverse (G 1 0 * X + G 1 1) ∈ Vec (Q p) := by
  by_cases hv0 : v = 0
  · rw [hv0, mul_zero, zero_mul]; exact Submodule.zero_mem _
  obtain ⟨Δ, hΔ, hpd⟩ := pseudodet_real hG
  obtain ⟨h1, h2, h3, h4⟩ := gl2_relations hG
  rw [hpd] at h3 h4
  set a := G 0 0; set b := G 0 1; set c := G 1 0; set d := G 1 1
  set w := c * X + d with hwdef
  obtain ⟨n, -, hn2, hn0⟩ := GMtoGL2.vec_norm hv
  have hn : n ≠ 0 := fun h => hv0 (hn0 h)
  set e := n⁻¹ • bar (Q p) v
  have he : e ∈ Vec (Q p) := Submodule.smul_mem _ _ (bar_mem_Vec _ hv)
  have hef : e * v = 1 := by
    rw [smul_mul_assoc, hn2, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hT : {t : ℝ | t ≠ 0 ∧ IsUnit (w + t • (c * e))}.Infinite := by
    refine GMtoGL2.inf_of_cofinite (((Set.finite_singleton 0).union
      (finite_nonunit (z := c * e) hw))) fun t ht => ?_
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at ht
    exact ht
  have prov : ∀ {Z : C p}, Z ∈ Vec (Q p) → IsUnit (c * Z + d) →
      ∃ Y ∈ Vec (Q p), Y * (c * Z + d) = a * Z + b := fun {Z} hZ hu =>
    ⟨_, gx_mem_Vec hG hZ hu, by rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]⟩
  obtain ⟨-, hres⟩ := GMtoGL2.core hΔ h1 h2 h3 h4 (AffineMoebius.reverse_of_mem_Vec hX)
    (gx_mem_Vec hG hX hw) hw (by rw [mul_assoc, Ring.inverse_mul_cancel _ hw, mul_one]) hef hT
    (fun t ⟨ht0, htu⟩ => by
      refine ⟨ht0, prov (Submodule.add_mem _ hX (Submodule.smul_mem _ _ he)) ?_⟩
      convert htu using 1; rw [hwdef, mul_add, mul_smul_comm]; abel)
  exact hres

/-- Nonzero Clifford vectors have positive norm. -/
theorem nrd_pos_of_vec {v : C p} (hv : v ∈ Vec (Q p)) (hv0 : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ nrd (Q p) v = algebraMap ℝ (C p) s := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (Q p) v).1 hv
  refine ⟨r ^ 2 + Q p w, ?_, nrd_vec (Q p) r w⟩
  have hs : 0 ≤ Q p w := by rw [Q_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases (add_nonneg (sq_nonneg r) hs).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨rfl, rfl⟩ := AffineMoebius.Q_anisotropic p r w (by rw [← pow_two]; exact h.symm)
    exact hv0 (by simp)

theorem nrd_mul_of_scalar {x y : C p} {s : ℝ} (hy : nrd (Q p) y = algebraMap ℝ (C p) s) :
    nrd (Q p) (x * y) = s • nrd (Q p) x := by
  rw [nrd, bar_mul, show x * y * (bar (Q p) y * bar (Q p) x) = x * (y * bar (Q p) y) * bar (Q p) x
    by noncomm_ring]
  change x * nrd (Q p) y * _ = _
  rw [hy, mul_algebraMap_eq_smul, smul_mul_assoc]; rfl

/-- Elements of the Clifford group of `C_n` have positive norm. -/
theorem nrd_pos_of_group {x : C p} (hx : x ∈ cliffordGroup (Q p)) :
    ∃ s : ℝ, 0 < s ∧ nrd (Q p) x = algebraMap ℝ (C p) s := by
  obtain ⟨u, rfl⟩ := hx.2
  have hcl := AffineMoebius.mem_closure_of_mem hx
  clear hx
  induction hcl using Subgroup.closure_induction'' with
  | mem x hx' => exact nrd_pos_of_vec hx' x.ne_zero
  | inv_mem x hx' =>
    exact nrd_pos_of_vec (Generation.inv_mem_vecUnits (Q p) hx') (x⁻¹).ne_zero
  | one => exact ⟨1, one_pos, by simp [nrd, bar_one]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨s, hs, hxs⟩ := ihx
    obtain ⟨t, ht, hyt⟩ := ihy
    refine ⟨t * s, mul_pos ht hs, ?_⟩
    rw [Units.val_mul, nrd_mul_of_scalar hyt, hxs, Algebra.smul_def, ← map_mul]

/-- For `X ∈ V_n` with `w = cX + d` invertible, `w ∈ C_n^×` and `|w|² = w w̄ > 0`. -/
theorem w_mem_group (hG : G ∈ glgGL2 (Q p)) {X : C p} (hX : X ∈ Vec (Q p))
    (hw : IsUnit (G 1 0 * X + G 1 1)) :
    G 1 0 * X + G 1 1 ∈ cliffordGroup (Q p) := by
  obtain ⟨-, r, hr⟩ := point hG hX
  exact ⟨⟨⟨r, hr⟩, fun v hv => w_conj hG hX hw hv⟩, hw⟩

/-! ### Items (1)-(3) at the level `V_n` of the entries -/

/-- The Möbius map `x ↦ g(x) = (ax + b)(cx + d)^{-1}`, `V_n → C_n`. -/
def gmap (G : Matrix (Fin 2) (Fin 2) (C p)) (y : E p) : C p :=
  (G 0 0 * vec p y + G 0 1) * Ring.inverse (G 1 0 * vec p y + G 1 1)

/-- The value `Δ(g) (xc^* + d^*)^{-1} u (cx + d)^{-1}` of the derivative. -/
def dval (G : Matrix (Fin 2) (Fin 2) (C p)) (x h : E p) : C p :=
  pseudodet (Q p) G * Ring.inverse (vec p x * reverse (G 1 0) + reverse (G 1 1)) * vec p h *
    Ring.inverse (G 1 0 * vec p x + G 1 1)

/-- `h ↦ Δ(g) (xc^* + d^*)^{-1} h (cx + d)^{-1}` as a continuous linear map `V_n → C_n`. -/
def dmap (G : Matrix (Fin 2) (Fin 2) (C p)) (x : E p) : E p →L[ℝ] C p :=
  (LinearMap.mulRight ℝ (Ring.inverse (G 1 0 * vec p x + G 1 1)) ∘ₗ
    LinearMap.mulLeft ℝ (pseudodet (Q p) G *
      Ring.inverse (vec p x * reverse (G 1 0) + reverse (G 1 1))) ∘ₗ vec p).toContinuousLinearMap

theorem dmap_apply (G : Matrix (Fin 2) (Fin 2) (C p)) (x h : E p) : dmap G x h = dval G x h := rfl

/-- Item (1): `g(y) = g(y)^*` (here for `y ∈ V_n`; `item1` below is the general `V_m`). -/
theorem item1_base (hG : G ∈ glgGL2 (Q p)) (x : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1)) :
    reverse (gmap G x) = gmap G x := by
  have h := magic hG 0 x x hw hw
  rw [sub_self, mul_zero, zero_mul, sub_eq_zero] at h
  exact h.symm

theorem reverse_w {G : Matrix (Fin 2) (Fin 2) (C p)} (x : E p) :
    reverse (G 1 0 * vec p x + G 1 1) = vec p x * reverse (G 1 0) + reverse (G 1 1) := by
  rw [map_add, reverse.map_mul, reverse_vec]

/-- `a - g(x) c = Δ (x c^* + d^*)^{-1}`. -/
theorem key_rel (hG : G ∈ glgGL2 (Q p)) (x : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1)) :
    G 0 0 - gmap G x * G 1 0 =
      pseudodet (Q p) G * Ring.inverse (vec p x * reverse (G 1 0) + reverse (G 1 1)) := by
  obtain ⟨Δ, -, hpd⟩ := pseudodet_real hG
  obtain ⟨h1, -, h3, -⟩ := gl2_relations hG
  have hrev := item1_base hG x hw
  have hvU : IsUnit (vec p x * reverse (G 1 0) + reverse (G 1 1)) := by
    rw [← reverse_w]
    obtain ⟨u, hu⟩ := hw
    rw [← hu]
    exact ⟨⟨reverse (u : C p), reverse (↑u⁻¹ : C p),
      by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one],
      by rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]⟩, rfl⟩
  set v := vec p x * reverse (G 1 0) + reverse (G 1 1) with hv
  have hg : gmap G x = Ring.inverse v * (vec p x * reverse (G 0 0) + reverse (G 0 1)) := by
    rw [← hrev, gmap, reverse.map_mul, reverse_ringInverse hw, reverse_w, map_add,
      reverse.map_mul, reverse_vec]
  have hva : v * G 0 0 - (vec p x * reverse (G 0 0) + reverse (G 0 1)) * G 1 0 =
      pseudodet (Q p) G := by
    have e : v * G 0 0 - (vec p x * reverse (G 0 0) + reverse (G 0 1)) * G 1 0 =
        vec p x * (reverse (G 1 0) * G 0 0 - reverse (G 0 0) * G 1 0) +
          (reverse (G 1 1) * G 0 0 - reverse (G 0 1) * G 1 0) := by rw [hv]; noncomm_ring
    rw [e, h1, sub_self, mul_zero, zero_add, h3]
  calc G 0 0 - gmap G x * G 1 0
      = Ring.inverse v * (v * G 0 0 - (vec p x * reverse (G 0 0) + reverse (G 0 1)) * G 1 0) := by
        rw [hg, mul_sub, ← mul_assoc, Ring.inverse_mul_cancel _ hvU, one_mul, mul_assoc]
    _ = _ := by rw [hva, hpd, ← Algebra.commutes]

/-- Item (2): `g'(x) h = Δ(g) (xc^* + d^*)^{-1} h (cx + d)^{-1}`. -/
theorem item2_base (hG : G ∈ glgGL2 (Q p)) (x : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1)) :
    HasFDerivAt (gmap G) (dmap G x) x := by
  set Vc : E p →L[ℝ] C p := (vec p).toContinuousLinearMap
  have hU : HasFDerivAt (fun y => G 0 0 * vec p y + G 0 1)
      ((ContinuousLinearMap.mul ℝ (C p) (G 0 0)).comp Vc) x :=
    ((ContinuousLinearMap.mul ℝ (C p) (G 0 0)).comp Vc).hasFDerivAt.add_const _
  have hW : HasFDerivAt (fun y => G 1 0 * vec p y + G 1 1)
      ((ContinuousLinearMap.mul ℝ (C p) (G 1 0)).comp Vc) x :=
    ((ContinuousLinearMap.mul ℝ (C p) (G 1 0)).comp Vc).hasFDerivAt.add_const _
  obtain ⟨W, hWe⟩ := hw
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) W
  rw [hWe] at hR
  have hI := hR.comp x hW
  have hP := hU.mul' hI
  have hk := key_rel hG x ⟨W, hWe⟩
  have hfun : gmap G = (fun y => G 0 0 * vec p y + G 0 1) *
      (Ring.inverse ∘ fun y => G 1 0 * vec p y + G 1 1) := rfl
  rw [hfun]
  refine hP.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  rw [dmap_apply, dval, ← hk]
  simp [Vc, ← hWe]
  rw [gmap, ← hWe, Ring.inverse_unit]
  noncomm_ring


/-- `g'(x) h = Δ r^{-2} w' h w̄`, where `w = cx + d` and `r = w w̄`. -/
theorem dval_eq (x h : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1))
    {Δ r : ℝ} (hΔ : pseudodet (Q p) G = algebraMap ℝ (C p) Δ)
    (hr : (G 1 0 * vec p x + G 1 1) * bar (Q p) (G 1 0 * vec p x + G 1 1) =
      algebraMap ℝ (C p) r) :
    dval G x h = (r⁻¹ * r⁻¹ * Δ) • (involute (G 1 0 * vec p x + G 1 1) * vec p h *
      bar (Q p) (G 1 0 * vec p x + G 1 1)) := by
  obtain ⟨-, -, hinv⟩ := inv_of_nrd hw hr
  have hinv' : Ring.inverse (vec p x * reverse (G 1 0) + reverse (G 1 1)) =
      r⁻¹ • involute (G 1 0 * vec p x + G 1 1) := by
    rw [← reverse_w, ← reverse_ringInverse hw, hinv, map_smul]
    congr 1
    exact transpose_bar (Q p) _
  rw [dval, hinv', hinv, hΔ, Algebra.algebraMap_eq_smul_one]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  congr 1; ring

theorem conj_mem_Vec {G : Matrix (Fin 2) (Fin 2) (C p)} (hG : G ∈ glgGL2 (Q p)) (x h : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1)) :
    involute (G 1 0 * vec p x + G 1 1) * vec p h * bar (Q p) (G 1 0 * vec p x + G 1 1) ∈
      Vec (Q p) := by
  have := parity_mem_Vec (Q p) (w_conj hG (AffineMoebius.vec_mem_Vec x) hw
    (parity_mem_Vec (Q p) (AffineMoebius.vec_mem_Vec h)))
  simpa only [parity, map_mul, involute_involute, bar_apply] using this

theorem nrd_conj {w H : C p} {r n : ℝ} (hr : w * bar (Q p) w = algebraMap ℝ (C p) r)
    (hr' : bar (Q p) w * w = algebraMap ℝ (C p) r) (hn : H * bar (Q p) H = algebraMap ℝ (C p) n) :
    nrd (Q p) (involute w * H * bar (Q p) w) = algebraMap ℝ (C p) (r * r * n) := by
  have hb : bar (Q p) (involute w * H * bar (Q p) w) = w * bar (Q p) H * reverse w := by
    rw [bar_mul, bar_mul, bar_bar, mul_assoc]
    congr 2
    exact bar_parity (Q p) w
  have hwr : involute w * reverse w = algebraMap ℝ (C p) r := by
    have := congrArg involute hr
    rwa [map_mul, AlgHom.commutes, bar_apply, involute_involute] at this
  rw [nrd, hb]
  calc involute w * H * bar (Q p) w * (w * bar (Q p) H * reverse w)
      = involute w * H * (bar (Q p) w * w) * bar (Q p) H * reverse w := by noncomm_ring
    _ = algebraMap ℝ (C p) (r * r * n) := by
      rw [hr', mul_algebraMap_eq_smul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ H,
        hn, mul_algebraMap_eq_smul, smul_mul_assoc, hwr, smul_smul, Algebra.smul_def,
        ← map_mul]
      ring_nf

theorem nrd_smul (s : ℝ) (Z : C p) : nrd (Q p) (s • Z) = (s * s) • nrd (Q p) Z := by
  rw [nrd, nrd, map_smul, smul_mul_smul_comm]

/-- The Euclidean norm `|y| = √(y₀² + ⋯ + y_p²)` of `y ∈ V_n`. -/
def eNorm (y : E p) : ℝ := Real.sqrt (y.1 ^ 2 + Q p y.2)

theorem nrd_vec_E (y : E p) : nrd (Q p) (vec p y) = algebraMap ℝ (C p) (y.1 ^ 2 + Q p y.2) := by
  rw [vec_apply, nrd_vec]

/-- Items (2) (the target `V_n`) and (3) at the level of the entries. -/
theorem item3_base (hG : G ∈ glgGL2 (Q p)) (x : E p) (hw : IsUnit (G 1 0 * vec p x + G 1 1))
    {Δ : ℝ} (hΔ : pseudodet (Q p) G = algebraMap ℝ (C p) Δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ nrd (Q p) (G 1 0 * vec p x + G 1 1) = algebraMap ℝ (C p) (ρ ^ 2) ∧
      ∀ h : E p, ∃ y : E p, vec p y = dmap G x h ∧ eNorm y = |Δ| * (ρ ^ 2)⁻¹ * eNorm h := by
  set w := G 1 0 * vec p x + G 1 1 with hwdef
  obtain ⟨-, r, hr⟩ := point hG (AffineMoebius.vec_mem_Vec x)
  obtain ⟨s, hs, hns⟩ := nrd_pos_of_group (w_mem_group hG (AffineMoebius.vec_mem_Vec x) hw)
  have hrs : r = s := GMtoGL2.algebraMap_C_injective (by rw [← hr, ← hns]; rfl)
  subst hrs
  obtain ⟨-, hr', -⟩ := inv_of_nrd hw hr
  refine ⟨Real.sqrt r, Real.sqrt_pos.2 hs, by rw [Real.sq_sqrt hs.le]; exact hns, fun h => ?_⟩
  rw [Real.sq_sqrt hs.le]
  have hmem : dmap G x h ∈ Vec (Q p) := by
    rw [dmap_apply, dval_eq x h hw hΔ hr]
    exact Submodule.smul_mem _ _ (conj_mem_Vec hG x h hw)
  obtain ⟨y, hy⟩ := GMtoGL2.vec_of_mem hmem
  refine ⟨y, hy, ?_⟩
  have hnh := nrd_vec_E h
  have hN := nrd_conj hr hr' hnh
  have hny := nrd_vec_E y
  rw [hy, dmap_apply, dval_eq x h hw hΔ hr, nrd_smul, hN, Algebra.smul_def, ← map_mul] at hny
  have heq := GMtoGL2.algebraMap_C_injective hny
  have hQ : 0 ≤ h.1 ^ 2 + Q p h.2 :=
    add_nonneg (sq_nonneg _) (by rw [Q_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [eNorm, eNorm, ← heq]
  have e : r⁻¹ * r⁻¹ * Δ * (r⁻¹ * r⁻¹ * Δ) * (r * r * (h.1 ^ 2 + Q p h.2)) =
      (Δ * r⁻¹) ^ 2 * (h.1 ^ 2 + Q p h.2) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_inv, abs_of_pos hs]


/-! ### `GL₂(C_n) ⊂ GL₂(C_{n+1})` -/

theorem step_involute (y : C p) : step p (involute y) = involute (step p y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [step_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

theorem step_bar (y : C p) : step p (bar (Q p) y) = bar (Q (p + 1)) (step p y) := by
  rw [bar_apply, bar_apply, step_involute, step_reverse]

theorem bar_e : bar (Q (p + 1)) (e p) = -e p := bar_ι _ _

theorem step_mul_e (y : C p) : step p y * e p = e p * step p (involute y) := by
  rw [e_mul_step, involute_involute]

/-- Every `x ∈ V_{n+1}` is `X + t i_n` with `X ∈ V_n`. -/
theorem vec_split (y : E (p + 1)) :
    vec (p + 1) y = step p (vec p (y.1, Fin.init y.2)) + y.2 (Fin.last p) • e p := by
  rw [step_vec, e_eq_vec, ← map_smul, ← map_add]
  congr 1
  ext i
  · simp [stepE]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [stepE, snocL_apply, Fin.init]

theorem split_identity (α β γ δ X : C p) (t : ℝ) :
    step p α * (step p X + t • e p) * bar (Q (p + 1)) (step p δ) +
        step p β * bar (Q (p + 1)) (step p X + t • e p) * bar (Q (p + 1)) (step p γ) =
      step p (α * X * bar (Q p) δ + β * bar (Q p) X * bar (Q p) γ) +
        t • (e p * step p (involute (α * reverse δ - β * reverse γ))) := by
  have hi : ∀ z w : C p, involute (z * reverse w) = involute z * bar (Q p) w := by
    intro z w; rw [map_mul, bar_apply]
  rw [map_sub, hi, hi, map_sub, map_mul, map_mul, map_add, map_smul, bar_e, ← step_bar,
    ← step_bar, ← step_bar, map_add, map_mul, map_mul, map_mul, map_mul]
  have e1 : step p α * e p * step p (bar (Q p) δ) =
      e p * (step p (involute α) * step p (bar (Q p) δ)) := by rw [step_mul_e, mul_assoc]
  have e2 : step p β * e p * step p (bar (Q p) γ) =
      e p * (step p (involute β) * step p (bar (Q p) γ)) := by rw [step_mul_e, mul_assoc]
  simp only [mul_add, add_mul, smul_neg, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub,
    smul_sub, ← e1, ← e2]
  abel

theorem step_mem_one {z : C p} (hz : z ∈ (1 : Submodule ℝ (C p))) :
    step p z ∈ (1 : Submodule ℝ (C (p + 1))) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hz
  exact Submodule.mem_one.2 ⟨r, by rw [AlgHom.commutes]⟩

/-- `GL₂(C_n) ⊂ GL₂(C_{n+1})`: the six conditions of `def:gl2` survive `C_n ⊂ C_{n+1}`. -/
theorem step_mem_glgGL2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    g.map (step p) ∈ glgGL2 (Q (p + 1)) := by
  obtain ⟨⟨u, hu⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c, h3d⟩, ⟨h4a, h4b⟩, h5, h6⟩ := hg
  have hpd : pseudodet (Q (p + 1)) (g.map (step p)) = step p (pseudodet (Q p) g) := by
    simp [pseudodet, Matrix.map_apply, step_reverse]
  have hnrd : ∀ z : C p, nrd (Q (p + 1)) (step p z) = step p (nrd (Q p) z) := by
    intro z; rw [nrd, nrd, map_mul, step_bar]
  have hmul : ∀ z w : C p, step p z * bar (Q (p + 1)) (step p w) = step p (z * bar (Q p) w) := by
    intro z w; rw [map_mul, step_bar]
  have hrel : ∀ z w : C p, z * reverse w = w * reverse z →
      step p z * reverse (step p w) = step p w * reverse (step p z) := by
    intro z w h; rw [← step_reverse, ← step_reverse, ← map_mul, ← map_mul, h]
  have hsplit : ∀ (α β γ δ : C p) (S : Submodule ℝ (C (p + 1))),
      (∀ X ∈ Vec (Q p), step p (α * X * bar (Q p) δ + β * bar (Q p) X * bar (Q p) γ) ∈ S) →
      (e p * step p (involute (α * reverse δ - β * reverse γ)) ∈ S) →
      ∀ x ∈ Vec (Q (p + 1)), step p α * x * bar (Q (p + 1)) (step p δ) +
        step p β * bar (Q (p + 1)) x * bar (Q (p + 1)) (step p γ) ∈ S := by
    intro α β γ δ S hS he x hx
    obtain ⟨y, rfl⟩ := GMtoGL2.vec_of_mem hx
    rw [vec_split, split_identity]
    exact S.add_mem (hS _ (AffineMoebius.vec_mem_Vec _)) (S.smul_mem _ he)
  have hzero : ∀ (z w : C p), z * reverse w = w * reverse z →
      e p * step p (involute (z * reverse w - w * reverse z)) ∈ (1 : Submodule ℝ (C (p + 1))) := by
    intro z w h; rw [h, sub_self, map_zero, map_zero, mul_zero]; exact Submodule.zero_mem _
  refine ⟨⟨u, ?_⟩, ⟨hrel _ _ h2a, hrel _ _ h2b⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · rw [hpd, hu, AlgHom.commutes]
  · simp only [Matrix.map_apply]; rw [hnrd]; exact step_mem_one h3a
  · simp only [Matrix.map_apply]; rw [hnrd]; exact step_mem_one h3b
  · simp only [Matrix.map_apply]; rw [hnrd]; exact step_mem_one h3c
  · simp only [Matrix.map_apply]; rw [hnrd]; exact step_mem_one h3d
  · simp only [Matrix.map_apply]; rw [hmul]; exact GMtoGL2.step_mem_Vec h4a
  · simp only [Matrix.map_apply]; rw [hmul]; exact GMtoGL2.step_mem_Vec h4b
  · simp only [Matrix.map_apply]
    exact hsplit _ _ _ _ _ (fun X hX => step_mem_one (h5 X hX).1) (hzero _ _ h2a) x hx
  · simp only [Matrix.map_apply]
    exact hsplit _ _ _ _ _ (fun X hX => step_mem_one (h5 X hX).2) (hzero _ _ h2b) x hx
  · simp only [Matrix.map_apply]
    refine hsplit _ _ _ _ _ (fun X hX => GMtoGL2.step_mem_Vec (h6 X hX)) ?_ x hx
    have : g 0 0 * reverse (g 1 1) - g 0 1 * reverse (g 1 0) = pseudodet (Q p) g := rfl
    rw [this, hu, AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ GMtoGL2.e_mem_Vec


theorem pseudodet_map_step (g : Matrix (Fin 2) (Fin 2) (C p)) :
    pseudodet (Q (p + 1)) (g.map (step p)) = step p (pseudodet (Q p) g) := by
  simp [pseudodet, Matrix.map_apply, step_reverse]

/-! ### Item (4): the last coordinate -/

/-- The `i_n`-coefficient of `u w̄`, read through `psi : C_{n+1} → M₂(C_n)`. -/
theorem psi_key (a b c d : C p) (y : E (p + 1)) :
    psi p ((step p a * vec (p + 1) y + step p b) *
      bar (Q (p + 1)) (step p c * vec (p + 1) y + step p d)) 0 1 =
      y.2 (Fin.last p) • (b * reverse c - a * reverse d) := by
  rw [vec_split]
  set X := vec p (y.1, Fin.init y.2) with hX
  set t := y.2 (Fin.last p)
  have hXr : reverse X = X := reverse_vec _
  have hb : bar (Q (p + 1)) (step p c * (step p X + t • e p) + step p d) =
      (step p (bar (Q p) X) - t • e p) * step p (bar (Q p) c) + step p (bar (Q p) d) := by
    rw [map_add, bar_mul, map_add, map_smul, bar_e, ← step_bar, ← step_bar, ← step_bar, smul_neg,
      sub_eq_add_neg]
  rw [hb]
  simp only [map_mul, map_add, map_sub, map_smul, psi_step, AffineMoebius.psi_e]
  simp [Matrix.mul_apply, Fin.sum_univ_two, bar_apply, hXr]
  rw [← smul_neg, ← smul_add]
  congr 1
  noncomm_ring


/-! ### `GL₂(C_n) ⊂ GL₂(C_m)` for `m ≥ n` -/

theorem incl_mem_glgGL2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    ∀ k : ℕ, g.map (incl p k) ∈ glgGL2 (Q (p + k))
  | 0 => by
    have : g.map (incl p 0) = g := by ext i j; rfl
    rw [this]; exact hg
  | k + 1 => by
    have : g.map (incl p (k + 1)) = (g.map (incl p k)).map (step (p + k)) := by ext i j; rfl
    rw [this]; exact step_mem_glgGL2 (incl_mem_glgGL2 hg k)

theorem pseudodet_map_incl (g : Matrix (Fin 2) (Fin 2) (C p)) (k : ℕ) :
    pseudodet (Q (p + k)) (g.map (incl p k)) = incl p k (pseudodet (Q p) g) := by
  simp [pseudodet, Matrix.map_apply, incl_reverse]

/-- Item (4) at `x ∈ V_{n+1}`: `g(x) ∈ V_{n+1}` and its last coordinate is
`g(x)_n = Δ(g) |cx + d|^{-2} x_n`, for any `ρ > 0` with `|cx + d|² = (cx+d)\overline{(cx+d)} = ρ²`. -/
theorem item4 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) Δ) (x : E (p + 1))
    (hx : IsUnit (incl p 1 (g 1 0) * vec (p + 1) x + incl p 1 (g 1 1))) {ρ : ℝ}
    (hρ : nrd (Q (p + 1)) (incl p 1 (g 1 0) * vec (p + 1) x + incl p 1 (g 1 1)) =
      algebraMap ℝ (C (p + 1)) (ρ ^ 2)) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧
      y.2 (Fin.last p) = Δ * (ρ ^ 2)⁻¹ * x.2 (Fin.last p) := by
  have hG1 := incl_mem_glgGL2 hg 1
  obtain ⟨-, r, hr⟩ := point hG1 (AffineMoebius.vec_mem_Vec x)
  have hrρ : r = ρ ^ 2 := GMtoGL2.algebraMap_C_injective (by rw [← hr, ← hρ]; rfl)
  obtain ⟨-, -, hinv⟩ := inv_of_nrd hx hr
  obtain ⟨y, hy⟩ := GMtoGL2.vec_of_mem (gx_mem_Vec hG1 (AffineMoebius.vec_mem_Vec x) hx)
  refine ⟨y, hy, ?_⟩
  have h1 : -(y.2 (Fin.last p)) • (1 : C p) = psi p ((step p (g 0 0) * vec (p + 1) x +
      step p (g 0 1)) * Ring.inverse (step p (g 1 0) * vec (p + 1) x + step p (g 1 1))) 0 1 := by
    rw [← AffineMoebius.psi_vec, hy]; rfl
  change Ring.inverse (step p (g 1 0) * vec (p + 1) x + step p (g 1 1)) =
    r⁻¹ • bar (Q (p + 1)) (step p (g 1 0) * vec (p + 1) x + step p (g 1 1)) at hinv
  rw [hinv, mul_smul_comm, map_smul, Matrix.smul_apply, psi_key] at h1
  have hd : g 0 1 * reverse (g 1 0) - g 0 0 * reverse (g 1 1) = -algebraMap ℝ (C p) Δ := by
    rw [← hΔ, pseudodet, neg_sub]
  rw [hd, smul_neg, smul_neg, smul_smul, neg_smul, neg_inj, ← Algebra.algebraMap_eq_smul_one,
    Algebra.smul_def, ← map_mul] at h1
  rw [GMtoGL2.algebraMap_C_injective h1, hrρ]
  ring


/-! ### `cor:magic-corollaries` -/

/-- **`cor:magic-corollaries`, items (1)-(3)** (auto tex `cliff-revised-revision-01-auto.tex`,
label `cor:magic-corollaries`, line 4041; it follows `thm:magic`, line 4033):

> 1. `g(y) = g(y)^*`.
> 2. The formula for `g'(x) : V_n → V_n` if `g(x) ≠ ∞` is given by
>    `g'(x)·u = Δ(g) (xc^* + d^*)^{-1} u (cx + d)^{-1}` for all `u ∈ V_n`. [...]
> 3. `|g'(x)| = |Δ(g)| |cx + d|^{-2}`.

Setting (from `thm:magic`): `g = (a b; c d) ∈ GL₂(C_n)`, `m ≥ n`, `x ∈ V_m` with `cx + d`
invertible.

Conventions (as in `CliffAuto/Mobius/Magic.lean`):
* `C_n` is `C p = Clf (Q p)`, `p = n - 1`; `x^*` is `reverse`; `GL₂(C_n)` is `glgGL2 (Q p)`;
  `Δ(g) = ad^* - bc^*` is `pseudodet`, and `Δ ∈ ℝ` is a real number with `pseudodet = Δ`.
* `m = n + k`; `V_m` is parametrised by `E (p + k)` via `vec`; `g` acts on `V_m` through the
  matrix `g.map (incl p k)` over `C_m`, and `gmap G y = (ay + b)(cy + d)^{-1}` (with `Ring.inverse`).
* "`g(x) ≠ ∞`" is the hypothesis that `cx + d` is invertible.
* `g'(x)` is the Fréchet derivative of `gmap : V_m → C_m` at `x` (`HasFDerivAt`), for the norm
  `normedRingC` on `C_m` (any norm on the finite-dimensional space `C_m` gives the same
  derivative). The target `V_m` is the extra conjunct that `g'(x) u ∈ V_m` for all `u`.
* `|·|` on `V_m` is the Euclidean norm `eNorm`; `|cx + d|` is the `ρ > 0` with
  `(cx+d)\overline{(cx+d)} = ρ²`; `|g'(x)| = |Δ| ρ^{-2}` is stated as the conformality identity
  `|g'(x) u| = |Δ| ρ^{-2} |u|` for every `u`.

Divergences:
* Items (2) and (3) are stated for every `V_m`, `m ≥ n` (the tex says `V_n`; `k = 0` is the
  tex's case).
* Item (1) is read with `y = x` (any point of `V_m` with `cx + d` invertible), as obtained in
  the tex proof by putting `x = y` in `thm:magic`.
* The footnoted remark in item (2) ("an action by orthogonal transformation `π_{(cx+d)^{-1}}`")
  is not formalized beyond item (3). Note: with `π_a(v) = a v a^*`, the formula is
  `π_{(xc^*+d^*)^{-1}}`, not `π_{(cx+d)^{-1}}` (manuscript note).

Proof: (1) is `thm:magic` with `x = y`. (2) is the product and inverse rules plus the identity
`a - g(x) c = Δ (xc^* + d^*)^{-1}` (from (1) and `lem:inverses`-type relations) in place of the
tex's limit `t → 0`. (3) and `g'(x) V_m ⊆ V_m`: `g'(x) u = Δ ρ^{-4} w' u w̄` with `w = cx + d`,
`w ∈ C_m^×` (from the point matrix `(x;1)(1, x̄)` moved by `g`, see `point`, and
`GMtoGL2.core`), and `N(w' u w̄) = ρ⁴ N(u)`. -/
theorem magic_corollaries {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) Δ) (k : ℕ) (x : E (p + k))
    (hx : IsUnit (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1))) :
    -- (1)
    reverse (gmap (g.map (incl p k)) x) = gmap (g.map (incl p k)) x ∧
    -- (2)
    HasFDerivAt (gmap (g.map (incl p k))) (dmap (g.map (incl p k)) x) x ∧
    (∀ u : E (p + k), dmap (g.map (incl p k)) x u =
      incl p k (pseudodet (Q p) g) *
        Ring.inverse (vec (p + k) x * incl p k (reverse (g 1 0)) + incl p k (reverse (g 1 1))) *
        vec (p + k) u * Ring.inverse (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1))) ∧
    (∀ u : E (p + k), dmap (g.map (incl p k)) x u ∈ Vec (Q (p + k))) ∧
    -- (3)
    ∃ ρ : ℝ, 0 < ρ ∧
      nrd (Q (p + k)) (incl p k (g 1 0) * vec (p + k) x + incl p k (g 1 1)) =
        algebraMap ℝ (C (p + k)) (ρ ^ 2) ∧
      ∀ u : E (p + k), ∃ y : E (p + k), vec (p + k) y = dmap (g.map (incl p k)) x u ∧
        eNorm y = |Δ| * (ρ ^ 2)⁻¹ * eNorm u := by
  have hG := incl_mem_glgGL2 hg k
  have hΔk : pseudodet (Q (p + k)) (g.map (incl p k)) = algebraMap ℝ (C (p + k)) Δ := by
    rw [pseudodet_map_incl, hΔ, AlgHom.commutes]
  obtain ⟨ρ, hρ, hn, h3⟩ := item3_base hG x hx hΔk
  refine ⟨item1_base hG x hx, item2_base hG x hx, fun u => ?_, fun u => ?_, ρ, hρ, hn, h3⟩
  · rw [dmap_apply, dval, pseudodet_map_incl]
    simp only [Matrix.map_apply, incl_reverse]
  · obtain ⟨y, hy, -⟩ := h3 u
    rw [← hy]; exact AffineMoebius.vec_mem_Vec y

/-- **`cor:magic-corollaries`, item (4)** (auto tex `cliff-revised-revision-01-auto.tex`, label
`cor:magic-corollaries`, line 4047):

> 4. `g(x)_n / x_n = (Δ(g)/|Δ(g)|) |g'(x)|`.

Here `x = (x_0, …, x_n) ∈ V_{n+1}` (`m = n + 1`, `k = 1`), as in the use of the corollary in
`thm:isometries-and-mobius` for `x ∈ ℋ^{n+1}`; `x_n` is the last coordinate `x.2 (Fin.last p)`.
`|g'(x)|` is the conformal factor `|Δ| ρ^{-2}` of `magic_corollaries` at `k = 1`, with
`ρ = |cx + d|` given by `nrd (cx + d) = ρ²`. The statement also records `g(x) ∈ V_{n+1}`, which is
needed for `g(x)_n` to make sense.

Divergences: the identity is also given in the multiplied-out form
`g(x)_n = Δ ρ^{-2} x_n`, valid for `x_n = 0`; the quotient form assumes `x_n ≠ 0`.

Proof: `g(x) = ρ^{-2} u w̄` (`u = ax + b`, `w = cx + d`) and the `i_n`-coefficient of `u w̄` is
read off through `psi : C_{n+1} → M₂(C_n)` (`psi_key`): it is `x_n (bc^* - ad^*) = -Δ x_n`,
instead of the tex's "inspection of the `n`th component of `g(x) - g(0)`". -/
theorem magic_corollaries_height {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p))
    {Δ : ℝ} (hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) Δ) (x : E (p + 1))
    (hx : IsUnit (incl p 1 (g 1 0) * vec (p + 1) x + incl p 1 (g 1 1))) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : nrd (Q (p + 1)) (incl p 1 (g 1 0) * vec (p + 1) x + incl p 1 (g 1 1)) =
      algebraMap ℝ (C (p + 1)) (ρ ^ 2)) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧
      y.2 (Fin.last p) = Δ * (ρ ^ 2)⁻¹ * x.2 (Fin.last p) ∧
      (x.2 (Fin.last p) ≠ 0 →
        y.2 (Fin.last p) / x.2 (Fin.last p) = Δ / |Δ| * (|Δ| * (ρ ^ 2)⁻¹)) := by
  have hΔ0 : Δ ≠ 0 := by
    obtain ⟨Δ', hΔ', hpd⟩ := pseudodet_real hg
    have : Δ = Δ' := GMtoGL2.algebraMap_C_injective (by rw [← hΔ, hpd])
    rw [this]; exact hΔ'
  obtain ⟨y, hy, hyn⟩ := item4 hg hΔ x hx hρ
  refine ⟨y, hy, hyn, fun hxn => ?_⟩
  have habs : |Δ| ≠ 0 := abs_ne_zero.2 hΔ0
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0.ne'
  rw [hyn]
  field_simp


end
end CliffAuto.Mobius.MagicCor
