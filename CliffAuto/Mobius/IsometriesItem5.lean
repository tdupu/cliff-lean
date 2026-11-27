import CliffAuto.Representability.SymSpace
import CliffAuto.Clifford.SpinGroupBridge
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators

/-!
# `thm:isometries-and-mobius`, item 5, first isomorphism: `PSL₂(C_n) ≅ SO_{1,n+1}(ℝ)°`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item 5 (line 3905):

> We have the following isomorphisms of groups:
> `PSL₂(C_n) ≅ SO_{1,n+1}(ℝ)° ≅ Isom(ℋ^{n+1})°`.

with `SO_{1,n+1}(ℝ)°` as in `def:so-po-pso` (line 3649) and the remark in the proof (line 3931):
`SO_{1,n+1}(ℝ)° = PSO(1, n+1)`. Only the **first** isomorphism is formalized here; the second
(`Isom(ℋ^{n+1})°`, Riemannian) is out of scope.

## Main declarations

* `psl2EquivSO : PSL2 p ≃* Subgroup.connectedComponentOfOne (SO p)` and `item5_first`
  (its existence), with `psl2EquivSO_mk`: `[g] ↦ (v ↦ ψ(g) v ψ(g)^*)`.
* `phi : SL2 p →* SO p`, `phi_eq_one_iff` (kernel `{±I₂}`), `range_phi` (image `= SO°`).
* `piSO`, `piO_eq_one_iff` (kernel of `Spin → SO` is `{±1}`), `piO_mem_SO`,
  `pair_mem_Rg`, `M0_not_mem_Rg`, `so_subset_of_pairs`, `pair_mem_Cg`, `M0_not_mem_Cg`,
  `mem_Rg_iff_mem_Cg`.

## Conventions

* `C_n = C p` (`p = n - 1` generators), `SL₂(C_n) = SL2 p = glgSL2Subgroup (sumSq (Fin p))`
  (`def:gl2`, `Δ = 1`), as in `Representability/SymSpace.lean`; `PSL2 p = SL2 p ⧸ {±I₂}`.
* `V = ((ℝ^p × (ℝ × ℝ)) × ℝ` and `Q = glgQ (sumSq (Fin p))`, Mathlib's form whose Clifford
  algebra is the paper's `Clf(Q)` (`lem:pre-exceptional`): `Q((w, (y, z)), x) = -|w|² + yz - x²`
  (`QQ_apply`), of signature `(1, n + 1)` (`u0` with `Q = 1`; `u0^⊥` negative definite).
  It is `-1` times the paper's `q - yz + x²`; `SO(Q) = SO(-Q)`, so this is `SO_{1,n+1}(ℝ)`.
* `SO p = TauCeti.QuadraticMap.specialOrthogonalGroup Q`: isometries of `Q` with determinant 1
  (`def:so-po-pso`: `det > 0` on `O(1, n+1)` is `det = 1`).
* Topology (`topGL`, a local instance): `GL(V)` carries the topology induced by
  `g ↦ (matrix of g)` into `GL_{n+2}(ℝ) = M_{n+2}(ℝ)ˣ` (basis `Module.finBasis`); `SO p` has the
  subspace topology. This is the usual matrix (Lie group) topology. `°` is Mathlib's
  `Subgroup.connectedComponentOfOne` (the connected component of `1`).
* `ψ : SL₂(C_n) ≃* Spin_Q(ℝ)` is the workspace's `psiE` (`lem:pre-exceptional`), transported to
  Mathlib's `spinGroup Q` along `glgSpin = spinGroup` (`Clifford/SpinGroupBridge.lean`);
  `Spin → SO` is Tau Ceti's `spinToOrthogonal` (`v ↦ x v x^*`).

## Proof

`φ = π ∘ ψ`. `π(x) ∈ SO`: `x` is a product of an even number of anisotropic vectors
(Lipschitz list + `ℤ/2`-grading), so `π(x)` is that product of reflections. `ker π = {±1}`: an
element acting trivially commutes with all vectors, hence is a scalar
(Tau Ceti `exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul`), and `x x^* = 1`. For the image,
let `m₀ = τ_{u₀} τ_e` (`Q u₀ = 1`, `Q e = -1`). Cartan–Dieudonné (Tau Ceti) and the identity
`τ_a τ_b = (τ_a τ_x) m₀ (τ_y τ_b)` show that any subgroup containing the same-sign pairs
`τ_a τ_b` (`Q(a)Q(b) > 0`) has `SO = H ∪ m₀ H` (`so_subset_of_pairs`). Same-sign pairs lie in
the image (explicit lift `ι(ca) ι(b)`) and in `SO°` (paths of anisotropic vectors: segments to
`u₀`, and the connected set `u₀^⊥ \ {0}`, of dimension `n + 1 ≥ 2`). `m₀` is in neither:
not in the image since a lift would be `r ι(u₀)ι(e)` with spinor norm `-r² = 1`; not in `SO°`
since `g ↦ polar(u₀, g u₀)` is continuous and nonvanishing on `SO`, `= 2` at `1` and `-2` at `m₀`.
Applying `so_subset_of_pairs` to `SO° ∩ image` gives `image = SO°`.

The route of the NIGHT-QUEUE row (spinor kernel open, image of the connected `SL₂`) is not used:
the needed Tau Ceti modules (`Spin/SpecialOrthogonal`, `Spin/Kernel`, `Spin/SpinorNorm`,
`Topology/.../Spin/*`, `Topology/Algebra/Module/GeneralLinearGroup`) are not built in this
workspace, so the kernel, `SO`-membership and identity-component arguments are proved here.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 63) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

noncomputable section

namespace CliffAuto.Mobius.IsometriesItem5

variable {p : ℕ}

abbrev VQ (p : ℕ) := ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ
abbrev QQ (p : ℕ) : QuadraticForm ℝ (VQ p) := glgQ (sumSq (Fin p))

/-- `2` is invertible in `ℝ` (local instance, needed by Tau Ceti's Spin API). -/
@[reducible] def invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

theorem sumSq_apply' (w : Fin p → ℝ) : sumSq (Fin p) w = ∑ i, w i * w i := by
  simp [sumSq, QuadraticMap.weightedSumSquares_apply]

theorem QQ_apply (m : VQ p) :
    QQ p m = -(∑ i, m.1.1 i * m.1.1 i) + m.1.2.1 * m.1.2.2 - m.2 * m.2 := by
  rw [← sumSq_apply']
  simp [QQ, glgQ]
  ring

theorem sum_sq_add (x y : Fin p → ℝ) : ∑ i, (x i + y i) * (x i + y i) =
    ∑ i, x i * x i + 2 * ∑ i, x i * y i + ∑ i, y i * y i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem QQ_polar (a b : VQ p) : QuadraticMap.polar (QQ p) a b =
    -2 * (∑ i, a.1.1 i * b.1.1 i) + (a.1.2.1 * b.1.2.2 + a.1.2.2 * b.1.2.1) - 2 * (a.2 * b.2) := by
  simp only [QuadraticMap.polar, QQ_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_sq_add]
  ring

/-- The unit time-like vector `u₀ = f + g` (`Q u₀ = 1`). -/
def u0 (p : ℕ) : VQ p := ((0, (1, 1)), 0)
/-- The unit space-like vector `e` (`Q e = -1`). -/
def e0 (p : ℕ) : VQ p := ((0, (0, 0)), 1)

@[simp] theorem QQ_u0 : QQ p (u0 p) = 1 := by rw [QQ_apply]; simp [u0]
@[simp] theorem QQ_e0 : QQ p (e0 p) = -1 := by rw [QQ_apply]; simp [e0]
theorem polar_u0 (v : VQ p) : QuadraticMap.polar (QQ p) (u0 p) v = v.1.2.1 + v.1.2.2 := by
  rw [QQ_polar]; simp [u0]; ring
@[simp] theorem polar_u0_e0 : QuadraticMap.polar (QQ p) (u0 p) (e0 p) = 0 := by
  rw [polar_u0]; simp [e0]

theorem QQ_nondegenerate : (QQ p).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro m hm
  have h := (QuadraticMap.mem_radical_iff'.mp hm)
  have hp : ∀ n, QuadraticMap.polar (QQ p) m n = 0 := fun n => by
    simp [QuadraticMap.polar, h.2 n, h.1]
  have hw : ∀ i, m.1.1 i = 0 := fun i => by
    have := hp ((Pi.single i 1, (0, 0)), 0)
    rw [QQ_polar] at this
    simp [Pi.single_apply] at this
    exact this
  have hz := hp ((0, (1, 0)), 0)
  have hy := hp ((0, (0, 1)), 0)
  have hx := hp ((0, (0, 0)), 1)
  rw [QQ_polar] at hz hy hx
  simp at hz hy hx
  rw [Submodule.mem_bot]
  ext i
  · exact hw i
  · exact hy
  · exact hz
  · exact hx

theorem QQ_isUnit : ∃ v, IsUnit (QQ p v) := ⟨u0 p, by rw [QQ_u0]; exact isUnit_one⟩

/-! ### Time/space decomposition along `u₀` -/

/-- The `u₀`-coordinate `s(v) = polar(u₀, v)/2`. -/
def sc (v : VQ p) : ℝ := QuadraticMap.polar (QQ p) (u0 p) v / 2
/-- The component of `v` orthogonal to `u₀`. -/
def wc (v : VQ p) : VQ p := v - sc v • u0 p

theorem polar_u0_u0 : QuadraticMap.polar (QQ p) (u0 p) (u0 p) = 2 := by
  rw [polar_u0]; simp [u0]; norm_num

theorem polar_u0_wc (v : VQ p) : QuadraticMap.polar (QQ p) (u0 p) (wc v) = 0 := by
  simp only [wc, sc, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_u0_u0,
    smul_eq_mul]
  ring

theorem decomp (v : VQ p) : v = sc v • u0 p + wc v := by simp [wc]

theorem QQ_add_perp (s : ℝ) (w : VQ p) (hw : QuadraticMap.polar (QQ p) (u0 p) w = 0) :
    QQ p (s • u0 p + w) = s ^ 2 + QQ p w := by
  rw [QuadraticMap.map_add (QQ p), QuadraticMap.map_smul, QuadraticMap.polar_smul_left, hw, QQ_u0]
  simp; ring

theorem QQ_eq (v : VQ p) : QQ p v = sc v ^ 2 + QQ p (wc v) := by
  conv_lhs => rw [decomp v]
  exact QQ_add_perp _ _ (polar_u0_wc v)

theorem QQ_nonpos_of_perp (w : VQ p) (hw : QuadraticMap.polar (QQ p) (u0 p) w = 0) :
    QQ p w ≤ 0 := by
  rw [polar_u0] at hw
  rw [QQ_apply, show w.1.2.2 = -w.1.2.1 by linarith]
  nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w.1.1 i)),
    mul_self_nonneg w.1.2.1, mul_self_nonneg w.2]

theorem eq_zero_of_perp (w : VQ p) (hw : QuadraticMap.polar (QQ p) (u0 p) w = 0)
    (h0 : QQ p w = 0) : w = 0 := by
  rw [polar_u0] at hw
  have hz : w.1.2.2 = -w.1.2.1 := by linarith
  rw [QQ_apply, hz] at h0
  have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w.1.1 i))
  have hy : w.1.2.1 = 0 := by nlinarith [mul_self_nonneg w.1.2.1, mul_self_nonneg w.2]
  have hx : w.2 = 0 := by nlinarith [mul_self_nonneg w.1.2.1, mul_self_nonneg w.2]
  have hS : ∑ i, w.1.1 i * w.1.1 i = 0 := by nlinarith [mul_self_nonneg w.1.2.1, mul_self_nonneg w.2]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (w.1.1 i))).mp hS
  ext i
  · exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · exact hy
  · rw [hz, hy, neg_zero]; rfl
  · exact hx

/-- A vector with `Q v > 0` has nonzero `u₀`-coordinate. -/
theorem sc_ne_zero_of_pos {v : VQ p} (hv : 0 < QQ p v) : sc v ≠ 0 := by
  intro h
  have := QQ_nonpos_of_perp (wc v) (polar_u0_wc v)
  rw [QQ_eq, h] at hv
  linarith [sq_nonneg (0:ℝ)]

/-! ### Spin and the vector representation -/

open CliffAuto.Representability.SymSpace

theorem Spin_eq : Spin p = spinGroup (QQ p) :=
  SetLike.coe_injective (SpinGroupBridge.glgSpin_eq_spinGroup QQ_nondegenerate QQ_isUnit)

/-- `ψ : SL₂(C_n) ≃* Spin_Q(ℝ)` with Mathlib's `spinGroup` as target. -/
def eSpin : SL2 p ≃* spinGroup (QQ p) := psiE.trans (MulEquiv.submonoidCongr Spin_eq)

theorem coe_eSpin (g : SL2 p) :
    (eSpin g : CliffordAlgebra (QQ p)) = glgPsiC (sumSq (Fin p)) (mat g) := rfl

/-- The vector representation `Spin_Q(ℝ) → O_Q(ℝ)` (Tau Ceti's `spinToOrthogonal`). -/
abbrev piO : spinGroup (QQ p) →* TauCeti.QuadraticMap.orthogonalGroup (QQ p) :=
  spinToOrthogonal (QQ p)

theorem ι_piO (x : spinGroup (QQ p)) (m : VQ p) :
    ι (QQ p) ((piO x : VQ p ≃ₗ[ℝ] VQ p) m) = (x : CliffordAlgebra (QQ p)) * ι (QQ p) m *
      star (x : CliffordAlgebra (QQ p)) := by
  rw [coe_spinToOrthogonal_apply, ι_spinVectorAction_apply]

/-- `ι a ι m ι a = -Q(a) ι(τ_a m)`. -/
theorem ι_conj (a m : VQ p) [Invertible (QQ p a)] :
    ι (QQ p) a * ι (QQ p) m * ι (QQ p) a =
      -(QQ p a) • ι (QQ p) (TauCeti.QuadraticMap.reflection (QQ p) a m) := by
  rw [TauCeti.QuadraticMap.reflection_apply, map_sub, map_smul, smul_sub, smul_smul]
  have h := ι_mul_ι_add_swap (Q := QQ p) a m
  have h2 : ι (QQ p) a * ι (QQ p) m = algebraMap ℝ _ (QuadraticMap.polar (QQ p) a m) -
      ι (QQ p) m * ι (QQ p) a := eq_sub_of_add_eq h
  rw [h2, sub_mul, mul_assoc, ι_sq_scalar, ← Algebra.smul_def, ← Algebra.commutes,
    ← Algebra.smul_def]
  rw [show -QQ p a * (⅟(QQ p a) * QuadraticMap.polar (QQ p) a m) =
    -QuadraticMap.polar (QQ p) a m by rw [← mul_assoc, neg_mul, mul_invOf_self, neg_one_mul]]
  rw [neg_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- The reflection `τ_v` for anisotropic `v`, and `1` otherwise (a total function of `v`). -/
def refl (v : VQ p) : VQ p ≃ₗ[ℝ] VQ p :=
  if h : QQ p v ≠ 0 then
    @TauCeti.QuadraticMap.reflection ℝ _ _ _ _ (QQ p) v (invertibleOfNonzero h)
  else 1

theorem refl_eq (v : VQ p) [Invertible (QQ p v)] :
    refl v = TauCeti.QuadraticMap.reflection (QQ p) v := by
  have h : QQ p v ≠ 0 := (isUnit_of_invertible _).ne_zero
  rw [refl, dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  exact Subsingleton.elim _ _

theorem refl_apply {v : VQ p} (h : QQ p v ≠ 0) (y : VQ p) :
    refl v y = y - ((QQ p v)⁻¹ * QuadraticMap.polar (QQ p) v y) • v := by
  let _ : Invertible (QQ p v) := invertibleOfNonzero h
  rw [refl_eq, TauCeti.QuadraticMap.reflection_apply, invOf_eq_inv]

theorem refl_mem_orthogonal (v : VQ p) : refl v ∈ TauCeti.QuadraticMap.orthogonalGroup (QQ p) := by
  by_cases h : QQ p v ≠ 0
  · let _ : Invertible (QQ p v) := invertibleOfNonzero h
    rw [refl_eq]; exact TauCeti.QuadraticMap.reflection_mem_orthogonalGroup _ _
  · rw [refl, dite_eq_right_of_eq_false (eq_false h)]; exact one_mem _

theorem refl_mul_self (v : VQ p) : refl v * refl v = 1 := by
  by_cases h : QQ p v ≠ 0
  · let _ : Invertible (QQ p v) := invertibleOfNonzero h
    rw [refl_eq]; exact TauCeti.QuadraticMap.reflection_mul_self _ _
  · rw [refl, dite_eq_right_of_eq_false (eq_false h), one_mul]

theorem det_refl {v : VQ p} (h : QQ p v ≠ 0) : LinearEquiv.det (refl v) = -1 := by
  let _ : Invertible (QQ p v) := invertibleOfNonzero h
  rw [refl_eq]; exact TauCeti.QuadraticMap.det_reflection _ _

theorem refl_smul {v : VQ p} (h : QQ p v ≠ 0) {c : ℝ} (hc : c ≠ 0) : refl (c • v) = refl v := by
  let _ : Invertible (QQ p v) := invertibleOfNonzero h
  let _ : Invertible c := invertibleOfNonzero hc
  have h' : QQ p (c • v) ≠ 0 := by
    rw [QuadraticMap.map_smul]; exact mul_ne_zero (mul_ne_zero hc hc) h
  let _ : Invertible (QQ p (c • v)) := invertibleOfNonzero h'
  rw [refl_eq, refl_eq]
  have := TauCeti.QuadraticMap.reflection_smul_eq (QQ p) v c
  simp only at this
  convert this using 2
  exact Subsingleton.elim _ _

/-- `ι a ι m ι a = -Q(a) ι(τ_a m)` with the total `refl`. -/
theorem ι_conj' {a : VQ p} (ha : QQ p a ≠ 0) (m : VQ p) :
    ι (QQ p) a * ι (QQ p) m * ι (QQ p) a = -(QQ p a) • ι (QQ p) (refl a m) := by
  let _ : Invertible (QQ p a) := invertibleOfNonzero ha
  rw [refl_eq, ι_conj]

/-! ### Products of vectors -/

/-- `P(l) = ι v₁ ⋯ ι v_k`. -/
abbrev prodι (l : List (VQ p)) : CliffordAlgebra (QQ p) := (l.map (ι (QQ p))).prod

/-- `T(l) = τ_{v₁} ⋯ τ_{v_k}`. -/
abbrev prodRefl (l : List (VQ p)) : VQ p ≃ₗ[ℝ] VQ p := (l.map refl).prod

theorem prodι_mem_evenOdd (l : List (VQ p)) :
    prodι l ∈ evenOdd (QQ p) (l.length : ZMod 2) := by
  induction l with
  | nil => simpa [prodι] using one_le_evenOdd_zero (QQ p) (Submodule.mem_one.2 ⟨1, map_one _⟩)
  | cons a l ih =>
    simp only [prodι, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    rw [add_comm]
    exact evenOdd_mul_le (QQ p) 1 _ (Submodule.mul_mem_mul (ι_mem_evenOdd_one _ _) ih)

theorem star_prodι_mul (l : List (VQ p)) :
    star (prodι l) * prodι l = algebraMap ℝ _ (l.map (fun v => -QQ p v)).prod := by
  induction l with
  | nil => simp [prodι]
  | cons a l ih =>
    simp only [prodι, List.map_cons, List.prod_cons, star_mul, star_ι] at ih ⊢
    rw [show star (List.map (ι (QQ p)) l).prod * -ι (QQ p) a * (ι (QQ p) a *
      (List.map (ι (QQ p)) l).prod) = -(star (List.map (ι (QQ p)) l).prod *
      (ι (QQ p) a * ι (QQ p) a) * (List.map (ι (QQ p)) l).prod) by noncomm_ring]
    rw [ι_sq_scalar, ← Algebra.commutes, mul_assoc, ih, ← map_mul, ← map_neg]
    congr 1; ring

theorem prodι_conj (l : List (VQ p)) (hl : ∀ v ∈ l, QQ p v ≠ 0) (m : VQ p) :
    prodι l * ι (QQ p) m * star (prodι l) =
      (l.map (fun v => QQ p v)).prod • ι (QQ p) (prodRefl l m) := by
  induction l with
  | nil => simp [prodι, prodRefl]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ih := ih (fun v hv => hl v (List.mem_cons_of_mem a hv))
    simp only [prodι, prodRefl, List.map_cons, List.prod_cons, star_mul, star_ι] at ih ⊢
    rw [show ι (QQ p) a * (List.map (ι (QQ p)) l).prod * ι (QQ p) m *
      (star (List.map (ι (QQ p)) l).prod * -ι (QQ p) a) =
      -(ι (QQ p) a * ((List.map (ι (QQ p)) l).prod * ι (QQ p) m *
        star (List.map (ι (QQ p)) l).prod) * ι (QQ p) a) by noncomm_ring]
    rw [ih, mul_smul_comm, smul_mul_assoc, ι_conj' ha, smul_smul, LinearEquiv.mul_apply]
    rw [← neg_smul]
    congr 1; ring

theorem det_prodRefl (l : List (VQ p)) (hl : ∀ v ∈ l, QQ p v ≠ 0) :
    LinearEquiv.det (prodRefl l) = (-1) ^ l.length := by
  induction l with
  | nil => simp [prodRefl]
  | cons a l ih =>
    simp only [prodRefl, List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ'] at ih ⊢
    rw [det_refl (hl a List.mem_cons_self), ih (fun v hv => hl v (List.mem_cons_of_mem a hv))]

theorem prodRefl_mem_orthogonal (l : List (VQ p)) :
    prodRefl l ∈ TauCeti.QuadraticMap.orthogonalGroup (QQ p) := by
  induction l with
  | nil => simp [prodRefl, one_mem]
  | cons a l ih =>
    simp only [prodRefl, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_mem (refl_mem_orthogonal a) ih

/-- Every element of `Spin_Q(ℝ)` is a product of anisotropic vectors. -/
theorem spin_list (x : spinGroup (QQ p)) :
    ∃ l : List (VQ p), (∀ v ∈ l, QQ p v ≠ 0) ∧ (x : CliffordAlgebra (QQ p)) = prodι l := by
  obtain ⟨u, hu, hux⟩ := x.2.1.1
  obtain ⟨l, hl, hlu⟩ := mem_lipschitzGroup_iff_exists_list.mp hu
  exact ⟨l, fun v hv => (hl v hv).ne_zero, by rw [← hux]; exact hlu⟩

theorem cliff_nontrivial : Nontrivial (CliffordAlgebra (QQ p)) :=
  (CliffordAlgebra.algebraMap_injective (QQ p)).nontrivial

theorem even_length (x : spinGroup (QQ p)) (l : List (VQ p))
    (hx : (x : CliffordAlgebra (QQ p)) = prodι l) : Even l.length := by
  have := cliff_nontrivial (p := p)
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  have h1 : (x : CliffordAlgebra (QQ p)) ∈ evenOdd (QQ p) 1 := by
    have h := prodι_mem_evenOdd l
    rw [hk] at h
    push_cast at h
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add] at h
    rw [hx]; exact h
  have h0 : (x : CliffordAlgebra (QQ p)) ∈ evenOdd (QQ p) 0 :=
    SpinGroupBridge.mem_even_iff_mem_evenOdd.1 (spinGroup.mem_even x.2)
  have hbot := (evenOdd_isCompl (QQ p)).inf_eq_bot
  have hx0 : (x : CliffordAlgebra (QQ p)) = 0 := by
    have : (x : CliffordAlgebra (QQ p)) ∈ evenOdd (QQ p) 0 ⊓ evenOdd (QQ p) 1 := ⟨h0, h1⟩
    rw [hbot] at this
    exact (Submodule.mem_bot ℝ).1 this
  have h1' := spinGroup.star_mul_self_of_mem x.2
  rw [hx0, mul_zero] at h1'
  exact zero_ne_one h1'

theorem prod_map_neg' (l : List (VQ p)) :
    (l.map (fun v => -QQ p v)).prod = (-1) ^ l.length * (l.map (fun v => QQ p v)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih]; ring

theorem prod_QQ_eq_one (x : spinGroup (QQ p)) (l : List (VQ p))
    (hx : (x : CliffordAlgebra (QQ p)) = prodι l) : (l.map (fun v => QQ p v)).prod = 1 := by
  have h := spinGroup.star_mul_self_of_mem x.2
  rw [hx, star_prodι_mul, ← map_one (algebraMap ℝ (CliffordAlgebra (QQ p)))] at h
  have h := CliffordAlgebra.algebraMap_injective (QQ p) h
  rw [prod_map_neg', (even_length x l hx).neg_one_pow, one_mul] at h
  exact h

theorem piO_eq (x : spinGroup (QQ p)) (l : List (VQ p)) (hl : ∀ v ∈ l, QQ p v ≠ 0)
    (hx : (x : CliffordAlgebra (QQ p)) = prodι l) : (piO x : VQ p ≃ₗ[ℝ] VQ p) = prodRefl l := by
  refine LinearEquiv.ext fun m => ?_
  apply ι_injective (QQ p)
  rw [ι_piO, hx, prodι_conj l hl m, prod_QQ_eq_one x l hx, one_smul]

/-- `SO_Q(ℝ) = SO_{1,n+1}(ℝ)`: isometries of `Q` of determinant `1`. -/
abbrev SO (p : ℕ) : Subgroup (VQ p ≃ₗ[ℝ] VQ p) := TauCeti.QuadraticMap.specialOrthogonalGroup (QQ p)

theorem piO_mem_SO (x : spinGroup (QQ p)) : (piO x : VQ p ≃ₗ[ℝ] VQ p) ∈ SO p := by
  obtain ⟨l, hl, hx⟩ := spin_list x
  rw [TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff]
  refine ⟨(piO x).2, ?_⟩
  rw [piO_eq x l hl hx, det_prodRefl l hl, (even_length x l hx).neg_one_pow]

/-- The vector representation `Spin_Q(ℝ) → SO_Q(ℝ)`. -/
def piSO : spinGroup (QQ p) →* SO p :=
  ((TauCeti.QuadraticMap.orthogonalGroup (QQ p)).subtype.comp piO).codRestrict (SO p) piO_mem_SO

theorem coe_piSO (x : spinGroup (QQ p)) : ((piSO x : SO p) : VQ p ≃ₗ[ℝ] VQ p) = piO x := rfl

/-- The map `φ : SL₂(C_n) → SO_Q(ℝ)`, `g ↦ (v ↦ ψ(g) v ψ(g)^*)`. -/
def phi : SL2 p →* SO p := piSO.comp eSpin.toMonoidHom

/-! ### Kernels -/

theorem piO_eq_one_iff (x : spinGroup (QQ p)) :
    piO x = 1 ↔ (x : CliffordAlgebra (QQ p)) = 1 ∨ (x : CliffordAlgebra (QQ p)) = -1 := by
  constructor
  · intro h
    have hc : ∀ m, (x : CliffordAlgebra (QQ p)) * ι (QQ p) m = ι (QQ p) m * x := fun m => by
      have h1 := ι_piO x m
      rw [h] at h1
      change ι (QQ p) m = _ at h1
      calc (x : CliffordAlgebra (QQ p)) * ι (QQ p) m
          = (x : CliffordAlgebra (QQ p)) * ι (QQ p) m * (star (x : CliffordAlgebra (QQ p)) * x) := by
            rw [spinGroup.star_mul_self_of_mem x.2, mul_one]
        _ = ι (QQ p) m * x := by rw [← mul_assoc, ← h1]
    obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (QQ p) QQ_nondegenerate
      (x : CliffordAlgebra (QQ p)) (fun m => by rw [spinGroup.involute_eq x.2]; exact hc m)
    have h2 := spinGroup.star_mul_self_of_mem x.2
    rw [hr, star_algebraMap, ← map_mul, ← map_one (algebraMap ℝ (CliffordAlgebra (QQ p)))] at h2
    have h3 := mul_self_eq_one_iff.mp (CliffordAlgebra.algebraMap_injective (QQ p) h2)
    rcases h3 with rfl | rfl
    · left; rw [hr, map_one]
    · right; rw [hr, map_neg, map_one]
  · intro h
    apply Subtype.ext
    refine LinearEquiv.ext fun m => ?_
    apply ι_injective (QQ p)
    rw [ι_piO]
    rcases h with h | h <;> rw [h] <;> simp

theorem glgPsiC_neg_one : glgPsiC (sumSq (Fin p)) (-1) = -1 := by
  simp [glgPsiC, map_neg]

theorem phi_eq_one_iff (g : SL2 p) : phi g = 1 ↔ mat g = 1 ∨ mat g = -1 := by
  have : phi g = 1 ↔ piO (eSpin g) = 1 := by
    constructor
    · intro h; apply Subtype.ext; exact congrArg (fun y : SO p => (y : VQ p ≃ₗ[ℝ] VQ p)) h
    · intro h; apply Subtype.ext
      change ((piO (eSpin g) : _) : VQ p ≃ₗ[ℝ] VQ p) = 1
      rw [h]; rfl
  have e1 : glgPsiC (sumSq (Fin p)) (mat g) = 1 ↔ mat g = 1 := by
    rw [← glgPsiC_one (q := sumSq (Fin p))]; exact glgPsiC_injective.eq_iff
  have e2 : glgPsiC (sumSq (Fin p)) (mat g) = -1 ↔ mat g = -1 := by
    rw [← glgPsiC_neg_one]; exact glgPsiC_injective.eq_iff
  rw [this, piO_eq_one_iff, coe_eSpin, e1, e2]

/-! ### Reflection pairs -/

/-- The pair `m₀ = τ_{u₀} τ_e` (time and space reflection). -/
def M0 (p : ℕ) : VQ p ≃ₗ[ℝ] VQ p := refl (u0 p) * refl (e0 p)

theorem u0_ne : QQ p (u0 p) ≠ 0 := by rw [QQ_u0]; norm_num
theorem e0_ne : QQ p (e0 p) ≠ 0 := by rw [QQ_e0]; norm_num

theorem refl_comm_u0_e0 : refl (u0 p) * refl (e0 p) = refl (e0 p) * refl (u0 p) := by
  refine LinearEquiv.ext fun y => ?_
  simp only [LinearEquiv.mul_apply, refl_apply u0_ne, refl_apply e0_ne,
    QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, polar_u0_e0,
    QuadraticMap.polar_comm (QQ p) (e0 p) (u0 p), smul_eq_mul, mul_zero, sub_zero]
  simp only [QQ_u0, QQ_e0]
  module

theorem M0_mul_self : M0 p * M0 p = 1 := by
  rw [M0, mul_assoc, ← mul_assoc (refl (e0 p)), ← refl_comm_u0_e0, mul_assoc, refl_mul_self,
    mul_one]
  exact refl_mul_self _

/-- Conjugating a reflection by an isometry: `g τ_a = τ_{g a} g`. -/
theorem mul_refl {g : VQ p ≃ₗ[ℝ] VQ p} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup (QQ p))
    {a : VQ p} (ha : QQ p a ≠ 0) : g * refl a = refl (g a) * g := by
  have hga : QQ p (g a) = QQ p a := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hg a
  have ha' : QQ p (g a) ≠ 0 := by rw [hga]; exact ha
  refine LinearEquiv.ext fun y => ?_
  simp only [LinearEquiv.mul_apply, refl_apply ha, refl_apply ha', map_sub, map_smul,
    TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hg, hga]

theorem M0_mem_orthogonal : M0 p ∈ TauCeti.QuadraticMap.orthogonalGroup (QQ p) :=
  mul_mem (refl_mem_orthogonal _) (refl_mem_orthogonal _)

theorem M0_conj_pair {a b : VQ p} (ha : QQ p a ≠ 0) (hb : QQ p b ≠ 0) :
    M0 p * (refl a * refl b) * M0 p = refl (M0 p a) * refl (M0 p b) := by
  calc M0 p * (refl a * refl b) * M0 p = (M0 p * refl a) * (refl b * M0 p) := by
        simp only [mul_assoc]
    _ = refl (M0 p a) * (M0 p * refl b) * M0 p := by
        rw [mul_refl M0_mem_orthogonal ha]; simp only [mul_assoc]
    _ = refl (M0 p a) * refl (M0 p b) := by
        rw [mul_refl M0_mem_orthogonal hb, mul_assoc, mul_assoc, M0_mul_self, mul_one]

theorem QQ_M0 (a : VQ p) : QQ p (M0 p a) = QQ p a :=
  TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup M0_mem_orthogonal a

/-- Same-sign pairs: `Q a Q b > 0`. -/
def SameSign (a b : VQ p) : Prop := 0 < QQ p a * QQ p b

/-- **Pair generation modulo `m₀`.** If a subgroup `H` of `GL(V)` contains every pair `τ_a τ_b`
with `Q(a) Q(b) > 0`, then every `g ∈ SO_Q(ℝ)` lies in `H ∪ m₀ H`. -/
theorem so_subset_of_pairs (H : Subgroup (VQ p ≃ₗ[ℝ] VQ p))
    (hH : ∀ a b, SameSign a b → refl a * refl b ∈ H) :
    ∀ g ∈ SO p, g ∈ H ∨ M0 p * g ∈ H := by
  -- closure of `Good f := f ∈ H ∨ m₀ f ∈ H` under left multiplication
  have hM : ∀ f, (f ∈ H ∨ M0 p * f ∈ H) → (M0 p * f ∈ H ∨ M0 p * (M0 p * f) ∈ H) := by
    intro f hf
    rw [← mul_assoc, M0_mul_self, one_mul]
    exact hf.symm
  have hS : ∀ a b, SameSign a b → ∀ f, (f ∈ H ∨ M0 p * f ∈ H) →
      (refl a * refl b * f ∈ H ∨ M0 p * (refl a * refl b * f) ∈ H) := by
    intro a b hab f hf
    have ha : QQ p a ≠ 0 := fun h => by simp [SameSign, h] at hab
    have hb : QQ p b ≠ 0 := fun h => by simp [SameSign, h] at hab
    rcases hf with hf | hf
    · exact Or.inl (mul_mem (hH a b hab) hf)
    · right
      have : M0 p * (refl a * refl b * f) =
          (M0 p * (refl a * refl b) * M0 p) * (M0 p * f) := by
        simp only [mul_assoc]
        rw [← mul_assoc (M0 p) (M0 p) f, M0_mul_self, one_mul]
      rw [this, M0_conj_pair ha hb]
      exact mul_mem (hH _ _ (by unfold SameSign; rw [QQ_M0, QQ_M0]; exact hab)) hf
  have hP : ∀ a b, QQ p a ≠ 0 → QQ p b ≠ 0 → ∀ f, (f ∈ H ∨ M0 p * f ∈ H) →
      (refl a * refl b * f ∈ H ∨ M0 p * (refl a * refl b * f) ∈ H) := by
    intro a b ha hb f hf
    by_cases hab : SameSign a b
    · exact hS a b hab f hf
    · -- mixed signs: `τ_a τ_b = (τ_a τ_x) m₀ (τ_y τ_b)` with same-sign outer pairs
      have hmix : QQ p a * QQ p b < 0 := lt_of_le_of_ne (not_lt.mp hab) (mul_ne_zero ha hb)
      have key : ∃ x y, SameSign a x ∧ SameSign y b ∧
          refl a * refl b = refl a * refl x * M0 p * (refl y * refl b) := by
        rcases lt_or_gt_of_ne ha with ha' | ha'
        · have hb' : 0 < QQ p b := by nlinarith
          refine ⟨e0 p, u0 p, ?_, ?_, ?_⟩
          · unfold SameSign; rw [QQ_e0]; nlinarith
          · unfold SameSign; rw [QQ_u0]; nlinarith
          · rw [M0, refl_comm_u0_e0]
            simp only [mul_assoc]
            rw [← mul_assoc (refl (e0 p)) (refl (e0 p)), refl_mul_self, one_mul,
              ← mul_assoc (refl (u0 p)) (refl (u0 p)), refl_mul_self, one_mul]
        · have hb' : QQ p b < 0 := by nlinarith
          refine ⟨u0 p, e0 p, ?_, ?_, ?_⟩
          · unfold SameSign; rw [QQ_u0]; nlinarith
          · unfold SameSign; rw [QQ_e0]; nlinarith
          · rw [M0]
            simp only [mul_assoc]
            rw [← mul_assoc (refl (u0 p)) (refl (u0 p)), refl_mul_self, one_mul,
              ← mul_assoc (refl (e0 p)) (refl (e0 p)), refl_mul_self, one_mul]
      obtain ⟨x, y, hx, hy, hxy⟩ := key
      have h1 := hS y b hy f hf
      have h2 := hM _ h1
      have h3 := hS a x hx _ h2
      rw [hxy]
      simpa only [mul_assoc] using h3
  -- induction on Cartan--Dieudonné words of even length
  have hlist : ∀ n : ℕ, ∀ l : List (TauCeti.QuadraticMap.orthogonalGroup (QQ p)),
      l.length = 2 * n → (∀ r ∈ l, ∃ (v : VQ p) (_ : Invertible (QQ p v)),
        TauCeti.QuadraticMap.reflectionOrthogonal (QQ p) v = r) →
      ((l.prod : _) : VQ p ≃ₗ[ℝ] VQ p) ∈ H ∨ M0 p * ((l.prod : _) : VQ p ≃ₗ[ℝ] VQ p) ∈ H := by
    intro n
    induction n with
    | zero =>
      intro l hl _
      rw [List.length_eq_zero_iff.mp hl]
      left; simp [one_mem]
    | succ n ih =>
      intro l hl hr
      match l, hl with
      | r₁ :: r₂ :: rest, hl =>
        have hrest : rest.length = 2 * n := by simp at hl; omega
        obtain ⟨v₁, i₁, h₁⟩ := hr r₁ List.mem_cons_self
        obtain ⟨v₂, i₂, h₂⟩ := hr r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have ih' := ih rest hrest (fun r hr' => hr r (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hr')))
        have hv₁ : QQ p v₁ ≠ 0 := (isUnit_of_invertible _).ne_zero
        have hv₂ : QQ p v₂ ≠ 0 := (isUnit_of_invertible _).ne_zero
        have hc : ((r₁ :: r₂ :: rest).prod : VQ p ≃ₗ[ℝ] VQ p) =
            refl v₁ * refl v₂ * ((rest.prod : _) : VQ p ≃ₗ[ℝ] VQ p) := by
          rw [List.prod_cons, List.prod_cons, Subgroup.coe_mul, Subgroup.coe_mul, ← h₁, ← h₂,
            TauCeti.QuadraticMap.coe_reflectionOrthogonal,
            TauCeti.QuadraticMap.coe_reflectionOrthogonal, refl_eq, refl_eq, mul_assoc]
        rw [hc]
        exact hP v₁ v₂ hv₁ hv₂ _ ih'
  intro g hg
  have hgO := (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mp hg)
  obtain ⟨l, hlr, -, hlg⟩ :=
    TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq (QQ p) QQ_nondegenerate ⟨g, hgO.1⟩
  have hdet := TauCeti.QuadraticMap.det_list_prod_of_reflectionOrthogonal (QQ p) l hlr
  rw [hlg] at hdet
  change LinearEquiv.det g = _ at hdet
  rw [hgO.2] at hdet
  have hev : Even l.length := by
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hdet
    have := congrArg (fun u : ℝˣ => (u : ℝ)) hdet
    norm_num at this
  obtain ⟨n, hn⟩ := hev
  have := hlist n l (by omega) hlr
  rwa [hlg] at this

/-! ### The image of `Spin_Q(ℝ)` -/

/-- The image of `Spin_Q(ℝ)` in `GL(V)`. -/
def Rg (p : ℕ) : Subgroup (VQ p ≃ₗ[ℝ] VQ p) :=
  ((TauCeti.QuadraticMap.orthogonalGroup (QQ p)).subtype.comp piO).range

theorem mem_Rg {f : VQ p ≃ₗ[ℝ] VQ p} : f ∈ Rg p ↔
    ∃ x : spinGroup (QQ p), ((piO x : TauCeti.QuadraticMap.orthogonalGroup (QQ p)) : VQ p ≃ₗ[ℝ] VQ p) = f :=
  Iff.rfl

theorem SameSign.ne_zero_left {a b : VQ p} (h : SameSign a b) : QQ p a ≠ 0 := fun h0 => by
  simp [SameSign, h0] at h
theorem SameSign.ne_zero_right {a b : VQ p} (h : SameSign a b) : QQ p b ≠ 0 := fun h0 => by
  simp [SameSign, h0] at h

/-- Same-sign pairs lift to `Spin_Q(ℝ)`: `τ_a τ_b = π(ι(c a) ι(b))`, `c = (Q(a)Q(b))^{-1/2}`. -/
theorem pair_mem_Rg {a b : VQ p} (hab : SameSign a b) : refl a * refl b ∈ Rg p := by
  have ha := hab.ne_zero_left
  have hb := hab.ne_zero_right
  set c : ℝ := (Real.sqrt (QQ p a * QQ p b))⁻¹ with hcdef
  have hsq : Real.sqrt (QQ p a * QQ p b) * Real.sqrt (QQ p a * QQ p b) = QQ p a * QQ p b :=
    Real.mul_self_sqrt hab.le
  have hspos : 0 < Real.sqrt (QQ p a * QQ p b) := Real.sqrt_pos.2 hab
  have hc : c ≠ 0 := inv_ne_zero hspos.ne'
  have hcc : c * c * (QQ p a * QQ p b) = 1 := by
    rw [hcdef, ← mul_inv, hsq, inv_mul_cancel₀ hab.ne']
  have hnorm : QQ p (c • a) * QQ p b = 1 := by
    rw [QuadraticMap.map_smul, smul_eq_mul]
    calc c * c * QQ p a * QQ p b = c * c * (QQ p a * QQ p b) := by ring
      _ = 1 := hcc
  let x : spinGroup (QQ p) := ⟨ι (QQ p) (c • a) * ι (QQ p) b,
    ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one _ _ hnorm⟩
  have hca : QQ p (c • a) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hnorm; exact zero_ne_one hnorm
  refine ⟨x, ?_⟩
  have := piO_eq x [c • a, b] (by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hca
    · exact hb) (by simp [x, prodι])
  change (piO x : VQ p ≃ₗ[ℝ] VQ p) = _
  rw [this]
  simp [prodRefl, refl_smul ha hc]

/-- `m₀ = τ_{u₀} τ_e` is not in the image of `Spin_Q(ℝ)` (its spinor norm is `-1`). -/
theorem M0_not_mem_Rg : M0 p ∉ Rg p := by
  rintro ⟨x, hx⟩
  change (piO x : VQ p ≃ₗ[ℝ] VQ p) = M0 p at hx
  set X : CliffordAlgebra (QQ p) := (x : CliffordAlgebra (QQ p))
  set z : CliffordAlgebra (QQ p) := prodι [u0 p, e0 p]
  have hl : ∀ v ∈ [u0 p, e0 p], QQ p v ≠ 0 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact u0_ne
    · exact e0_ne
  have hzz : star z * z = -1 := by
    rw [star_prodι_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, QQ_u0, QQ_e0]
    norm_num
  have hzconj : ∀ m, z * ι (QQ p) m * star z = -ι (QQ p) (M0 p m) := by
    intro m
    rw [prodι_conj _ hl m]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, QQ_u0, QQ_e0,
      prodRefl, M0, LinearEquiv.mul_apply, mul_one]
    norm_num
  have hxconj : ∀ m, X * ι (QQ p) m * star X = ι (QQ p) (M0 p m) := by
    intro m; rw [← ι_piO, hx]
  have hsx : star X * X = 1 := spinGroup.star_mul_self_of_mem x.2
  have hxs : X * star X = 1 := spinGroup.mul_star_self_of_mem x.2
  -- `y = X^* z` commutes with every vector
  have hzι : ∀ m, z * ι (QQ p) m = ι (QQ p) (M0 p m) * z := by
    intro m
    calc z * ι (QQ p) m = -(z * ι (QQ p) m * (star z * z)) := by rw [hzz]; simp
      _ = -(z * ι (QQ p) m * star z) * z := by noncomm_ring
      _ = ι (QQ p) (M0 p m) * z := by rw [hzconj]; simp
  have hιX : ∀ m, ι (QQ p) m * star X = star X * ι (QQ p) (M0 p m) := by
    intro m
    calc ι (QQ p) m * star X = star X * (X * ι (QQ p) m * star X) := by
          rw [← mul_assoc, ← mul_assoc, hsx, one_mul]
      _ = star X * ι (QQ p) (M0 p m) := by rw [hxconj]
  have hinv_z : involute z = z := by
    simp [z, prodι, involute_ι]
  have hinv_sX : involute (star X) = star X :=
    spinGroup.involute_eq (spinGroup.star_mem x.2)
  obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (QQ p) QQ_nondegenerate
    (star X * z) (fun m => by
      rw [map_mul, hinv_sX, hinv_z, mul_assoc, hzι, ← mul_assoc, ← mul_assoc, hιX])
  have hz : z = r • X := by
    calc z = X * (star X * z) := by rw [← mul_assoc, hxs, one_mul]
      _ = r • X := by rw [hr, ← Algebra.commutes, Algebra.smul_def]
  have h2 : star z * z = algebraMap ℝ _ (r * r) := by
    rw [hz, CliffordAlgebra.star_smul, smul_mul_smul_comm, hsx, Algebra.smul_def, mul_one]
  rw [hzz, ← map_one (algebraMap ℝ (CliffordAlgebra (QQ p))), ← map_neg] at h2
  have h3 := CliffordAlgebra.algebraMap_injective (QQ p) h2
  nlinarith [mul_self_nonneg r]

/-! ### The topology of `SO_Q(ℝ)` -/

section Topology

variable (p) in
/-- A basis of `V = ℝ^{n+2}` (Mathlib's `Module.finBasis`). -/
def bQ : Module.Basis (Fin (Module.finrank ℝ (VQ p))) ℝ (VQ p) := Module.finBasis ℝ (VQ p)

variable (p) in
/-- `M_{n+2}(ℝ)`, the matrices in the basis `bQ`. -/
abbrev MatQ := Matrix (Fin (Module.finrank ℝ (VQ p))) (Fin (Module.finrank ℝ (VQ p))) ℝ

variable (p) in
/-- The matrix of a linear automorphism in the basis `bQ`, as an element of `GL_{n+2}(ℝ)`. -/
def toGLM : (VQ p ≃ₗ[ℝ] VQ p) →* (MatQ p)ˣ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (bQ p)).toMonoidHom).comp
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (VQ p)).symm.toMonoidHom

theorem toGLM_apply (g : VQ p ≃ₗ[ℝ] VQ p) (i j : Fin (Module.finrank ℝ (VQ p))) :
    ((toGLM p g : (MatQ p)ˣ) : MatQ p) i j = (bQ p).repr (g (bQ p j)) i := by
  change LinearMap.toMatrixAlgEquiv (bQ p) (g : Module.End ℝ (VQ p)) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply]; rfl

theorem toGLM_inv_apply (g : VQ p ≃ₗ[ℝ] VQ p) (i j : Fin (Module.finrank ℝ (VQ p))) :
    (((toGLM p g)⁻¹ : (MatQ p)ˣ) : MatQ p) i j = (bQ p).repr (g.symm (bQ p j)) i := by
  rw [← map_inv, toGLM_apply]; rfl

variable (p) in
/-- **The topology of `GL(V)`**: induced from `GL_{n+2}(ℝ) ⊂ M_{n+2}(ℝ)` (matrix entries of `g`
and of `g⁻¹`) through the basis `bQ`. On `SO_Q(ℝ)` this is the usual matrix (Lie group)
topology. -/
@[reducible] def topGL : TopologicalSpace (VQ p ≃ₗ[ℝ] VQ p) :=
  TopologicalSpace.induced (toGLM p) inferInstance

attribute [local instance] topGL

theorem isTopologicalGroup_GL : IsTopologicalGroup (VQ p ≃ₗ[ℝ] VQ p) :=
  isTopologicalGroup_induced (toGLM p)

attribute [local instance] isTopologicalGroup_GL

theorem continuous_entry (i j : Fin (Module.finrank ℝ (VQ p))) :
    Continuous fun g : VQ p ≃ₗ[ℝ] VQ p => (bQ p).repr (g (bQ p j)) i := by
  have h : Continuous fun g : VQ p ≃ₗ[ℝ] VQ p => ((toGLM p g : (MatQ p)ˣ) : MatQ p) :=
    Units.continuous_val.comp continuous_induced_dom
  simpa only [toGLM_apply] using h.matrix_elem i j

theorem continuous_GL_of {X : Type*} [TopologicalSpace X] {f : X → VQ p ≃ₗ[ℝ] VQ p}
    (h1 : ∀ i j, Continuous fun x => (bQ p).repr (f x (bQ p j)) i)
    (h2 : ∀ i j, Continuous fun x => (bQ p).repr ((f x).symm (bQ p j)) i) : Continuous f := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine continuous_matrix fun i j => ?_
    simpa only [Function.comp_apply, toGLM_apply] using h1 i j
  · refine continuous_matrix fun i j => ?_
    simpa only [Function.comp_apply, toGLM_inv_apply] using h2 i j

theorem continuous_linear (L : VQ p →ₗ[ℝ] ℝ) : Continuous L := L.continuous_of_finiteDimensional

theorem continuous_QQ : Continuous fun v : VQ p => QQ p v := by
  have he : (fun v : VQ p => QQ p v) = fun v =>
      -(∑ i, v.1.1 i * v.1.1 i) + v.1.2.1 * v.1.2.2 - v.2 * v.2 := funext QQ_apply
  rw [he]
  fun_prop

theorem refl_entry {v : VQ p} (h : QQ p v ≠ 0) (i j : Fin (Module.finrank ℝ (VQ p))) :
    (bQ p).repr (refl v (bQ p j)) i = (bQ p).repr (bQ p j) i -
      (QQ p v)⁻¹ * QuadraticMap.polarBilin (QQ p) (bQ p j) v * (bQ p).repr v i := by
  rw [refl_apply h, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, mul_assoc]

theorem refl_symm (v : VQ p) : (refl v).symm = refl v := by
  by_cases h : QQ p v ≠ 0
  · let _ : Invertible (QQ p v) := invertibleOfNonzero h
    rw [refl_eq]; exact TauCeti.QuadraticMap.reflection_symm _ _
  · rw [refl, dite_eq_right_of_eq_false (eq_false h)]; rfl

variable (p) in
/-- The anisotropic vectors. -/
abbrev Aniso := {v : VQ p // QQ p v ≠ 0}

theorem continuous_refl : Continuous fun v : Aniso p => refl v.1 := by
  have hf : ∀ i j, Continuous fun v : Aniso p => (bQ p).repr (refl v.1 (bQ p j)) i := by
    intro i j
    have : (fun v : Aniso p => (bQ p).repr (refl v.1 (bQ p j)) i) = fun v =>
        (bQ p).repr (bQ p j) i - (QQ p v.1)⁻¹ *
          QuadraticMap.polarBilin (QQ p) (bQ p j) v.1 * (bQ p).repr v.1 i :=
      funext fun v => refl_entry v.2 i j
    rw [this]
    exact continuous_const.sub ((((continuous_QQ.comp continuous_subtype_val).inv₀
      fun v => v.2).mul ((continuous_linear _).comp continuous_subtype_val)).mul
      ((continuous_linear ((bQ p).coord i)).comp continuous_subtype_val))
  refine continuous_GL_of hf ?_
  simpa only [refl_symm] using hf

theorem pair_mem_SO (a b : Aniso p) : refl a.1 * refl b.1 ∈ SO p := by
  rw [TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff]
  refine ⟨mul_mem (refl_mem_orthogonal _) (refl_mem_orthogonal _), ?_⟩
  rw [map_mul, det_refl a.2, det_refl b.2]
  norm_num

/-- `(a, b) ↦ τ_a τ_b ∈ SO_Q(ℝ)` on pairs of anisotropic vectors. -/
def pairSO (a b : Aniso p) : SO p := ⟨refl a.1 * refl b.1, pair_mem_SO a b⟩

theorem continuous_pairSO_left (b : Aniso p) : Continuous fun a => pairSO a b :=
  (continuous_refl.mul continuous_const).subtype_mk _

theorem continuous_pairSO_right (a : Aniso p) : Continuous fun b => pairSO a b :=
  (continuous_const.mul continuous_refl).subtype_mk _

/-! ### Paths of anisotropic vectors -/

variable (p) in
/-- `W = u₀^⊥`, a negative definite subspace of dimension `n + 1`. -/
def Wp : Submodule ℝ (VQ p) := LinearMap.ker (QuadraticMap.polarBilin (QQ p) (u0 p))

theorem mem_Wp {w : VQ p} : w ∈ Wp p ↔ QuadraticMap.polar (QQ p) (u0 p) w = 0 := by
  rw [Wp, LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]

theorem neg_of_W {w : VQ p} (hw : w ∈ Wp p) (h0 : w ≠ 0) : QQ p w < 0 :=
  lt_of_le_of_ne (QQ_nonpos_of_perp w (mem_Wp.1 hw)) fun h => h0 (eq_zero_of_perp w (mem_Wp.1 hw) h)

theorem rank_Wp : 1 < Module.rank ℝ (Wp p) := by
  have he : e0 p ∈ Wp p := mem_Wp.2 polar_u0_e0
  have hf : (((0, (1, -1)), 0) : VQ p) ∈ Wp p := mem_Wp.2 (by rw [polar_u0]; norm_num)
  have hli : LinearIndependent ℝ ![(⟨e0 p, he⟩ : Wp p), ⟨((0, (1, -1)), 0), hf⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg Subtype.val hst
    have h1 := congrArg (fun v : VQ p => v.2) h
    have h2 := congrArg (fun v : VQ p => v.1.2.1) h
    simp [e0] at h1 h2
    exact ⟨h1, h2⟩
  have := hli.cardinal_le_rank
  rw [Cardinal.mk_fin] at this
  exact lt_of_lt_of_le (by norm_num) this

theorem joined_W {w₁ w₂ : VQ p} (h₁ : w₁ ∈ Wp p) (h₁' : w₁ ≠ 0) (h₂ : w₂ ∈ Wp p)
    (h₂' : w₂ ≠ 0) :
    Joined (⟨w₁, (neg_of_W h₁ h₁').ne⟩ : Aniso p) ⟨w₂, (neg_of_W h₂ h₂').ne⟩ := by
  have hpc := isPathConnected_compl_singleton_of_one_lt_rank rank_Wp (0 : Wp p)
  have hm : ∀ {w : VQ p} (hw : w ∈ Wp p), w ≠ 0 → (⟨w, hw⟩ : Wp p) ∈ ({0}ᶜ : Set (Wp p)) :=
    fun hw h0 hmem => h0 (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem))
  have hj := hpc.joinedIn _ (hm h₁ h₁') _ (hm h₂ h₂')
  let ψ : ({0}ᶜ : Set (Wp p)) → Aniso p := fun x =>
    ⟨x.1.1, (neg_of_W x.1.2 fun h => x.2 (Set.mem_singleton_iff.mpr (Subtype.ext h))).ne⟩
  have hψ : Continuous ψ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact hj.joined_subtype.map hψ

theorem joined_pos (a : Aniso p) (ha : 0 < QQ p a.1) :
    ∃ a' : Aniso p, Joined a' a ∧ refl a'.1 = refl (u0 p) := by
  set s := sc a.1
  set w := wc a.1
  have hs : s ≠ 0 := sc_ne_zero_of_pos ha
  have hw : QQ p w ≤ 0 := QQ_nonpos_of_perp w (polar_u0_wc a.1)
  have hsw : s ^ 2 + QQ p w = QQ p a.1 := (QQ_eq a.1).symm
  have hQ : ∀ t : unitInterval, QQ p (s • u0 p + (t : ℝ) • w) ≠ 0 := by
    intro t
    rw [QQ_add_perp _ _ (by rw [QuadraticMap.polar_smul_right, polar_u0_wc, smul_zero]),
      QuadraticMap.map_smul]
    have h0 := t.2.1
    have h1 := t.2.2
    apply ne_of_gt
    rw [smul_eq_mul]
    have ht2 : (t : ℝ) * t ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht2) (neg_nonneg.2 hw)]
  have hQ0 : QQ p (s • u0 p) ≠ 0 := by simpa using hQ 0
  refine ⟨⟨s • u0 p, hQ0⟩, ⟨{
    toFun := fun t => ⟨s • u0 p + (t : ℝ) • w, hQ t⟩
    continuous_toFun := (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
    source' := by ext1; simp
    target' := by ext1; simp only [Set.Icc.coe_one, one_smul]; exact (decomp a.1).symm }⟩, ?_⟩
  exact refl_smul u0_ne hs

theorem joined_neg (a : Aniso p) (ha : QQ p a.1 < 0) :
    ∃ a' : Aniso p, Joined a' a ∧ refl a'.1 = refl (e0 p) := by
  set s := sc a.1
  set w := wc a.1
  have hsw : s ^ 2 + QQ p w = QQ p a.1 := (QQ_eq a.1).symm
  have hQ : ∀ t : unitInterval, QQ p (((t : ℝ) * s) • u0 p + w) ≠ 0 := by
    intro t
    rw [QQ_add_perp _ _ (polar_u0_wc a.1)]
    have h0 := t.2.1
    have h1 := t.2.2
    apply ne_of_lt
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg s),
      sq_nonneg s]
  have hwW : w ∈ Wp p := mem_Wp.2 (polar_u0_wc a.1)
  have hw0 : w ≠ 0 := by
    intro h; rw [h, QuadraticMap.map_zero] at hsw; nlinarith [sq_nonneg s]
  have heW : e0 p ∈ Wp p := mem_Wp.2 polar_u0_e0
  have he0 : e0 p ≠ 0 := fun h => e0_ne (by rw [h, QuadraticMap.map_zero])
  have hpath : Joined (⟨w, (neg_of_W hwW hw0).ne⟩ : Aniso p) a := ⟨{
    toFun := fun t => ⟨((t : ℝ) * s) • u0 p + w, hQ t⟩
    continuous_toFun := (((continuous_subtype_val.mul continuous_const).smul
      continuous_const).add continuous_const).subtype_mk _
    source' := by ext1; simp
    target' := by ext1; simp only [Set.Icc.coe_one, one_mul]; exact (decomp a.1).symm }⟩
  exact ⟨⟨e0 p, (neg_of_W heW he0).ne⟩, (joined_W heW he0 hwW hw0).trans hpath, rfl⟩

theorem joined_pairSO {a a' b b' : Aniso p} (ha : Joined a' a) (hb : Joined b' b) :
    Joined (pairSO a' b') (pairSO a b) :=
  (ha.map (continuous_pairSO_left b')).trans (hb.map (continuous_pairSO_right a))

variable (p) in
/-- The identity component `SO_Q(ℝ)°`, as a subgroup of `GL(V)`. -/
def Cg : Subgroup (VQ p ≃ₗ[ℝ] VQ p) := (Subgroup.connectedComponentOfOne (SO p)).map (SO p).subtype

theorem mem_Cg_iff (g : SO p) :
    (g : VQ p ≃ₗ[ℝ] VQ p) ∈ Cg p ↔ g ∈ Subgroup.connectedComponentOfOne (SO p) :=
  ⟨fun ⟨x, hx, hxg⟩ => by rwa [show x = g from Subtype.ext hxg] at hx, fun h => ⟨g, h, rfl⟩⟩

/-- Same-sign reflection pairs lie in the identity component. -/
theorem pair_mem_Cg {a b : VQ p} (hab : SameSign a b) : refl a * refl b ∈ Cg p := by
  let A : Aniso p := ⟨a, hab.ne_zero_left⟩
  let B : Aniso p := ⟨b, hab.ne_zero_right⟩
  have key : ∃ a' b' : Aniso p, Joined a' A ∧ Joined b' B ∧ refl a'.1 * refl b'.1 = 1 := by
    rcases lt_or_gt_of_ne hab.ne_zero_left with ha | ha
    · have hb : QQ p b < 0 := by
        by_contra h; have h := not_lt.mp h; unfold SameSign at hab; nlinarith
      obtain ⟨a', h1, h2⟩ := joined_neg A ha
      obtain ⟨b', h3, h4⟩ := joined_neg B hb
      exact ⟨a', b', h1, h3, by rw [h2, h4, refl_mul_self]⟩
    · have hb : 0 < QQ p b := by
        by_contra h; have h := not_lt.mp h; unfold SameSign at hab; nlinarith
      obtain ⟨a', h1, h2⟩ := joined_pos A ha
      obtain ⟨b', h3, h4⟩ := joined_pos B hb
      exact ⟨a', b', h1, h3, by rw [h2, h4, refl_mul_self]⟩
  obtain ⟨a', b', h1, h2, h3⟩ := key
  have hj := joined_pairSO h1 h2
  have h1' : pairSO a' b' = 1 := Subtype.ext h3
  rw [h1'] at hj
  exact ⟨pairSO A B, pathComponent_subset_component _ hj, rfl⟩

/-! ### `m₀` is not in the identity component -/

theorem continuous_eval_u0 : Continuous fun g : VQ p ≃ₗ[ℝ] VQ p => g (u0 p) := by
  have he : (fun g : VQ p ≃ₗ[ℝ] VQ p => g (u0 p)) = fun g =>
      ∑ j, (bQ p).repr (u0 p) j • ∑ i, (bQ p).repr (g (bQ p j)) i • bQ p i := by
    funext g
    conv_lhs => rw [← (bQ p).sum_repr (u0 p)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (bQ p).sum_repr]
  rw [he]
  refine continuous_finsetSum _ fun j _ => ?_
  have hc : Continuous fun g : VQ p ≃ₗ[ℝ] VQ p =>
      ∑ i, (bQ p).repr (g (bQ p j)) i • bQ p i :=
    continuous_finsetSum _ fun i _ => (continuous_entry i j).smul continuous_const
  exact hc.const_smul ((bQ p).repr (u0 p) j)

/-- The time-orientation function `g ↦ polar(u₀, g u₀)`. -/
def fT (g : SO p) : ℝ := QuadraticMap.polarBilin (QQ p) (u0 p) ((g : VQ p ≃ₗ[ℝ] VQ p) (u0 p))

theorem continuous_fT : Continuous (fT (p := p)) :=
  (continuous_linear _).comp (continuous_eval_u0.comp continuous_subtype_val)

theorem fT_ne_zero (g : SO p) : fT g ≠ 0 := by
  have hO := (TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mp g.2).1
  have hq : QQ p ((g : VQ p ≃ₗ[ℝ] VQ p) (u0 p)) = 1 := by
    rw [TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hO, QQ_u0]
  have := sc_ne_zero_of_pos (v := (g : VQ p ≃ₗ[ℝ] VQ p) (u0 p)) (by rw [hq]; norm_num)
  intro h
  apply this
  rw [sc, ← QuadraticMap.polarBilin_apply_apply]
  change fT g / 2 = 0
  rw [h, zero_div]

theorem M0_u0 : M0 p (u0 p) = -u0 p := by
  rw [M0, LinearEquiv.mul_apply, refl_apply e0_ne, QuadraticMap.polar_comm, polar_u0_e0, mul_zero,
    zero_smul, sub_zero, refl_apply u0_ne, polar_u0_u0, QQ_u0]
  norm_num
  module

theorem M0_not_mem_Cg : M0 p ∉ Cg p := by
  rintro ⟨g, hg, hgM⟩
  have hgM' : (g : VQ p ≃ₗ[ℝ] VQ p) = M0 p := hgM
  have hS := (isPreconnected_connectedComponent (x := (1 : SO p))).image _
    (continuous_fT (p := p)).continuousOn
  have h2 : (2 : ℝ) ∈ fT '' connectedComponent (1 : SO p) :=
    ⟨1, mem_connectedComponent, by
      show QuadraticMap.polarBilin (QQ p) (u0 p) (u0 p) = 2
      rw [QuadraticMap.polarBilin_apply_apply, polar_u0_u0]⟩
  have hm2 : (-2 : ℝ) ∈ fT '' connectedComponent (1 : SO p) :=
    ⟨g, hg, by
      simp only [fT]
      rw [hgM', M0_u0, map_neg, QuadraticMap.polarBilin_apply_apply, polar_u0_u0]⟩
  obtain ⟨x, -, hx⟩ := hS.Icc_subset hm2 h2 (show (0 : ℝ) ∈ Set.Icc (-2) 2 from
    ⟨by norm_num, by norm_num⟩)
  exact fT_ne_zero x hx

/-! ### The image of `Spin_Q(ℝ)` is the identity component -/

theorem mem_Rg_iff_mem_Cg (g : SO p) :
    (g : VQ p ≃ₗ[ℝ] VQ p) ∈ Rg p ↔ (g : VQ p ≃ₗ[ℝ] VQ p) ∈ Cg p := by
  have hG := so_subset_of_pairs (Cg p ⊓ Rg p) (fun a b h => ⟨pair_mem_Cg h, pair_mem_Rg h⟩)
    (g : VQ p ≃ₗ[ℝ] VQ p) g.2
  constructor
  · intro hR
    rcases hG with h | h
    · exact h.1
    · exfalso
      apply M0_not_mem_Rg (p := p)
      have : M0 p = (M0 p * g) * (g : VQ p ≃ₗ[ℝ] VQ p)⁻¹ := by group
      rw [this]
      exact mul_mem h.2 (inv_mem hR)
  · intro hC
    rcases hG with h | h
    · exact h.2
    · exfalso
      apply M0_not_mem_Cg (p := p)
      have : M0 p = (M0 p * g) * (g : VQ p ≃ₗ[ℝ] VQ p)⁻¹ := by group
      rw [this]
      exact mul_mem h.1 (inv_mem hC)

/-- **The image of `φ : SL₂(C_n) → SO_Q(ℝ)` is the identity component `SO_Q(ℝ)°`.** -/
theorem range_phi : phi.range = Subgroup.connectedComponentOfOne (SO p) := by
  ext y
  rw [MonoidHom.mem_range, ← mem_Cg_iff, ← mem_Rg_iff_mem_Cg, mem_Rg]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨eSpin g, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨eSpin.symm x, Subtype.ext ?_⟩
    change ((piO (eSpin (eSpin.symm x)) : _) : VQ p ≃ₗ[ℝ] VQ p) = _
    rw [MulEquiv.apply_symm_apply, hx]

variable (p) in
/-- `{±1} ⊂ SL₂(C_n)`, i.e. `{g : g = I₂ or g = -I₂}` (as the kernel of `φ`, with this carrier). -/
def pmOne : Subgroup (SL2 p) :=
  phi.ker.copy {g | mat g = 1 ∨ mat g = -1}
    (Set.ext fun g => (phi_eq_one_iff g).symm)

theorem mem_pmOne (g : SL2 p) : g ∈ pmOne p ↔ mat g = 1 ∨ mat g = -1 := Iff.rfl

theorem pmOne_eq_ker : pmOne p = phi.ker := Subgroup.copy_eq _ _ _

instance pmOne_normal : (pmOne p).Normal := by rw [pmOne_eq_ker]; infer_instance

variable (p) in
/-- `PSL₂(C_n) = SL₂(C_n)/{±1}`. -/
abbrev PSL2 := SL2 p ⧸ pmOne p

/-- **`thm:isometries-and-mobius` (5), first isomorphism** (line 3905 of the auto tex):
"`PSL₂(C_n) ≅ SO_{1,n+1}(ℝ)°`". The group isomorphism `[g] ↦ (v ↦ ψ(g) v ψ(g)^*)` from
`PSL₂(C_n) = SL₂(C_n)/{±I₂}` onto the identity component (matrix topology) of `SO_Q(ℝ)`,
`Q` of signature `(1, n+1)`.

Divergences: `C_n` is `C p` with `n = p + 1` (every `n ≥ 1`); `SO_{1,n+1}(ℝ)` is realized as
`SO` of the explicit form `Q = -|w|² + yz - x²` on `ℝ^{n+2}` rather than of
`x₀² - x₁² - ⋯ - x_{n+1}²` (isometric forms; no isomorphism to the diagonal model is
constructed); the topology is the matrix topology in the basis `Module.finBasis`. The second
isomorphism (with `Isom(ℋ^{n+1})°`) is not formalized. -/
def psl2EquivSO : PSL2 p ≃* Subgroup.connectedComponentOfOne (SO p) :=
  (QuotientGroup.quotientMulEquivOfEq pmOne_eq_ker).trans
    ((QuotientGroup.quotientKerEquivRange phi).trans (MulEquiv.subgroupCongr range_phi))

theorem psl2EquivSO_mk (g : SL2 p) :
    ((psl2EquivSO (g : PSL2 p) : SO p) : VQ p ≃ₗ[ℝ] VQ p) = piO (eSpin g) := rfl

theorem item5_first : Nonempty (PSL2 p ≃* Subgroup.connectedComponentOfOne (SO p)) :=
  ⟨psl2EquivSO⟩

end Topology

end CliffAuto.Mobius.IsometriesItem5

