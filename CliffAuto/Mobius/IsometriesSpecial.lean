import CliffAuto.Mobius.IsometriesSO
import CliffAuto.Mobius.AffineMoebius
import TauCeti.LinearAlgebra.Reflection
import Mathlib.Tactic.Module

/-!
# `thm:isometries-and-mobius`, item 2: the rotations `x ↦ a x (a')^{-1}` are special orthogonal

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item `item:factorization-in-gm`, and the remark after
its proof: "special orthogonal transformations (which we call rotations) `x ↦ a x a^*` or
`x ↦ a x (a')^{-1}` for `a ∈ C_n^×`".

`CliffAuto/Mobius/IsometriesSO.lean` (`rotation_orthogonal`) proves that for `a` in the Clifford
group `C_n^×` the rotation `x ↦ a x (a')^{-1}` restricts to a linear isometry `T` of `V_n` with
`det T = ±1`. This file proves `det T = +1` (`rotation_special`), the "special" of the remark.
The manuscript's source for this is [Waterman1993, Theorem 2].

## Method

* `lem:generated-by-clifford-vectors` (`AffineMoebius.mem_closure_of_mem`, from
  `Clifford/Generation.generated_by_clifford_vectors`) writes a unit of `C_n^×` as a product of
  invertible Clifford vectors and their inverses (which are again Clifford vectors).
* `a ↦ T_a` is multiplicative (`isRotationOf_mul`), and `T_a` is unique (`rotation_unique`).
* For a Clifford vector `v = r + w ≠ 0` (`N = |v|² = r² + |w|²`) the identity
  `v y v = 2⟨v, ȳ⟩ v - N ȳ` (`vec_mul_vec_mul_vec`) shows
  `T_v = -(R_v ∘ bar)`, where `bar(y₀, y') = (y₀, -y')` and `R_v` is the reflection in `v^⊥`
  (`isRotationOf_vec`). So `det T_v = (-1)^{p+1} · (-1) · (-1)^p = 1` (`det_Tv`), with `p = n - 1`.

So, unlike an ordinary Lipschitz-group reflection, the twist by `(a')^{-1}` makes every single
`T_v` a rotation (in the plane spanned by `1` and `v`), and no parity argument is needed.

Conventions as in `IsometriesSO.lean`: `C_n = C p`, `p = n - 1`; `V_n` is parametrised by
`E p = ℝ × ℝ^p` via `vec`; `(a')^{-1}` is `Ring.inverse (involute a)`; the determinant is taken
on `E p`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code, NIGHT-QUEUE item 9) on 2026-11-13, working for Taylor Dupuy. All Lean statements and
proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity of the
statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.IsometriesSpecial

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation CliffAuto.Mobius.Inverses
open CliffAuto.Mobius.MagicCor CliffAuto.Mobius.Isometries CliffAuto.Mobius.IsometriesSO

local instance instInvertibleTwoIS : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

variable {p : ℕ}

/-- `T` is the restriction of `y ↦ x y (x')^{-1}` to `V_n` (in coordinates `E p`). -/
def IsRotationOf (x : C p) (T : E p →ₗ[ℝ] E p) : Prop :=
  ∀ y, vec p (T y) = x * vec p y * Ring.inverse (involute x)

theorem rotation_unique {x : C p} {T T' : E p →ₗ[ℝ] E p} (h : IsRotationOf x T)
    (h' : IsRotationOf x T') : T = T' :=
  LinearMap.ext fun y => vec_injective' (by rw [h y, h' y])

theorem isRotationOf_one : IsRotationOf ((1 : (C p)ˣ) : C p) LinearMap.id := by
  intro y
  simp [Ring.inverse_one]

theorem isRotationOf_mul (x y : (C p)ˣ) {T S : E p →ₗ[ℝ] E p}
    (hT : IsRotationOf (x : C p) T) (hS : IsRotationOf (y : C p) S) :
    IsRotationOf ((x * y : (C p)ˣ) : C p) (T ∘ₗ S) := by
  intro z
  let ix : (C p)ˣ := Units.map (involute : C p →ₐ[ℝ] C p).toMonoidHom x
  let iy : (C p)ˣ := Units.map (involute : C p →ₐ[ℝ] C p).toMonoidHom y
  have hx : involute (x : C p) = (ix : C p) := rfl
  have hy : involute (y : C p) = (iy : C p) := rfl
  have hxy : involute ((x * y : (C p)ˣ) : C p) = ((ix * iy : (C p)ˣ) : C p) := by
    rw [Units.val_mul, map_mul, hx, hy, Units.val_mul]
  rw [LinearMap.comp_apply, hT, hS, hxy, hx, hy, Ring.inverse_unit, Ring.inverse_unit,
    Ring.inverse_unit, mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]

/-! ### The rotation of a single Clifford vector -/

/-- `bar(y₀, y') = (y₀, -y')`, the conjugation `x ↦ x̄` of `V_n` in coordinates. -/
def barE (p : ℕ) : E p →ₗ[ℝ] E p := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem barE_apply (y : E p) : barE p y = (y.1, -y.2) := rfl

theorem det_neg_id {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    LinearMap.det (-LinearMap.id : M →ₗ[ℝ] M) = (-1) ^ Module.finrank ℝ M := by
  rw [← neg_one_smul ℝ (LinearMap.id : M →ₗ[ℝ] M), LinearMap.det_smul, LinearMap.det_id,
    mul_one]

theorem finrank_E (p : ℕ) : Module.finrank ℝ (E p) = 1 + p := by
  simp [E, W, Module.finrank_prod]

theorem det_barE : LinearMap.det (barE p) = (-1) ^ p := by
  rw [barE, LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_neg_id]
  simp [W]

/-- `y ↦ 2⟨v, y⟩ / |v|²`, so that `y ↦ y - fv v y • v` is the reflection in `v^⊥`. -/
def fv (v : E p) : Module.Dual ℝ (E p) :=
  (v.1 ^ 2 + Q p v.2)⁻¹ • ((2 * v.1) • LinearMap.fst ℝ ℝ (W p) +
    (QuadraticMap.polarBilin (Q p) v.2) ∘ₗ LinearMap.snd ℝ ℝ (W p))

theorem fv_apply (v y : E p) :
    fv v y = (v.1 ^ 2 + Q p v.2)⁻¹ * (2 * v.1 * y.1 + QuadraticMap.polar (Q p) v.2 y.2) := by
  simp [fv, smul_eq_mul, mul_assoc]
  ring

theorem fv_self {v : E p} (hv : v.1 ^ 2 + Q p v.2 ≠ 0) : fv v v = 2 := by
  rw [fv_apply, QuadraticMap.polar_self, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- The rotation of `V_n` attached to a nonzero Clifford vector `v`: `-(R_v ∘ bar)`. -/
def Tv (v : E p) (hv : v.1 ^ 2 + Q p v.2 ≠ 0) : E p →ₗ[ℝ] E p :=
  -((Module.reflection (fv_self hv)).toLinearMap ∘ₗ barE p)

theorem Tv_apply (v : E p) (hv : v.1 ^ 2 + Q p v.2 ≠ 0) (y : E p) :
    Tv v hv y = fv v (barE p y) • v - barE p y := by
  simp [Tv, Module.reflection_apply]

/-- `det T_v = 1`. -/
theorem det_Tv (v : E p) (hv : v.1 ^ 2 + Q p v.2 ≠ 0) : LinearMap.det (Tv v hv) = 1 := by
  rw [Tv, ← neg_one_smul ℝ (_ : E p →ₗ[ℝ] E p), LinearMap.det_smul, LinearMap.det_comp,
    ← LinearEquiv.coe_det, Module.det_reflection, det_barE, finrank_E]
  rw [show ((-1 : ℝˣ) : ℝ) = -1 from rfl,
    show ((-1 : ℝ) ^ (1 + p) * (-1 * (-1) ^ p)) = (-1) ^ (2 * (p + 1)) by ring, pow_mul]
  norm_num

/-- `v y v = 2⟨v, ȳ⟩ v - |v|² ȳ` for Clifford vectors `v = r + w`, `y = y₀ + u`. -/
theorem vec_mul_vec_mul_vec (r y0 : ℝ) (w u : W p) :
    vec p (r, w) * vec p (y0, u) * vec p (r, w) =
      (2 * r * y0 - QuadraticMap.polar (Q p) w u) • vec p (r, w) -
        (r ^ 2 + Q p w) • vec p (y0, -u) := by
  have hp : QuadraticMap.polar (⇑(-(Q p))) w u = -QuadraticMap.polar (Q p) w u := by
    have hn : ∀ z, (-(Q p)) z = -(Q p z) := fun _ => rfl
    simp only [QuadraticMap.polar, hn]; ring
  have h1 : clfι (Q p) w * clfι (Q p) w = (-(Q p w)) • (1 : C p) := by
    rw [clfι_sq, Algebra.algebraMap_eq_smul_one, neg_smul]
  have hsw : clfι (Q p) w * clfι (Q p) u + clfι (Q p) u * clfι (Q p) w =
      (-QuadraticMap.polar (Q p) w u) • (1 : C p) := by
    rw [clfι, ι_mul_ι_add_swap, hp, Algebra.algebraMap_eq_smul_one]
  have h2 : clfι (Q p) w * clfι (Q p) u =
      -(clfι (Q p) u * clfι (Q p) w) - QuadraticMap.polar (Q p) w u • (1 : C p) := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_right_comm, hsw, neg_smul,
      neg_add_cancel]
  have h3 : clfι (Q p) w * clfι (Q p) u * clfι (Q p) w =
      (-QuadraticMap.polar (Q p) w u) • clfι (Q p) w + (Q p w) • clfι (Q p) u := by
    have hn : (-(Q p)) w = -(Q p w) := rfl
    rw [clfι, ι_mul_ι_mul_ι, hp, hn, map_sub, map_smul, map_smul]
    module
  simp only [vec_apply, Algebra.algebraMap_eq_smul_one, map_neg]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [h3, h1, h2]
  module

/-- For an invertible Clifford vector `x = vec v`, `T_v` is the rotation `y ↦ x y (x')^{-1}`. -/
theorem isRotationOf_vec (v : E p) (hv : v.1 ^ 2 + Q p v.2 ≠ 0) :
    IsRotationOf (vec p v) (Tv v hv) := by
  intro y
  rw [rho_eq_smul hv (nrd_vec_E v), reverse_vec]
  obtain ⟨r, w⟩ := v
  obtain ⟨y0, u⟩ := y
  rw [vec_mul_vec_mul_vec, Tv_apply, map_sub, map_smul, fv_apply]
  simp only [barE_apply, QuadraticMap.polar_neg_right]
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hv, one_smul]
  congr 2

/-- Every rotation attached to an invertible Clifford vector has determinant `1`. -/
theorem det_of_mem_vecUnits {x : (C p)ˣ} (hx : x ∈ vecUnits (Q p)) {T : E p →ₗ[ℝ] E p}
    (hT : IsRotationOf (x : C p) T) : LinearMap.det T = 1 := by
  obtain ⟨v, hv⟩ := CliffAuto.Mobius.GMtoGL2.vec_of_mem hx
  have hN : v.1 ^ 2 + Q p v.2 ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := CliffAuto.Mobius.AffineMoebius.Q_anisotropic p v.1 v.2 (by rw [← sq]; exact h0)
    have : (x : C p) = 0 := by
      rw [← hv, show v = 0 from Prod.ext h1 h2, map_zero]
    exact x.ne_zero this
  have hT' : IsRotationOf (x : C p) (Tv v hN) := hv ▸ isRotationOf_vec v hN
  rw [rotation_unique hT hT', det_Tv]

/-- Every rotation attached to an element of the group generated by invertible Clifford vectors
has determinant `1`. -/
theorem det_of_mem_closure {u : (C p)ˣ} (hu : u ∈ Subgroup.closure (vecUnits (Q p))) :
    ∀ T : E p →ₗ[ℝ] E p, IsRotationOf (u : C p) T → LinearMap.det T = 1 := by
  induction hu using Subgroup.closure_induction'' with
  | mem x hx => exact fun T hT => det_of_mem_vecUnits hx hT
  | inv_mem x hx => exact fun T hT => det_of_mem_vecUnits (inv_mem_vecUnits (Q p) hx) hT
  | one => exact fun T hT => by rw [rotation_unique hT isRotationOf_one, LinearMap.det_id]
  | mul x y hx hy ihx ihy =>
    intro T hT
    obtain ⟨Tx, hTx, -⟩ :=
      rotation_orthogonal (CliffAuto.Mobius.AffineMoebius.mem_of_mem_closure hx)
    obtain ⟨Ty, hTy, -⟩ :=
      rotation_orthogonal (CliffAuto.Mobius.AffineMoebius.mem_of_mem_closure hy)
    rw [rotation_unique hT (isRotationOf_mul x y hTx hTy), LinearMap.det_comp, ihx Tx hTx,
      ihy Ty hTy, mul_one]

/-! ### The main result -/

/-- **`thm:isometries-and-mobius`, item 2: rotations are special orthogonal** (auto tex line 3899
and the remark after the proof, "special orthogonal transformations (which we call rotations)
`x ↦ a x a^*` or `x ↦ a x (a')^{-1}` for `a ∈ C_n^×`"; source [Waterman1993, Theorem 2]).
For `a ∈ C_n^×` (the Clifford group), the rotation `x ↦ a x (a')^{-1}` restricts to a linear map
`T` of `V_n` which preserves the Euclidean norm and has `det T = 1`, so `T ∈ SO_n(ℝ)`.

Divergences: none in the statement beyond the conventions of `IsometriesSO.rotation_orthogonal`
(`V_n` in coordinates `E p = ℝ × ℝ^p`, `n = p + 1`, determinant on `E p`). Surjectivity onto
`SO_n(ℝ)` (the rest of Waterman's exact sequence) is not claimed here. -/
theorem rotation_special {a : C p} (ha : a ∈ cliffordGroup (Q p)) :
    ∃ T : E p →ₗ[ℝ] E p,
      (∀ x, vec p (T x) = a * vec p x * Ring.inverse (involute a)) ∧
      (∀ x, (T x).1 ^ 2 + Q p (T x).2 = x.1 ^ 2 + Q p x.2) ∧
      (∀ x, eNorm (T x) = eNorm x) ∧
      LinearMap.det T = 1 := by
  obtain ⟨T, h1, h2, h3, -⟩ := rotation_orthogonal ha
  obtain ⟨u, rfl⟩ := ha.2
  exact ⟨T, h1, h2, h3,
    det_of_mem_closure (CliffAuto.Mobius.AffineMoebius.mem_closure_of_mem ha) T h1⟩

/-- `Isometries.item2` with special orthogonal rotations: every element of `GM(n)` is, on `D_n`,
a composite of basic maps (`IsBasicMap`), and every rotation `x ↦ a x (a')^{-1}` with
`a ∈ C_n^×` restricts to an element of `SO_n(ℝ)` on `V_n`. The extension of the factorization
to `S^n` recorded in `Isometries.item2` remains open. -/
theorem item2_special {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    (∃ fs : List (C p → C p), (∀ f ∈ fs, IsBasicMap f) ∧
      ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) → gmap g x = compList fs (vec p x)) ∧
    ∀ a ∈ cliffordGroup (Q p), ∃ T : E p →ₗ[ℝ] E p,
      (∀ x, vec p (T x) = a * vec p x * Ring.inverse (involute a)) ∧
      (∀ x, eNorm (T x) = eNorm x) ∧ LinearMap.det T = 1 :=
  ⟨item2 hg, fun _ ha =>
    let ⟨T, h1, _, h3, h4⟩ := rotation_special ha
    ⟨T, h1, h3, h4⟩⟩

end CliffAuto.Mobius.IsometriesSpecial

