import CliffAuto.CasesLarge.Lemmas

/-!
# §15: the case `(-1,-1,-1,-1 / ℚ)`

`cliff-revised.tex`, `sec:1-1-1-1`, `sec:c5-oddball` (lines 7266–7380).

Sign convention: the paper's `Clf(W,q)` (with `v² = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`. Here `i₁² = … = i₄² = -1`, so `(-1,-1,-1,-1 / ℚ)` is
`Clf(ℚ⁴, x₁²+…+x₄²)`, i.e. Mathlib's `CliffordAlgebra (-(x₁²+…+x₄²))`; the
Clifford vectors are `V = span(i₀ = 1, i₁, …, i₄) ≅ ℚ⁵`. We use the concrete
model `CliffCases.Cl 4 (fun _ => -1)` (divergence: explicit structure
constants, not Mathlib's `CliffordAlgebra`), coordinates on the 16 blades in
bitmask order.

* `𝒪_{5,0}`: the maximal order with code spanned by `01111`, i.e. containing
  `(i₁+i₂+i₃+i₄)/2`; its basis is the ring closure of `ℤ[i₁,…,i₄]`,
  `(i₁+i₂+i₃+i₄)/2` and `(1+i₁₂₃₄)/2` (referee S15-07: the three extensions
  agree).
* `𝒪_{5,!}`: the maximal order with trivial code. Its basis was computed as
  `v 𝒪_{5,0} v⁻¹`, `v = 1 + i₂ + i₁i₂ + i₂i₃i₄` (the proof of
  `rem:not-invariant`), but in Lean it is just an explicit lattice; we prove
  independently that it is an order containing `ℤ[i₁,…,i₄]` of index `4096`
  and that it is the conjugate.

Proved: Clifford relations and associativity of the model, both lattices are
orders containing `ℤ[i₁,…,i₄]` with index `4096`, the code elements, and the
conjugacy `v 𝒪_{5,0} v⁻¹ = 𝒪_{5,!}`. Stated with `sorry`: maximality, the
list of six maximal orders, the unit-group orders `1152` and `1920`, the
non-existence part of `rem:not-invariant`, `Vec(𝒪_{5,!}) = ℤ⁵`, and the
fundamental domain `prop:fd-inf-oddball`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code,
via a workflow orchestration script) working for Taylor Dupuy, 2026-11-08.
The basis matrices and their inverses were computed by the agent in Python with
exact rational arithmetic, adapting the referee scripts
(`ai/2026-11-08-referee-cliff-revised/sec-13-15-cases-large.md`); the Lean
kernel re-checks every fact that is marked proved. Responsibility for the
mathematics stays with the human authors; no human has reviewed this file yet.
-/

namespace CliffCases.C1111

open CliffCases Matrix

/-- The signature `(-1,-1,-1,-1)`. -/
abbrev G : Fin 4 → ℤ := fun _ => -1

/-- The paper's `(-1,-1,-1,-1 / ℚ)` (= Mathlib's
`CliffordAlgebra (-(x₁²+…+x₄²))`), concrete model. -/
abbrev A := Cl 4 G

def e (k : ℕ) : A := Cl.blade k

/-- Clifford relations: `i_j² = -1` and `i_j i_k = -i_k i_j` (`j ≠ k`), where
`i_j = e (2^(j-1))`. -/
theorem clifford_relations :
    ∀ j ∈ [1, 2, 4, 8], ∀ k ∈ [1, 2, 4, 8],
      (j = k → e j * e k = -1) ∧ (j ≠ k → e j * e k = -(e k * e j)) := by
  decide +kernel

theorem cocycle : cocycleCheck 4 G = true := by decide +kernel

/-- The model is associative. -/
theorem mul_assoc' (x y z : A) : x * (y * z) = x * y * z :=
  mul_assoc_of_cocycle cocycle x y z

def Λ₀ : AddSubgroup A := lat (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ)

def O50B : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, 0, 0, 1/4, 0, 1/4, 1/4, 0, 0, 1/4, 3/4, 0, 1/4, 0, 0, 3/4;
    0, 1/4, 1/4, 0, 1/4, 0, 0, 1/4, 1/4, 0, 0, 3/4, 0, 1/4, 3/4, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0;
    0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 0, 0, 1/2;
    0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 1/2, 0, 0, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def O50D : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![4, 0, 0, -2, 0, -2, -2, 0, 0, -2, 0, 0, 2, 0, 0, -1;
    0, 4, -2, 0, -2, 0, 0, -2, -2, 0, 0, 0, 0, 2, -1, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def O5bB : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4;
    0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 0, 0;
    0, 0, 1/2, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 1/2, 0;
    0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 1/2;
    0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 1/2, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 1/2;
    0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 0, 1/2, 0, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def O5bD : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![4, -2, -2, -2, -2, -2, -2, 5, -2, -2, -2, 5, -2, 5, 5, 5;
    0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0;
    0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1;
    0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem O50_inv : O50B * O50D = 1 ∧ O50D * O50B = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)
theorem O5b_inv : O5bB * O5bD = 1 ∧ O5bD * O5bB = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)

/-- `𝒪_{5,0}`. -/
def O50 : AddSubgroup A := lat O50B
/-- `𝒪_{5,!}`. -/
def O5b : AddSubgroup A := lat O5bB

set_option maxHeartbeats 0 in
/-- `𝒪_{5,0}` and `𝒪_{5,!}` are orders. -/
theorem orders : IsOrder O50 ∧ IsOrder O5b := by
  constructor
  · apply lat_isOrder O50B O50D O50_inv.1 O50_inv.2 <;> decide +kernel
  · apply lat_isOrder O5bB O5bD O5b_inv.1 O5b_inv.2 <;> decide +kernel

theorem Λ₀_le : Λ₀ ≤ O50 ∧ Λ₀ ≤ O5b := by
  constructor
  · apply lat_le_lat_of_check _ O50B O50D O50_inv.1 O50_inv.2; decide +kernel
  · apply lat_le_lat_of_check _ O5bB O5bD O5b_inv.1 O5b_inv.2; decide +kernel

theorem index4096 (B D : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ) (h1 : B * D = 1) (h2 : D * B = 1)
    (hle : Λ₀ ≤ lat B) (hT : D.BlockTriangular id) (hd : ∏ i, D i i = 4096) :
    Λ₀.relIndex (lat B) = 4096 := by
  have h := relIndex_lat (g := G) 1 1 B D (Matrix.one_mul 1) (Matrix.one_mul 1) h1 h2 hle
  rw [Matrix.one_mul, Matrix.det_of_isUpperTriangular hT, hd] at h
  exact_mod_cast h

/-- `[𝒪_{5,0} : ℤ[i₁,…,i₄]] = [𝒪_{5,!} : ℤ[i₁,…,i₄]] = 4096` (referee S15-08:
discriminant `2⁴⁰ = 2⁶⁴ / 4096²`). -/
theorem index_4096 : Λ₀.relIndex O50 = 4096 ∧ Λ₀.relIndex O5b = 4096 := by
  constructor
  · refine index4096 O50B O50D O50_inv.1 O50_inv.2 Λ₀_le.1 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · decide +kernel
  · refine index4096 O5bB O5bD O5b_inv.1 O5b_inv.2 Λ₀_le.2 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · decide +kernel

/-- `(i₁+i₂+i₃+i₄)/2`. -/
def s01111 : A := Cl.mk ![0, 1/2, 1/2, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 0, 0, 0, 0]
/-- `(1+i₁₂₃₄)/2`. -/
def h1234 : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2]

/-- The code of `𝒪_{5,0}` contains `01111` (l. 7272–7276): `(i₁+i₂+i₃+i₄)/2 ∈ 𝒪_{5,0}`;
also `(1+i₁₂₃₄)/2 ∈ 𝒪_{5,0}`; and `(i₁+i₂+i₃+i₄)/2 ∉ 𝒪_{5,!}`. -/
theorem code_elements : s01111 ∈ O50 ∧ h1234 ∈ O50 ∧ s01111 ∉ O5b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [O50, ← latCheck_iff O50B O50D O50_inv.1 O50_inv.2]; decide +kernel
  · rw [O50, ← latCheck_iff O50B O50D O50_inv.1 O50_inv.2]; decide +kernel
  · rw [O5b, ← latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2]; decide +kernel

/-- `Vec(𝒪_{5,!}) = ℤ⁵` (trivial code, l. 7278; referee S15-08). Stated, not
proved. -/
theorem vec_O5b (x : A) (hx : Cl.IsVec x) : x ∈ O5b ↔ x ∈ Λ₀ := by
  sorry

/-- **Maximality** (l. 7268–7291): `𝒪_{5,0}` and `𝒪_{5,!}` are maximal
orders. Stated, not proved (referee: discriminant `2⁴⁰`; completeness of the
list of six maximal orders is an imported Magma computation). -/
theorem maximal : IsMaximalOrder O50 ∧ IsMaximalOrder O5b := by
  sorry

/-- `v = 1 + i₂ + i₁i₂ + i₂i₃i₄` and its inverse
`v⁻¹ = (1 - 2 i₂ - i₁₂ - i₃₄ + i₁₂₃₄)/4`. -/
def v : A := Cl.mk ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def v' : A := Cl.mk ![1/4, 0, -1/2, -1/4, 0, 0, 0, 0, 0, 0, 0, 0, -1/4, 0, 0, 1/4]

theorem v_inv : v * v' = 1 ∧ v' * v = 1 := by decide +kernel

/-- `v` is not in the Clifford monoid: `v v̄ = 4 - 2 i₁₃₄ + 2 i₂₃₄` is not a
scalar. -/
theorem v_not_clifford : ¬ ∃ q : ℚ, v * Cl.conj v = q • (1 : A) := by
  rintro ⟨q, hq⟩
  have h1 : Cl.coords (v * Cl.conj v) 13 = -2 := by decide +kernel
  rw [hq] at h1
  change q * (if (13 : Fin (2 ^ 4)).val = 0 then 1 else 0) = -2 at h1
  norm_num at h1

/-- **Conjugacy** (proof of `rem:not-invariant`, l. 7326–7328):
`v 𝒪_{5,0} v⁻¹ = 𝒪_{5,!}` for `v = 1 + i₂ + i₁i₂ + i₂i₃i₄`. -/
theorem v_conj : ∀ y, y ∈ O5b ↔ ∃ x ∈ O50, y = v * x * v' := by
  refine conj_lat_eq mul_assoc' v' v v_inv.2 v_inv.1 O50B O5bB (fun i => ?_) (fun i => ?_)
  · rw [← latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2]
    revert i; decide +kernel
  · rw [← latCheck_iff O50B O50D O50_inv.1 O50_inv.2]
    revert i; decide +kernel

/-- **Unit groups** (proof of `rem:not-invariant`, l. 7320–7321, and l. 7346):
`|𝒪_{[5,1,4]}^×| = 1152` and `|𝒪_{5,!}^×| = 1920`, counting **Clifford**
units (`cliffordUnits`). The ring unit groups are infinite here
(`Clf ⊗ ℝ ≅ M₂(ℍ)`; `N = ((1+i₁₂₃₄)/2)·i₁ ∈ 𝒪_{5,0}` has `N² = 0`), so a
statement with ring units is false; the fidelity review of 2026-11-08 proved
its negation. Stated, not proved. -/
theorem units_card : (cliffordUnits O50).ncard = 1152 ∧ (cliffordUnits O5b).ncard = 1920 := by
  sorry

/-- A `ℚ`-algebra automorphism of the Clifford algebra preserving the Clifford
vectors `V`. -/
def IsVecPreservingAut (f : A → A) : Prop :=
  Function.Bijective f ∧ (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℚ) x, f (c • x) = c • f x) ∧
    (∀ x y, f (x * y) = f x * f y) ∧ f 1 = 1 ∧ ∀ x, Cl.IsVec x ↔ Cl.IsVec (f x)

/-- **`rem:not-invariant`** (l. 7314–7329): there are maximal orders
`𝒪 = 𝒪_{5,0}`, `𝒪' = 𝒪_{5,!}` that are isomorphic (indeed conjugate,
`v_conj`), but not by any automorphism of the Clifford algebra preserving the
Clifford vectors, and whose unit groups are not isomorphic (they have orders
`1152 ≠ 1920`). Stated, not proved (the isomorphism part is `v_conj`). -/
theorem rem_not_invariant :
    IsMaximalOrder O50 ∧ IsMaximalOrder O5b ∧
    (∃ w w' : A, w * w' = 1 ∧ w' * w = 1 ∧ ∀ y, y ∈ O5b ↔ ∃ x ∈ O50, y = w * x * w') ∧
    (¬ ∃ f : A → A, IsVecPreservingAut f ∧ f '' (O50 : Set A) = O5b) ∧
    (cliffordUnits O50).ncard ≠ (cliffordUnits O5b).ncard := by
  sorry

/-! ### `prop:fd-inf-oddball` -/

/-- The rational matrix of `π_u : x ↦ u x u*` on `V = span(1, i₁, …, i₄)`. -/
def piMat (u : A) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun r c => Cl.coords (u * (Cl.blade (![0, 1, 2, 4, 8] c) : A) * Cl.rev u) (![0, 1, 2, 4, 8] r)

/-- The open region of `prop:fd-inf-oddball` (l. 7359–7368):
`x_i < 1/2` (`0 ≤ i ≤ 4`), `x_i > 0` (`0 ≤ i ≤ 3`), `x₄ > -1/2`,
`x_i > x_{i+1}` (`0 ≤ i ≤ 2`), `x₂ > x₄`, `x₂ > -x₄`. -/
def Dodd : Set (Fin 5 → ℝ) :=
  {x | (∀ i, x i < 1/2) ∧ (∀ i : Fin 5, i.val ≤ 3 → 0 < x i) ∧ -1/2 < x 4 ∧
    x 1 < x 0 ∧ x 2 < x 1 ∧ x 3 < x 2 ∧ x 4 < x 2 ∧ -x 4 < x 2}

/-- The action of `π_u τ_w ∈ Γ_∞`: `x ↦ u x u* + w`. -/
noncomputable def actΓ (u : A) (w : Fin 5 → ℚ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun r => ∑ c, (piMat u r c : ℝ) * x c + w r

/-- `w` (coordinates on `1, i₁, …, i₄`) lies in `Vec(𝒪_{5,!})`. -/
def InVecO5b (w : Fin 5 → ℚ) : Prop :=
  (Cl.mk ![w 0, w 1, w 2, 0, w 3, 0, 0, 0, w 4, 0, 0, 0, 0, 0, 0, 0] : A) ∈ O5b

/-- **`prop:fd-inf-oddball`** (l. 7359–7375): the region `Dodd` is a
fundamental domain for `Γ_∞ ⊂ SL₂(𝒪_{5,!})` acting on `V ⊗ ℝ = ℝ⁵`: every
point has an image in its closure, and two points of `Dodd` in the same orbit
coincide. Stated, not proved. -/
theorem prop_fd_inf_oddball :
    (∀ x : Fin 5 → ℝ, ∃ u ∈ cliffordUnits O5b, ∃ w, InVecO5b w ∧ actΓ u w x ∈ closure Dodd) ∧
    (∀ x ∈ Dodd, ∀ y ∈ Dodd, ∀ u ∈ cliffordUnits O5b, ∀ w, InVecO5b w → actΓ u w x = y → x = y) := by
  sorry

end CliffCases.C1111
