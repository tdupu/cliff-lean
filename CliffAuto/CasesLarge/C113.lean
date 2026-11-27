import CliffAuto.CasesLarge.Lemmas

/-!
# §14: the case `(-1,-1,-3 / ℚ)`

`cliff-revised.tex`, `sec:1-1-3` (lines 7066–7166).

Sign convention: the paper's `Clf(W,q)` (with `v² = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`. The paper writes `a₃ = √3 i₃`, so that the algebra is
generated over `ℚ` by `i₁, i₂, a₃` with `i₁² = i₂² = -1`, `a₃² = -3`; it is
`Clf(ℚ³, x₁² + x₂² + 3x₃²)`, i.e. Mathlib's
`CliffordAlgebra (-(x₁² + x₂² + 3x₃²))`. We use the concrete model
`CliffCases.Cl 3 ![-1, -1, -3]` (divergence: explicit structure constants,
not Mathlib's `CliffordAlgebra`), with coordinates in the paper's order
`v₁ = 1, v₂ = i₁, v₃ = i₂, v₄ = i₁i₂, v₅ = a₃, v₆ = i₁a₃, v₇ = i₂a₃,
v₈ = i₁i₂a₃` (l. 7071–7072; this is the bitmask order). Coordinate `j-1`
of an element is the paper's `c_j`.

**Divergences.**
* `B(-1,-1,-3)_j = ℤ[i₁,i₂,a₃][ζ_j]` is taken with the *displayed*
  `ζ₀ = (1+a₃)/2`, `ζ₁ = (1+i₁a₃)/2`, `ζ₂ = (1+i₂a₃)/2` (l. 7079); the
  formula `ζ_j = (i_j + √3 i_{j3})/2` of l. 7084 is wrong (referee S14-01).
* In `prop:no-zeta-12` we use `z = (i₂ + i₁i₂a₃)/2 ∈ B₁` (referee S14-03) in
  place of the printed `(i₁i₂ + i₁i₂i₃)/2`.
* "Clifford conjugate" is stated for conjugation by an arbitrary invertible
  element (stronger than conjugation by a Clifford-monoid element).
* Maximality of the four orders, and that they are all the maximal orders
  containing `ℤ[i₁,i₂,a₃]`, are stated and left as `sorry`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code,
via a workflow orchestration script) working for Taylor Dupuy, 2026-11-08.
The basis matrices, their inverses and the integer expressions of the basis
rows in the generators were computed by the agent in Python with exact
rational arithmetic, adapting the referee scripts
(`ai/2026-11-08-referee-cliff-revised/sec-13-15-cases-large.md`); the Lean
kernel re-checks them. Responsibility for the mathematics stays with the human
authors; no human has reviewed this file yet.
-/

namespace CliffCases.C113

open CliffCases Matrix

/-- The signature `(-1,-1,-3)`: `i₁² = i₂² = -1`, `a₃² = -3`. -/
abbrev G : Fin 3 → ℤ := ![-1, -1, -3]

/-- The paper's `(-1,-1,-3 / ℚ)` (= Mathlib's `CliffordAlgebra (-(x₁²+x₂²+3x₃²))`),
concrete model. -/
abbrev A := Cl 3 G

def i1 : A := Cl.mk ![0, 1, 0, 0, 0, 0, 0, 0]
def i2 : A := Cl.mk ![0, 0, 1, 0, 0, 0, 0, 0]
def i12 : A := Cl.mk ![0, 0, 0, 1, 0, 0, 0, 0]
/-- `a₃ = √3 i₃`. -/
def a3 : A := Cl.mk ![0, 0, 0, 0, 1, 0, 0, 0]
def i1a3 : A := Cl.mk ![0, 0, 0, 0, 0, 1, 0, 0]
def i2a3 : A := Cl.mk ![0, 0, 0, 0, 0, 0, 1, 0]
/-- `I = i₁i₂a₃` (central, `I² = 3`). -/
def I : A := Cl.mk ![0, 0, 0, 0, 0, 0, 0, 1]

/-- The model satisfies the Clifford relations of `(-1,-1,-3)` (with
`a₃ = √3 i₃`): `i₁² = i₂² = -1`, `a₃² = -3`, pairwise anticommutation, the
named products, and `I² = 3`. -/
theorem clifford_relations :
    i1 * i1 = -1 ∧ i2 * i2 = -1 ∧ a3 * a3 = (-3 : ℚ) • 1 ∧
    i1 * i2 = -(i2 * i1) ∧ i1 * a3 = -(a3 * i1) ∧ i2 * a3 = -(a3 * i2) ∧
    i1 * i2 = i12 ∧ i1 * a3 = i1a3 ∧ i2 * a3 = i2a3 ∧ i1 * i2 * a3 = I ∧
    I * I = (3 : ℚ) • 1 := by
  decide +kernel

/-- The cocycle identity of the structure constants (equivalent to
associativity on blades). -/
theorem cocycle : cocycleCheck 3 G = true := by decide +kernel

/-- The model is associative. -/
theorem mul_assoc' (x y z : A) : x * (y * z) = x * y * z :=
  mul_assoc_of_cocycle cocycle x y z

/-! ### Coordinates of squares -/

def CT : Fin 8 → Fin 8 → ℚ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, -3, 3, 3, -3],
    ![1, 1, -1, -1, -3, -3, 3, 3], ![1, 1, 1, 1, -3, -3, -3, -3],
    ![1, -1, 1, -1, -3, 3, -3, 3]]

def XT : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]]

theorem coef_table : ∀ a b : Fin 8, bladeCoef 3 G a.val b.val = CT a b := by decide +kernel
theorem xor_table : ∀ a b : Fin 8, (a ^^^ b) = XT a b := by decide +kernel

theorem mul8 (x y : A) (k : Fin 8) :
    Cl.coords (x * y) k = ∑ a : Fin 8, Cl.coords x a * Cl.coords y (XT a k) * CT a (XT a k) := by
  change ∑ a : Fin 8, x a * y (a ^^^ k) * bladeCoef 3 G a.val (a ^^^ k).val = _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [xor_table a k, coef_table]
  rfl

/-- The coordinates of `x²` (`c_j` = coordinate `j-1`). -/
theorem sq_coords (x : A) :
    let c := Cl.coords x
    Cl.coords (x * x) 0 = c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 - 3 * c 4 ^ 2 - 3 * c 5 ^ 2
      - 3 * c 6 ^ 2 + 3 * c 7 ^ 2 ∧
    Cl.coords (x * x) 1 = 2 * c 0 * c 1 - 6 * c 6 * c 7 ∧
    Cl.coords (x * x) 2 = 2 * c 0 * c 2 + 6 * c 5 * c 7 ∧
    Cl.coords (x * x) 3 = 2 * c 0 * c 3 - 6 * c 4 * c 7 ∧
    Cl.coords (x * x) 4 = 2 * c 0 * c 4 - 2 * c 3 * c 7 ∧
    Cl.coords (x * x) 5 = 2 * c 0 * c 5 + 2 * c 2 * c 7 ∧
    Cl.coords (x * x) 6 = 2 * c 0 * c 6 - 2 * c 1 * c 7 ∧
    Cl.coords (x * x) 7 = 2 * c 0 * c 7 + 2 * c 1 * c 6 - 2 * c 2 * c 5 + 2 * c 3 * c 4 := by
  intro c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mul8, Fin.sum_univ_eight, XT, CT]
    simp
    ring

theorem coords_smul_one (q : ℚ) (k : Fin 8) :
    Cl.coords (q • (1 : A)) k = if k = 0 then q else 0 := by
  change q * (if k.val = 0 then 1 else 0) = _
  by_cases h : k = 0
  · subst h; simp
  · have : k.val ≠ 0 := fun h' => h (Fin.ext h')
    simp [h, this]

/-- `a² = 3 b²` has no nonzero rational solution (`√3 ∉ ℚ`). -/
theorem sq_eq_three_sq {a b : ℚ} (h : a ^ 2 = 3 * b ^ 2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have h3 : Irrational (Real.sqrt 3) := by
      simpa using Nat.Prime.irrational_sqrt (p := 3) Nat.prime_three
    apply h3
    refine ⟨|a / b|, ?_⟩
    have hq : (a / b) ^ 2 = 3 := by field_simp; linarith
    have : ((|a / b| : ℚ) : ℝ) = Real.sqrt (((a / b : ℚ) : ℝ) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; push_cast; rfl
    rw [this]
    congr 1
    exact_mod_cast hq

/-- **`lem:rat-square`** (l. 7104–7113). Let `x = ∑ c_j v_j`. Then `x² ∈ ℚ`
iff (1) all `c_j` except `c₁` vanish, or (2) all except `c₈` vanish, or
(3) `c₁ = c₈ = 0` and `c₂c₇ - c₃c₆ + c₄c₅ = 0`. -/
theorem lem_rat_square (x : A) :
    (∃ q : ℚ, x * x = q • (1 : A)) ↔
      ((∀ j : Fin 8, j ≠ 0 → Cl.coords x j = 0) ∨ (∀ j : Fin 8, j ≠ 7 → Cl.coords x j = 0) ∨
        (Cl.coords x 0 = 0 ∧ Cl.coords x 7 = 0 ∧
          Cl.coords x 1 * Cl.coords x 6 - Cl.coords x 2 * Cl.coords x 5 +
            Cl.coords x 3 * Cl.coords x 4 = 0)) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := sq_coords x
  set c := Cl.coords x with hc
  constructor
  · rintro ⟨q, hq⟩
    have e : ∀ k : Fin 8, k ≠ 0 → Cl.coords (x * x) k = 0 := by
      intro k hk; rw [hq, coords_smul_one, if_neg hk]
    have E1 := s1 ▸ e 1 (by decide)
    have E2 := s2 ▸ e 2 (by decide)
    have E3 := s3 ▸ e 3 (by decide)
    have E4 := s4 ▸ e 4 (by decide)
    have E5 := s5 ▸ e 5 (by decide)
    have E6 := s6 ▸ e 6 (by decide)
    have E7 := s7 ▸ e 7 (by decide)
    by_cases hd : c 0 ^ 2 = 3 * c 7 ^ 2
    · obtain ⟨h0, h7⟩ := sq_eq_three_sq hd
      right; right
      refine ⟨h0, h7, ?_⟩
      rw [h0, h7] at E7
      linarith
    · have hd' : c 0 ^ 2 - 3 * c 7 ^ 2 ≠ 0 := sub_ne_zero.2 hd
      have z1 : c 1 = 0 := by
        have : c 1 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E1 + (3 * c 7 / 2) * E6
        exact (mul_eq_zero.1 this).resolve_right hd'
      have z2 : c 2 = 0 := by
        have : c 2 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E2 - (3 * c 7 / 2) * E5
        exact (mul_eq_zero.1 this).resolve_right hd'
      have z3 : c 3 = 0 := by
        have : c 3 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E3 + (3 * c 7 / 2) * E4
        exact (mul_eq_zero.1 this).resolve_right hd'
      have z4 : c 4 = 0 := by
        have : c 4 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E4 + (c 7 / 2) * E3
        exact (mul_eq_zero.1 this).resolve_right hd'
      have z5 : c 5 = 0 := by
        have : c 5 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E5 - (c 7 / 2) * E2
        exact (mul_eq_zero.1 this).resolve_right hd'
      have z6 : c 6 = 0 := by
        have : c 6 * (c 0 ^ 2 - 3 * c 7 ^ 2) = 0 := by
          linear_combination (c 0 / 2) * E6 + (c 7 / 2) * E1
        exact (mul_eq_zero.1 this).resolve_right hd'
      rw [z1, z2, z3, z6] at E7
      have : c 0 * c 7 = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h7
      · right; left
        intro j hj
        fin_cases j <;> simp at hj ⊢ <;> assumption
      · left
        intro j hj
        fin_cases j <;> simp at hj ⊢ <;> assumption
  · rintro (h | h | ⟨h0, h7, h⟩)
    · have a1 := h 1 (by decide); have a2 := h 2 (by decide); have a3 := h 3 (by decide)
      have a4 := h 4 (by decide); have a5 := h 5 (by decide); have a6 := h 6 (by decide)
      have a7 := h 7 (by decide)
      refine ⟨c 0 ^ 2, Cl.ext_coords fun k => ?_⟩
      rw [coords_smul_one]
      fin_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, a1, a2, a3, a4, a5, a6, a7]
    · have a0 := h 0 (by decide); have a1 := h 1 (by decide); have a2 := h 2 (by decide)
      have a3 := h 3 (by decide); have a4 := h 4 (by decide); have a5 := h 5 (by decide)
      have a6 := h 6 (by decide)
      refine ⟨3 * c 7 ^ 2, Cl.ext_coords fun k => ?_⟩
      rw [coords_smul_one]
      fin_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, a1, a2, a3, a4, a5, a6, a0]
    · refine ⟨c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 - 3 * c 4 ^ 2 - 3 * c 5 ^ 2 - 3 * c 6 ^ 2
        + 3 * c 7 ^ 2, Cl.ext_coords fun k => ?_⟩
      rw [coords_smul_one]
      fin_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, h0, h7] <;>
        first | linear_combination 2 * h | linear_combination h | linear_combination (0 : ℚ) * h

/-- The value in case (3) of `lem:rat-square`:
`x² = -(c₂² + c₃² + c₄² + 3(c₅² + c₆² + c₇²))`. -/
theorem lem_rat_square_value (x : A) (h0 : Cl.coords x 0 = 0) (h7 : Cl.coords x 7 = 0)
    (h : Cl.coords x 1 * Cl.coords x 6 - Cl.coords x 2 * Cl.coords x 5 +
      Cl.coords x 3 * Cl.coords x 4 = 0) :
    x * x = (-(Cl.coords x 1 ^ 2 + Cl.coords x 2 ^ 2 + Cl.coords x 3 ^ 2 +
      3 * (Cl.coords x 4 ^ 2 + Cl.coords x 5 ^ 2 + Cl.coords x 6 ^ 2)) : ℚ) • (1 : A) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := sq_coords x
  refine Cl.ext_coords fun k => ?_
  rw [coords_smul_one]
  fin_cases k <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, h0, h7] <;>
    first | linear_combination 2 * h | linear_combination h | linear_combination (0 : ℚ) * h

/-! ### The four maximal orders -/

def Λ₀ : AddSubgroup A := lat (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)

def B0B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 0, 0, 0, 1/2, 0, 0, 0;
    0, 1/2, 0, 0, 0, 1/2, 0, 0;
    0, 0, 1/2, 0, 0, 0, 1/2, 0;
    0, 0, 0, 1/2, 0, 0, 0, 1/2;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def B0D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![2, 0, 0, 0, -1, 0, 0, 0;
    0, 2, 0, 0, 0, -1, 0, 0;
    0, 0, 2, 0, 0, 0, -1, 0;
    0, 0, 0, 2, 0, 0, 0, -1;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def B1B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 0, 0, 0, 0, 1/2, 0, 0;
    0, 1/2, 0, 0, 1/2, 0, 0, 0;
    0, 0, 1/2, 0, 0, 0, 0, 1/2;
    0, 0, 0, 1/2, 0, 0, 1/2, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def B1D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![2, 0, 0, 0, 0, -1, 0, 0;
    0, 2, 0, 0, -1, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, -1;
    0, 0, 0, 2, 0, 0, -1, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def B2B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 0, 0, 0, 0, 0, 1/2, 0;
    0, 1/2, 0, 0, 0, 0, 0, 1/2;
    0, 0, 1/2, 0, 1/2, 0, 0, 0;
    0, 0, 0, 1/2, 0, 1/2, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def B2D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![2, 0, 0, 0, 0, 0, -1, 0;
    0, 2, 0, 0, 0, 0, 0, -1;
    0, 0, 2, 0, -1, 0, 0, 0;
    0, 0, 0, 2, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def AAB : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, 1/2, 0, 1/2, 0, 1/2, 0, 1/2;
    0, 0, 1/2, 1/2, 0, 0, 1/2, 1/2;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]
def AAD : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![2, 0, 0, -1, 0, -1, -1, 0;
    0, 2, 0, -1, 0, -1, 0, -1;
    0, 0, 2, -1, 0, 0, -1, -1;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

def C0 : Fin 8 → Fin 8 → Fin 2 → ℤ :=
  ![![![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]]
def C1 : Fin 8 → Fin 8 → Fin 2 → ℤ :=
  ![![![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![1, -1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![1, -1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![1, -2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![1, -2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]]
def C2 : Fin 8 → Fin 8 → Fin 2 → ℤ :=
  ![![![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![1, -1], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![1, -1], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![1, -2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![0, 0], ![1, -2], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![-1, 2], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]]
def CA : Fin 8 → Fin 8 → Fin 4 → ℤ :=
  ![![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, 0, 0, 1], ![-1, 1, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 1], ![-1, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 1, -1], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 1, 1, -1], ![1, -1, 1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, 1, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, -1, 1, 0], ![-1, 1, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

theorem B0_inv : B0B * B0D = 1 ∧ B0D * B0B = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)
theorem B1_inv : B1B * B1D = 1 ∧ B1D * B1B = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)
theorem B2_inv : B2B * B2D = 1 ∧ B2D * B2B = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)
theorem AA_inv : AAB * AAD = 1 ∧ AAD * AAB = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)

/-- `B(-1,-1,-3)₀`. -/
def B0 : AddSubgroup A := lat B0B
/-- `B(-1,-1,-3)₁`. -/
def B1 : AddSubgroup A := lat B1B
/-- `B(-1,-1,-3)₂`. -/
def B2 : AddSubgroup A := lat B2B
/-- `A(-1,-1,-3)`. -/
def AA : AddSubgroup A := lat AAB

/-- `ζ₀ = (1 + a₃)/2`. -/
def ζ0 : A := Cl.mk ![1/2, 0, 0, 0, 1/2, 0, 0, 0]
/-- `ζ₁ = (1 + √3 i₁₃)/2 = (1 + i₁a₃)/2`. -/
def ζ1 : A := Cl.mk ![1/2, 0, 0, 0, 0, 1/2, 0, 0]
/-- `ζ₂ = (1 + √3 i₂₃)/2 = (1 + i₂a₃)/2`. -/
def ζ2 : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, 1/2, 0]
/-- `α = (1 + i₁₂ + √3(i₁₃ + i₂₃))/2`. -/
def αA : A := Cl.mk ![1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0]
/-- `β = (i₁ + i₁₂ + √3(i₁₃ + i₁₂₃))/2`. -/
def βA : A := Cl.mk ![0, 1/2, 0, 1/2, 0, 1/2, 0, 1/2]
/-- `γ = (1 + i₁ + i₂ + i₁₂)/2`. -/
def γA : A := Cl.mk ![1/2, 1/2, 1/2, 1/2, 0, 0, 0, 0]

/-- `ζ₀⁶ = ζ₁⁶ = ζ₂⁶ = 1` (l. 7081). -/
theorem ζ_pow_six : ζ0 * ζ0 * ζ0 * ζ0 * ζ0 * ζ0 = 1 ∧ ζ1 * ζ1 * ζ1 * ζ1 * ζ1 * ζ1 = 1 ∧
    ζ2 * ζ2 * ζ2 * ζ2 * ζ2 * ζ2 = 1 := by
  decide +kernel

theorem orders_113 : IsOrder B0 ∧ IsOrder B1 ∧ IsOrder B2 ∧ IsOrder AA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply lat_isOrder B0B B0D B0_inv.1 B0_inv.2 <;> decide +kernel
  · apply lat_isOrder B1B B1D B1_inv.1 B1_inv.2 <;> decide +kernel
  · apply lat_isOrder B2B B2D B2_inv.1 B2_inv.2 <;> decide +kernel
  · apply lat_isOrder AAB AAD AA_inv.1 AA_inv.2 <;> decide +kernel

theorem Λ₀_le : Λ₀ ≤ B0 ∧ Λ₀ ≤ B1 ∧ Λ₀ ≤ B2 ∧ Λ₀ ≤ AA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply lat_le_lat_of_check _ B0B B0D B0_inv.1 B0_inv.2; decide +kernel
  · apply lat_le_lat_of_check _ B1B B1D B1_inv.1 B1_inv.2; decide +kernel
  · apply lat_le_lat_of_check _ B2B B2D B2_inv.1 B2_inv.2; decide +kernel
  · apply lat_le_lat_of_check _ AAB AAD AA_inv.1 AA_inv.2; decide +kernel

theorem index16 (B D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) (h1 : B * D = 1) (h2 : D * B = 1)
    (hle : Λ₀ ≤ lat B) (hT : D.BlockTriangular id) (hd : ∏ i, D i i = 16) :
    Λ₀.relIndex (lat B) = 16 := by
  have h := relIndex_lat (g := G) 1 1 B D (Matrix.one_mul 1) (Matrix.one_mul 1) h1 h2 hle
  rw [Matrix.one_mul, Matrix.det_of_isUpperTriangular hT, hd] at h
  exact_mod_cast h

/-- **Indices** (l. 7073–7075): `ℤ[i₁,i₂,a₃]` has index `16` in each of
`A`, `B₀`, `B₁`, `B₂`. -/
theorem index_16 :
    Λ₀.relIndex B0 = 16 ∧ Λ₀.relIndex B1 = 16 ∧ Λ₀.relIndex B2 = 16 ∧ Λ₀.relIndex AA = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine index16 B0B B0D B0_inv.1 B0_inv.2 Λ₀_le.1 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · change ∏ i : Fin 8, B0D i i = 16; rw [Fin.prod_univ_eight]; simp [B0D]; norm_num
  · refine index16 B1B B1D B1_inv.1 B1_inv.2 Λ₀_le.2.1 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · change ∏ i : Fin 8, B1D i i = 16; rw [Fin.prod_univ_eight]; simp [B1D]; norm_num
  · refine index16 B2B B2D B2_inv.1 B2_inv.2 Λ₀_le.2.2.1 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · change ∏ i : Fin 8, B2D i i = 16; rw [Fin.prod_univ_eight]; simp [B2D]; norm_num
  · refine index16 AAB AAD AA_inv.1 AA_inv.2 Λ₀_le.2.2.2 ?_ ?_
    · apply upperTri_of_check; decide +kernel
    · change ∏ i : Fin 8, AAD i i = 16; rw [Fin.prod_univ_eight]; simp [AAD]; norm_num

/-- **Generation of `B_j`** (l. 7082–7084, with the displayed `ζ_j`;
divergence S14-01): `B_j` is the order generated over `ℤ[i₁,i₂,a₃]` by `ζ_j`. -/
theorem B_generated :
    (ζ0 ∈ B0 ∧ ∀ L, IsOrder L → Λ₀ ≤ L → ζ0 ∈ L → B0 ≤ L) ∧
    (ζ1 ∈ B1 ∧ ∀ L, IsOrder L → Λ₀ ≤ L → ζ1 ∈ L → B1 ≤ L) ∧
    (ζ2 ∈ B2 ∧ ∀ L, IsOrder L → Λ₀ ≤ L → ζ2 ∈ L → B2 ≤ L) := by
  have c0 : combCheck B0B (wordsOf ![ζ0]) (fun i p => C0 i p.1 p.2) = true := by decide +kernel
  have c1 : combCheck B1B (wordsOf ![ζ1]) (fun i p => C1 i p.1 p.2) = true := by decide +kernel
  have c2 : combCheck B2B (wordsOf ![ζ2]) (fun i p => C2 i p.1 p.2) = true := by decide +kernel
  refine ⟨⟨?_, fun L hL h0 hz => ?_⟩, ⟨?_, fun L hL h0 hz => ?_⟩, ⟨?_, fun L hL h0 hz => ?_⟩⟩
  · rw [B0, ← latCheck_iff B0B B0D B0_inv.1 B0_inv.2]; decide +kernel
  · exact lat_le_of_comb _ _ _ (comb_of_check _ _ _ c0) L
      (wordsOf_mem _ L hL h0 fun t => by fin_cases t; exact hz)
  · rw [B1, ← latCheck_iff B1B B1D B1_inv.1 B1_inv.2]; decide +kernel
  · exact lat_le_of_comb _ _ _ (comb_of_check _ _ _ c1) L
      (wordsOf_mem _ L hL h0 fun t => by fin_cases t; exact hz)
  · rw [B2, ← latCheck_iff B2B B2D B2_inv.1 B2_inv.2]; decide +kernel
  · exact lat_le_of_comb _ _ _ (comb_of_check _ _ _ c2) L
      (wordsOf_mem _ L hL h0 fun t => by fin_cases t; exact hz)

/-- **Generation of `A`** (l. 7088–7090): `A(-1,-1,-3)` is the order generated
over `ℤ[i₁,i₂,a₃]` by `α, β, γ`. -/
theorem A_generated :
    αA ∈ AA ∧ βA ∈ AA ∧ γA ∈ AA ∧
    ∀ L, IsOrder L → Λ₀ ≤ L → αA ∈ L → βA ∈ L → γA ∈ L → AA ≤ L := by
  have c : combCheck AAB (wordsOf ![αA, βA, γA]) (fun i p => CA i p.1 p.2) = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_, fun L hL h0 ha hb hc => ?_⟩
  · rw [AA, ← latCheck_iff AAB AAD AA_inv.1 AA_inv.2]; decide +kernel
  · rw [AA, ← latCheck_iff AAB AAD AA_inv.1 AA_inv.2]; decide +kernel
  · rw [AA, ← latCheck_iff AAB AAD AA_inv.1 AA_inv.2]; decide +kernel
  · exact lat_le_of_comb _ _ _ (comb_of_check _ _ _ c) L
      (wordsOf_mem _ L hL h0 fun t => by fin_cases t <;> assumption)

/-- **Maximality** (l. 7073–7075): the four orders are maximal, and they are
all the maximal orders containing `ℤ[i₁,i₂,a₃]`. Stated, not proved. -/
theorem maximal_orders_113 :
    IsMaximalOrder B0 ∧ IsMaximalOrder B1 ∧ IsMaximalOrder B2 ∧ IsMaximalOrder AA ∧
    ∀ L, IsMaximalOrder L → Λ₀ ≤ L → L = B0 ∨ L = B1 ∨ L = B2 ∨ L = AA := by
  sorry

/-! ### Clifford conjugacy of the `B_j` -/

theorem conj_of_checks (w w' : A) (hww' : w * w' = 1) (hw'w : w' * w = 1)
    (B D B' D' : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) (hB : B * D = 1 ∧ D * B = 1)
    (hB' : B' * D' = 1 ∧ D' * B' = 1)
    (c1 : ((List.finRange 8).all fun i => latCheck D' (w' * Cl.mk (B i) * w)) = true)
    (c2 : ((List.finRange 8).all fun i => latCheck D (w * Cl.mk (B' i) * w')) = true)
    (y : A) : y ∈ (lat B' : AddSubgroup A) ↔ ∃ x ∈ (lat B : AddSubgroup A), y = w' * x * w := by
  refine conj_lat_eq mul_assoc' w w' hww' hw'w B B' (fun i => ?_) (fun i => ?_) y
  · rw [← latCheck_iff B' D' hB'.1 hB'.2]
    rw [List.all_eq_true] at c1; exact c1 i (List.mem_finRange i)
  · rw [← latCheck_iff B D hB.1 hB.2]
    rw [List.all_eq_true] at c2; exact c2 i (List.mem_finRange i)

/-- `1 + i₁`, `1 + i₂`, `i₁ + i₂` and their inverses. -/
def w01 : A := Cl.mk ![1, 1, 0, 0, 0, 0, 0, 0]
def w01' : A := Cl.mk ![1/2, -1/2, 0, 0, 0, 0, 0, 0]
def w02 : A := Cl.mk ![1, 0, 1, 0, 0, 0, 0, 0]
def w02' : A := Cl.mk ![1/2, 0, -1/2, 0, 0, 0, 0, 0]
def w12 : A := Cl.mk ![0, 1, 1, 0, 0, 0, 0, 0]
def w12' : A := Cl.mk ![0, -1/2, -1/2, 0, 0, 0, 0, 0]

theorem w_inv : w01 * w01' = 1 ∧ w01' * w01 = 1 ∧ w02 * w02' = 1 ∧ w02' * w02 = 1 ∧
    w12 * w12' = 1 ∧ w12' * w12 = 1 := by
  decide +kernel

/-- **Clifford conjugacy of the `B_j`** (l. 7087): with `i₀ = 1`, the
conjugate `x⁻¹ B_j x` of `B_j` by the Clifford vector `x = i_j + i_k` is
`B_k`, for all `j ≠ k` in `{0,1,2}`. -/
theorem B_conj :
    (∀ y, y ∈ B1 ↔ ∃ x ∈ B0, y = w01' * x * w01) ∧
    (∀ y, y ∈ B0 ↔ ∃ x ∈ B1, y = w01' * x * w01) ∧
    (∀ y, y ∈ B2 ↔ ∃ x ∈ B0, y = w02' * x * w02) ∧
    (∀ y, y ∈ B0 ↔ ∃ x ∈ B2, y = w02' * x * w02) ∧
    (∀ y, y ∈ B2 ↔ ∃ x ∈ B1, y = w12' * x * w12) ∧
    (∀ y, y ∈ B1 ↔ ∃ x ∈ B2, y = w12' * x * w12) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := w_inv
  refine ⟨conj_of_checks _ _ h1 h2 _ _ _ _ B0_inv B1_inv (by decide +kernel) (by decide +kernel),
    conj_of_checks _ _ h1 h2 _ _ _ _ B1_inv B0_inv (by decide +kernel) (by decide +kernel),
    conj_of_checks _ _ h3 h4 _ _ _ _ B0_inv B2_inv (by decide +kernel) (by decide +kernel),
    conj_of_checks _ _ h3 h4 _ _ _ _ B2_inv B0_inv (by decide +kernel) (by decide +kernel),
    conj_of_checks _ _ h5 h6 _ _ _ _ B1_inv B2_inv (by decide +kernel) (by decide +kernel),
    conj_of_checks _ _ h5 h6 _ _ _ _ B2_inv B1_inv (by decide +kernel) (by decide +kernel)⟩

/-! ### `lem:roots-of-unity` -/

/-- `2·AAB` is integral. -/
def AAB2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 1, 0, 1, 1, 0;
    0, 1, 0, 1, 0, 1, 0, 1;
    0, 0, 1, 1, 0, 0, 1, 1;
    0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 2]

theorem AAB2_eq : ∀ i k : Fin 8, 2 * AAB i k = (AAB2 i k : ℚ) := by decide +kernel

/-- `A ⊂ ½ ℤ[i₁,i₂,a₃]`. -/
theorem AA_half {x : A} (hx : x ∈ AA) (k : Fin 8) : ∃ n : ℤ, 2 * Cl.coords x k = n := by
  obtain ⟨c, rfl⟩ := (mem_lat_iff_exists AAB x).1 hx
  refine ⟨∑ i, c i * AAB2 i k, ?_⟩
  change 2 * (∑ i, (c i : ℚ) * AAB i k) = _
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← AAB2_eq]; ring

/-- The eight elements `(-1 ± i₁ ± i₂ ± i₁₂)/2` of `W₁`. -/
def W1list : List A :=
  [Cl.mk ![-1/2, -1/2, -1/2, -1/2, 0, 0, 0, 0], Cl.mk ![-1/2, -1/2, -1/2, 1/2, 0, 0, 0, 0],
   Cl.mk ![-1/2, -1/2, 1/2, -1/2, 0, 0, 0, 0], Cl.mk ![-1/2, -1/2, 1/2, 1/2, 0, 0, 0, 0],
   Cl.mk ![-1/2, 1/2, -1/2, -1/2, 0, 0, 0, 0], Cl.mk ![-1/2, 1/2, -1/2, 1/2, 0, 0, 0, 0],
   Cl.mk ![-1/2, 1/2, 1/2, -1/2, 0, 0, 0, 0], Cl.mk ![-1/2, 1/2, 1/2, 1/2, 0, 0, 0, 0]]

/-- The six elements `±i₁, ±i₂, ±i₁i₂` of `I₁`. -/
def I1list : List A := [i1, -i1, i2, -i2, i12, -i12]

/-- Candidate with coordinates `(-1/2, n₁/2, …, n₆/2, 0)`. -/
def xW (n1 n2 n3 n4 n5 n6 : ℤ) : A :=
  Cl.mk ![-1/2, (n1 : ℚ)/2, (n2 : ℚ)/2, (n3 : ℚ)/2, (n4 : ℚ)/2, (n5 : ℚ)/2, (n6 : ℚ)/2, 0]

/-- Candidate with coordinates `(0, m₁/2, …, m₆/2, 0)`. -/
def xI (n1 n2 n3 n4 n5 n6 : ℤ) : A :=
  Cl.mk ![0, (n1 : ℚ)/2, (n2 : ℚ)/2, (n3 : ℚ)/2, (n4 : ℚ)/2, (n5 : ℚ)/2, (n6 : ℚ)/2, 0]

/-- Exhaustive check for `W₁`. -/
theorem checkW :
    ([-1, 0, 1] : List ℤ).all (fun n1 => ([-1, 0, 1] : List ℤ).all fun n2 =>
      ([-1, 0, 1] : List ℤ).all fun n3 => ([-1, 0, 1] : List ℤ).all fun n4 =>
      ([-1, 0, 1] : List ℤ).all fun n5 => ([-1, 0, 1] : List ℤ).all fun n6 =>
      (!(decide (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) = 3) &&
          decide (n1 * n6 - n2 * n5 + n3 * n4 = 0) && latCheck AAD (xW n1 n2 n3 n4 n5 n6)))
        || decide (xW n1 n2 n3 n4 n5 n6 ∈ W1list)) = true := by
  decide +kernel

/-- Exhaustive check for `I₁`. -/
theorem checkI :
    ([-2, -1, 0, 1, 2] : List ℤ).all (fun n1 => ([-2, -1, 0, 1, 2] : List ℤ).all fun n2 =>
      ([-2, -1, 0, 1, 2] : List ℤ).all fun n3 => ([-1, 0, 1] : List ℤ).all fun n4 =>
      ([-1, 0, 1] : List ℤ).all fun n5 => ([-1, 0, 1] : List ℤ).all fun n6 =>
      (!(decide (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) = 4) &&
          decide (n1 * n6 - n2 * n5 + n3 * n4 = 0) && latCheck AAD (xI n1 n2 n3 n4 n5 n6)))
        || decide (xI n1 n2 n3 n4 n5 n6 ∈ I1list)) = true := by
  decide +kernel

theorem W1list_good : ∀ x ∈ W1list, x ∈ AA ∧ x * x + x + 1 = 0 := by
  have : ∀ x ∈ W1list, latCheck AAD x = true ∧ x * x + x + 1 = 0 := by decide +kernel
  intro x hx
  exact ⟨(latCheck_iff AAB AAD AA_inv.1 AA_inv.2 x).1 (this x hx).1, (this x hx).2⟩

theorem I1list_good : ∀ x ∈ I1list, x ∈ AA ∧ x * x + 1 = 0 := by
  have : ∀ x ∈ I1list, latCheck AAD x = true ∧ x * x + 1 = 0 := by decide +kernel
  intro x hx
  exact ⟨(latCheck_iff AAB AAD AA_inv.1 AA_inv.2 x).1 (this x hx).1, (this x hx).2⟩

theorem lists_nodup : W1list.Nodup ∧ I1list.Nodup := by decide +kernel

theorem no_commuting_lists : ∀ w ∈ W1list, ∀ i ∈ I1list, w * i ≠ i * w := by decide +kernel

theorem all_of {α : Type*} {l : List α} {p : α → Bool} (h : l.all p = true) {a : α}
    (ha : a ∈ l) : p a = true := List.all_eq_true.1 h a ha

theorem int_mem_three {n : ℤ} (h1 : -1 ≤ n) (h2 : n ≤ 1) : n ∈ ([-1, 0, 1] : List ℤ) := by
  interval_cases n <;> simp

theorem int_mem_five {n : ℤ} (h1 : -2 ≤ n) (h2 : n ≤ 2) : n ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
  interval_cases n <;> simp

theorem int_mem_three_of_sq {n : ℤ} (h : n ^ 2 ≤ 3) : n ∈ ([-1, 0, 1] : List ℤ) :=
  int_mem_three (by nlinarith) (by nlinarith)

theorem int_mem_five_of_sq {n : ℤ} (h : n ^ 2 ≤ 4) : n ∈ ([-2, -1, 0, 1, 2] : List ℤ) :=
  int_mem_five (by nlinarith) (by nlinarith)

theorem coords_two_smul_add_one (x : A) (k : Fin 8) :
    Cl.coords ((2 : ℚ) • x + 1) k = 2 * Cl.coords x k + if k = 0 then 1 else 0 := by
  change 2 * x k + (if k.val = 0 then 1 else 0) = _
  by_cases h : k = 0
  · subst h; simp; rfl
  · have : k.val ≠ 0 := fun h' => h (Fin.ext h')
    simp [h, this]; rfl

theorem W1_sub {x : A} (hx : x ∈ AA) (heq : x * x + x + 1 = 0) : x ∈ W1list := by
  set y : A := (2 : ℚ) • x + 1 with hydef
  have hxx : x * x = -x - 1 := by
    have : x * x = -(x + 1) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact heq)
    rw [this, neg_add']
  have hy : y * y = (-3 : ℚ) • (1 : A) := by
    rw [hydef, Cl.add_mul, Cl.mul_add, Cl.mul_add, Cl.smul_mul, Cl.mul_smul, Cl.smul_mul,
      Cl.mul_one, Cl.one_mul, Cl.one_mul, hxx]
    module
  have hcy := fun k => coords_two_smul_add_one x k
  obtain ⟨s0, -⟩ := sq_coords y
  have hy0 : Cl.coords (y * y) 0 = -3 := by rw [hy, coords_smul_one]; rfl
  rw [s0] at hy0
  rcases (lem_rat_square y).1 ⟨-3, hy⟩ with h | h | ⟨h0, h7, hort⟩
  · exfalso
    have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
    have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide)
    have := h 7 (by decide)
    simp_all only
    nlinarith [sq_nonneg (Cl.coords y 0)]
  · exfalso
    have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    have := h 3 (by decide); have := h 4 (by decide); have := h 5 (by decide)
    have := h 6 (by decide)
    simp_all only
    nlinarith [sq_nonneg (Cl.coords y 7)]
  · obtain ⟨n1, hn1⟩ := AA_half hx 1
    obtain ⟨n2, hn2⟩ := AA_half hx 2
    obtain ⟨n3, hn3⟩ := AA_half hx 3
    obtain ⟨n4, hn4⟩ := AA_half hx 4
    obtain ⟨n5, hn5⟩ := AA_half hx 5
    obtain ⟨n6, hn6⟩ := AA_half hx 6
    have e1 : Cl.coords y 1 = n1 := by rw [hcy]; simp [hn1]
    have e2 : Cl.coords y 2 = n2 := by rw [hcy]; simp [hn2]
    have e3 : Cl.coords y 3 = n3 := by rw [hcy]; simp [hn3]
    have e4 : Cl.coords y 4 = n4 := by rw [hcy]; simp [hn4]
    have e5 : Cl.coords y 5 = n5 := by rw [hcy]; simp [hn5]
    have e6 : Cl.coords y 6 = n6 := by rw [hcy]; simp [hn6]
    rw [h0, h7, e1, e2, e3, e4, e5, e6] at hy0
    rw [e1, e2, e3, e4, e5, e6] at hort
    have hsum : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) = 3 := by
      have : ((n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) : ℤ) : ℚ) = 3 := by
        push_cast; linarith
      exact_mod_cast this
    have hort' : n1 * n6 - n2 * n5 + n3 * n4 = 0 := by exact_mod_cast hort
    have q1 := sq_nonneg n1; have q2 := sq_nonneg n2; have q3 := sq_nonneg n3
    have q4 := sq_nonneg n4; have q5 := sq_nonneg n5; have q6 := sq_nonneg n6
    have m1 := int_mem_three_of_sq (n := n1) (by linarith)
    have m2 := int_mem_three_of_sq (n := n2) (by linarith)
    have m3 := int_mem_three_of_sq (n := n3) (by linarith)
    have m4 := int_mem_three_of_sq (n := n4) (by linarith)
    have m5 := int_mem_three_of_sq (n := n5) (by linarith)
    have m6 := int_mem_three_of_sq (n := n6) (by linarith)
    have hxeq : x = xW n1 n2 n3 n4 n5 n6 := by
      have hx0 : Cl.coords x 0 = -1/2 := by
        have := hcy 0; rw [h0] at this; simp at this; linarith
      have hx7 : Cl.coords x 7 = 0 := by
        have := hcy 7; rw [h7] at this; simp at this; linarith
      refine Cl.ext_coords fun k => ?_
      fin_cases k
      · exact hx0
      · show Cl.coords x 1 = (n1 : ℚ) / 2; linarith
      · show Cl.coords x 2 = (n2 : ℚ) / 2; linarith
      · show Cl.coords x 3 = (n3 : ℚ) / 2; linarith
      · show Cl.coords x 4 = (n4 : ℚ) / 2; linarith
      · show Cl.coords x 5 = (n5 : ℚ) / 2; linarith
      · show Cl.coords x 6 = (n6 : ℚ) / 2; linarith
      · exact hx7
    have hc := all_of (all_of (all_of (all_of (all_of (all_of checkW m1) m2) m3) m4) m5) m6
    have hl : latCheck AAD (xW n1 n2 n3 n4 n5 n6) = true := by
      rw [← hxeq]; exact (latCheck_iff AAB AAD AA_inv.1 AA_inv.2 x).2 hx
    simp only [hsum, hort', hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hc
    rw [hxeq]; exact hc

theorem I1_sub {x : A} (hx : x ∈ AA) (heq : x * x + 1 = 0) : x ∈ I1list := by
  have hxx : x * x = (-1 : ℚ) • (1 : A) := by
    rw [eq_neg_of_add_eq_zero_left heq]; simp
  obtain ⟨s0, -⟩ := sq_coords x
  have hx0 : Cl.coords (x * x) 0 = -1 := by rw [hxx, coords_smul_one]; rfl
  rw [s0] at hx0
  rcases (lem_rat_square x).1 ⟨-1, hxx⟩ with h | h | ⟨h0, h7, hort⟩
  · exfalso
    have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
    have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide)
    have := h 7 (by decide)
    simp_all only
    nlinarith [sq_nonneg (Cl.coords x 0)]
  · exfalso
    have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    have := h 3 (by decide); have := h 4 (by decide); have := h 5 (by decide)
    have := h 6 (by decide)
    simp_all only
    nlinarith [sq_nonneg (Cl.coords x 7)]
  · obtain ⟨n1, hn1⟩ := AA_half hx 1
    obtain ⟨n2, hn2⟩ := AA_half hx 2
    obtain ⟨n3, hn3⟩ := AA_half hx 3
    obtain ⟨n4, hn4⟩ := AA_half hx 4
    obtain ⟨n5, hn5⟩ := AA_half hx 5
    obtain ⟨n6, hn6⟩ := AA_half hx 6
    rw [h0, h7] at hx0
    have hsum : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) = 4 := by
      have : ((n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + 3 * (n4 ^ 2 + n5 ^ 2 + n6 ^ 2) : ℤ) : ℚ) = 4 := by
        push_cast; rw [← hn1, ← hn2, ← hn3, ← hn4, ← hn5, ← hn6]; nlinarith
      exact_mod_cast this
    have hort' : n1 * n6 - n2 * n5 + n3 * n4 = 0 := by
      have : ((n1 * n6 - n2 * n5 + n3 * n4 : ℤ) : ℚ) = 0 := by
        push_cast; rw [← hn1, ← hn2, ← hn3, ← hn4, ← hn5, ← hn6]; linear_combination 4 * hort
      exact_mod_cast this
    have q1 := sq_nonneg n1; have q2 := sq_nonneg n2; have q3 := sq_nonneg n3
    have q4 := sq_nonneg n4; have q5 := sq_nonneg n5; have q6 := sq_nonneg n6
    have m1 := int_mem_five_of_sq (n := n1) (by linarith)
    have m2 := int_mem_five_of_sq (n := n2) (by linarith)
    have m3 := int_mem_five_of_sq (n := n3) (by linarith)
    have m4 := int_mem_three_of_sq (n := n4) (by linarith)
    have m5 := int_mem_three_of_sq (n := n5) (by linarith)
    have m6 := int_mem_three_of_sq (n := n6) (by linarith)
    have hxeq : x = xI n1 n2 n3 n4 n5 n6 := by
      refine Cl.ext_coords fun k => ?_
      fin_cases k
      · exact h0
      · show Cl.coords x 1 = (n1 : ℚ) / 2; linarith
      · show Cl.coords x 2 = (n2 : ℚ) / 2; linarith
      · show Cl.coords x 3 = (n3 : ℚ) / 2; linarith
      · show Cl.coords x 4 = (n4 : ℚ) / 2; linarith
      · show Cl.coords x 5 = (n5 : ℚ) / 2; linarith
      · show Cl.coords x 6 = (n6 : ℚ) / 2; linarith
      · exact h7
    have hc := all_of (all_of (all_of (all_of (all_of (all_of checkI m1) m2) m3) m4) m5) m6
    have hl : latCheck AAD (xI n1 n2 n3 n4 n5 n6) = true := by
      rw [← hxeq]; exact (latCheck_iff AAB AAD AA_inv.1 AA_inv.2 x).2 hx
    simp only [hsum, hort', hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hc
    rw [hxeq]; exact hc

/-- **`lem:roots-of-unity`** (l. 7135–7151). Let `W₁`, `I₁` be the sets of
elements of `A(-1,-1,-3)` with `x² + x + 1 = 0`, resp. `x² + 1 = 0`. Then
`#W₁ = 8`, `#I₁ = 6`, and no element of `W₁` commutes with an element of `I₁`. -/
theorem lem_roots_of_unity :
    {x : A | x ∈ AA ∧ x * x + x + 1 = 0}.ncard = 8 ∧
    {x : A | x ∈ AA ∧ x * x + 1 = 0}.ncard = 6 ∧
    ∀ w ∈ AA, w * w + w + 1 = 0 → ∀ i ∈ AA, i * i + 1 = 0 → w * i ≠ i * w := by
  have hW : {x : A | x ∈ AA ∧ x * x + x + 1 = 0} = ↑W1list.toFinset := by
    ext x
    simp only [Set.mem_setOf_eq, List.coe_toFinset]
    exact ⟨fun h => W1_sub h.1 h.2, fun h => W1list_good x h⟩
  have hI : {x : A | x ∈ AA ∧ x * x + 1 = 0} = ↑I1list.toFinset := by
    ext x
    simp only [Set.mem_setOf_eq, List.coe_toFinset]
    exact ⟨fun h => I1_sub h.1 h.2, fun h => I1list_good x h⟩
  refine ⟨?_, ?_, fun w hw hw' i hi hi' => no_commuting_lists w (W1_sub hw hw') i (I1_sub hi hi')⟩
  · rw [hW, Set.ncard_coe_finset, List.toFinset_card_of_nodup lists_nodup.1]; rfl
  · rw [hI, Set.ncard_coe_finset, List.toFinset_card_of_nodup lists_nodup.2]; rfl

/-! ### `prop:no-zeta-12` -/

/-- `z = (i₂ + i₁i₂a₃)/2` (referee S14-03; the printed `(i₁i₂ + i₁i₂i₃)/2` is
not in the rational algebra). -/
def z : A := Cl.mk ![0, 0, 1/2, 0, 0, 0, 0, 1/2]

/-- `z ∈ B₁`, `z⁴ - z² + 1 = 0`, and `w = z⁴`, `i = z³` satisfy
`w² + w + 1 = 0`, `i² + 1 = 0`, `w i = i w`. -/
theorem z_facts :
    z ∈ B1 ∧ z * z * z * z - z * z + 1 = 0 ∧
    (z * z * z * z) * (z * z * z * z) + z * z * z * z + 1 = 0 ∧
    (z * z * z) * (z * z * z) + 1 = 0 ∧
    (z * z * z * z) * (z * z * z) = (z * z * z) * (z * z * z * z) := by
  refine ⟨?_, ?_⟩
  · rw [B1, ← latCheck_iff B1B B1D B1_inv.1 B1_inv.2]; decide +kernel
  · decide +kernel

/-- **`prop:no-zeta-12`** (l. 7153–7164), first part: `B(-1,-1,-3)₁` and
`A(-1,-1,-3)` are not isomorphic (there is no bijection `B₁ → A` preserving
`+`, `·` and `1`). -/
theorem prop_no_zeta_12 :
    ¬ ∃ f : A → A, Set.BijOn f B1 AA ∧
      (∀ x ∈ B1, ∀ y ∈ B1, f (x + y) = f x + f y ∧ f (x * y) = f x * f y) ∧ f 1 = 1 := by
  rintro ⟨f, hbij, hf, h1⟩
  obtain ⟨hzB, -, hw, hi, hcomm⟩ := z_facts
  have hO := orders_113.2.1
  have hm := hO.mul_mem
  set w := z * z * z * z with hwdef
  set i := z * z * z with hidef
  have hz2 : z * z ∈ B1 := hm _ _ hzB hzB
  have hiB : i ∈ B1 := hm _ _ hz2 hzB
  have hwB : w ∈ B1 := hm _ _ hiB hzB
  have h1B : (1 : A) ∈ B1 := hO.one_mem
  have h0 : f 0 = 0 := by
    have := (hf 0 B1.zero_mem 0 B1.zero_mem).1
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hW : f w * f w + f w + 1 = 0 := by
    have e1 := (hf (w * w + w) (B1.add_mem (hm _ _ hwB hwB) hwB) 1 h1B).1
    have e2 := (hf (w * w) (hm _ _ hwB hwB) w hwB).1
    have e3 := (hf w hwB w hwB).2
    rw [hw, h0, e2, e3, h1] at e1
    exact e1.symm
  have hI : f i * f i + 1 = 0 := by
    have e1 := (hf (i * i) (hm _ _ hiB hiB) 1 h1B).1
    have e3 := (hf i hiB i hiB).2
    rw [hi, h0, e3, h1] at e1
    exact e1.symm
  have hC : f w * f i = f i * f w := by
    rw [← (hf w hwB i hiB).2, ← (hf i hiB w hwB).2, hcomm]
  exact lem_roots_of_unity.2.2 (f w) (hbij.mapsTo hwB) hW (f i) (hbij.mapsTo hiB) hI hC

/-- **`prop:no-zeta-12`**, second part: `B₁` and `A` are not conjugate by any
invertible element (in particular not Clifford conjugate,
`def:clifford-conjugacy`). -/
theorem prop_no_zeta_12_not_conj :
    ¬ ∃ u u' : A, u * u' = 1 ∧ u' * u = 1 ∧ ∀ y, y ∈ AA ↔ ∃ x ∈ B1, y = u' * x * u := by
  rintro ⟨u, u', huu, hu'u, hiff⟩
  apply prop_no_zeta_12
  have key : ∀ t : A, u * (u' * t * u) * u' = t := by
    intro t
    rw [mul_assoc' u (u' * t) u, mul_assoc' u u' t, huu, Cl.one_mul, ← mul_assoc' t u u', huu,
      Cl.mul_one]
  refine ⟨fun x => u' * x * u, ⟨fun x hx => (hiff _).2 ⟨x, hx, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro x _ y _ hxy
    simp only at hxy
    calc x = u * (u' * x * u) * u' := (key x).symm
      _ = u * (u' * y * u) * u' := by rw [hxy]
      _ = y := key y
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (hiff y).1 hy
    exact ⟨x, hx, rfl⟩
  · intro x _ y _
    refine ⟨?_, ?_⟩
    · show u' * (x + y) * u = u' * x * u + u' * y * u
      rw [Cl.mul_add, Cl.add_mul]
    · show u' * (x * y) * u = (u' * x * u) * (u' * y * u)
      rw [mul_assoc' (u' * x * u) (u' * y) u, mul_assoc' (u' * x * u) u' y,
        ← mul_assoc' (u' * x) u u', huu, Cl.mul_one, mul_assoc' u' x y]
  · show u' * 1 * u = 1
    rw [Cl.mul_one, hu'u]

end CliffCases.C113
