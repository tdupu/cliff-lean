import CliffAuto.CasesLarge.Model

/-!
# §13: the case `(-1,-1,-1 / ℚ)` and the order `𝒪₄`

`cliff-revised.tex`, `sec:1-1-1`, `sec:maximal-c4`, `sec:1-1-1-order`
(lines 6479–6940).

Sign convention: the paper's `Clf(W,q)` (with `v² = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`. Here `i₁² = i₂² = i₃² = -1`, so the paper's
`(-1,-1,-1 / ℚ)` is `Clf(ℚ³, x₁²+x₂²+x₃²)`, i.e. Mathlib's
`CliffordAlgebra (-(x₁²+x₂²+x₃²))`. We use the concrete model
`CliffCases.Cl 3 (fun _ => -1)` of `Model.lean` (a recorded divergence: an
explicit structure-constant model, not Mathlib's `CliffordAlgebra`).

Coordinates are on the blades in bitmask order
`1, i₁, i₂, i₁₂, i₃, i₁₃, i₂₃, i₁₂₃`.

Everything here is a finite computation checked by the kernel
(`decide +kernel`), except the statements left as `sorry` (maximality, the
order of the unit group, the image `U`, the index `120`): these are stated
faithfully and not proved.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code,
via a workflow orchestration script) working for Taylor Dupuy, 2026-11-08.
The basis matrix of `𝒪₄`, its inverse, and the integer expressions of its
rows in the generators were computed by the agent in Python with exact
rational arithmetic, adapting the referee scripts
(`ai/2026-11-08-referee-cliff-revised/sec-13-15-cases-large.md`); the Lean
kernel re-checks all of them. Responsibility for the mathematics stays with
the human authors; no human has reviewed this file yet.
-/

namespace CliffCases.C111

open CliffCases Matrix

/-- The signature `(-1,-1,-1)`: `i_j² = -1`. -/
abbrev G : Fin 3 → ℤ := fun _ => -1

/-- The paper's `(-1,-1,-1 / ℚ)` (= Mathlib's `CliffordAlgebra (-(x₁²+x₂²+x₃²))`),
concrete model. -/
abbrev A := Cl 3 G

/-! ### Named elements -/

def i1 : A := Cl.mk ![0, 1, 0, 0, 0, 0, 0, 0]
def i2 : A := Cl.mk ![0, 0, 1, 0, 0, 0, 0, 0]
def i3 : A := Cl.mk ![0, 0, 0, 0, 1, 0, 0, 0]
def i12 : A := Cl.mk ![0, 0, 0, 1, 0, 0, 0, 0]
def i13 : A := Cl.mk ![0, 0, 0, 0, 0, 1, 0, 0]
def i23 : A := Cl.mk ![0, 0, 0, 0, 0, 0, 1, 0]
def i123 : A := Cl.mk ![0, 0, 0, 0, 0, 0, 0, 1]

/-- `ζ = (1 + i₁ + i₂ + i₃)/2` (l. 6483). -/
def ζ : A := Cl.mk ![1/2, 1/2, 1/2, 0, 1/2, 0, 0, 0]

/-- `(1 + i₁₂₃)/2` (l. 6483). -/
def h123 : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, 0, 1/2]

/-- The **printed** `α = (i₁ - i₁₂ - i₂₃ - i₃₁)/2` of l. 6549 (`i₃₁ = -i₁₃`). -/
def αPrinted : A := Cl.mk ![0, 1/2, 0, -1/2, 0, 1/2, -1/2, 0]

/-- The **corrected** `α = (1 - i₁₂ - i₂₃ - i₃₁)/2` (referee finding S13-01). -/
def α : A := Cl.mk ![1/2, 0, 0, -1/2, 0, 1/2, -1/2, 0]

/-! ### Clifford relations of the model -/

/-- The model satisfies the Clifford relations of `(-1,-1,-1)`:
`i_j² = -1` and `i_j i_k = -i_k i_j` for `j ≠ k`; the blades multiply as
named (`i₁ i₂ = i₁₂`, …). -/
theorem clifford_relations :
    i1 * i1 = -1 ∧ i2 * i2 = -1 ∧ i3 * i3 = -1 ∧
    i1 * i2 = -(i2 * i1) ∧ i1 * i3 = -(i3 * i1) ∧ i2 * i3 = -(i3 * i2) ∧
    i1 * i2 = i12 ∧ i1 * i3 = i13 ∧ i2 * i3 = i23 ∧ i1 * i2 * i3 = i123 := by
  decide +kernel

/-- Associativity of the model on all `8³` triples of blades. -/
theorem blade_assoc :
    ((List.finRange 8).all fun a => (List.finRange 8).all fun b => (List.finRange 8).all fun c =>
      decide ((Cl.blade a : A) * (Cl.blade b * Cl.blade c) =
        (Cl.blade a * Cl.blade b) * Cl.blade c)) = true := by
  decide +kernel

/-! ### The order `𝒪₄` -/

/-- The standard lattice `ℤ[i₁,i₂,i₃]` (identity basis matrix). -/
def Λ₀ : AddSubgroup A := lat (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)

/-- Hermite basis of `𝒪₄` (rows), computed as the ring closure of
`ℤ[i₁,i₂,i₃]`, `(1+i₁₂₃)/2`, `ζ`. -/
def O4B : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1/4, 1/4, 1/4, 1/4, 1/4, 3/4, 1/4, 3/4;
    0, 1/2, 0, 0, 0, 0, 1/2, 0;
    0, 0, 1/2, 0, 0, 1/2, 0, 0;
    0, 0, 0, 1/2, 0, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Inverse of `O4B`. -/
def O4D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![4, -2, -2, -2, -2, 0, 2, -1;
    0, 2, 0, 0, 0, 0, -1, 0;
    0, 0, 2, 0, 0, -1, 0, 0;
    0, 0, 0, 2, 0, -1, -1, -1;
    0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

theorem O4B_mul_O4D : O4B * O4D = 1 := by
  apply eq_of_matBeq; decide +kernel
theorem O4D_mul_O4B : O4D * O4B = 1 := by
  apply eq_of_matBeq; decide +kernel

/-- The order `𝒪₄ ⊂ (-1,-1,-1 / ℚ)`. -/
def O4 : AddSubgroup A := lat O4B

theorem mem_O4_iff (x : A) : x ∈ O4 ↔ latCheck O4D x = true :=
  (latCheck_iff O4B O4D O4B_mul_O4D O4D_mul_O4B x).symm

/-- `𝒪₄` is an order (contains `1`, closed under products). -/
theorem O4_isOrder : IsOrder O4 := by
  apply lat_isOrder O4B O4D O4B_mul_O4D O4D_mul_O4B <;> decide +kernel

theorem Λ₀_isOrder : IsOrder Λ₀ := by
  apply lat_isOrder 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1) <;> decide +kernel

/-- `ℤ[i₁,i₂,i₃] ⊂ 𝒪₄`. -/
theorem Λ₀_le_O4 : Λ₀ ≤ O4 := by
  apply lat_le_lat_of_check _ O4B O4D O4B_mul_O4D O4D_mul_O4B; decide +kernel

/-- **Index** (l. 6487): `[𝒪₄ : ℤ[i₁,i₂,i₃]] = 64`. -/
theorem index_Λ₀_O4 : Λ₀.relIndex O4 = 64 := by
  have h := relIndex_lat (g := G) 1 1 O4B O4D (Matrix.one_mul 1) (Matrix.one_mul 1)
    O4B_mul_O4D O4D_mul_O4B Λ₀_le_O4
  rw [Matrix.one_mul] at h
  have hdet : O4D.det = 64 := by
    have hT : O4D.BlockTriangular id := by apply upperTri_of_check; decide +kernel
    rw [Matrix.det_of_isUpperTriangular hT]
    change ∏ i : Fin 8, O4D i i = 64
    rw [Fin.prod_univ_eight]; simp [O4D]; norm_num
  rw [hdet] at h
  exact_mod_cast h

/-- `(1+i₁₂₃)/2 ∈ 𝒪₄` and `ζ ∈ 𝒪₄`. -/
theorem h123_mem : h123 ∈ O4 := by rw [mem_O4_iff]; decide +kernel
theorem ζ_mem : ζ ∈ O4 := by rw [mem_O4_iff]; decide +kernel

/-- The rows of `O4B` as `ℤ`-combinations of words in `i₁`, `(1+i₁₂₃)/2`, `ζ`. -/
theorem O4B_rows :
    Cl.mk (O4B 0) = h123 + h123 * ζ - i1 * h123 + i1 * ζ ∧
    Cl.mk (O4B 1) = i1 - i1 * h123 ∧
    Cl.mk (O4B 2) = h123 * ζ - i1 * h123 + i1 * h123 * ζ ∧
    Cl.mk (O4B 3) = h123 - i1 * h123 + i1 * ζ ∧
    Cl.mk (O4B 4) = h123 * ζ - i1 * h123 + i1 * ζ - i1 * h123 * ζ ∧
    Cl.mk (O4B 5) = 1 - h123 - ζ + (2 : ℤ) • (h123 * ζ) - i1 * h123 + i1 * ζ ∧
    Cl.mk (O4B 6) = i1 - (2 : ℤ) • (i1 * h123) ∧
    Cl.mk (O4B 7) = -1 + (2 : ℤ) • h123 := by
  decide +kernel

theorem i1_mem_Λ₀ : i1 ∈ Λ₀ := by
  rw [Λ₀, ← latCheck_iff 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1) i1]; decide +kernel

/-- **Generation** (l. 6482–6483): `𝒪₄` is the order generated over
`ℤ[i₁,i₂,i₃]` by `(1+i₁₂₃)/2` and `ζ`: it contains them, and it is contained
in every order containing `ℤ[i₁,i₂,i₃]`, `(1+i₁₂₃)/2` and `ζ`. -/
theorem O4_generated :
    Λ₀ ≤ O4 ∧ h123 ∈ O4 ∧ ζ ∈ O4 ∧
    ∀ L : AddSubgroup A, IsOrder L → Λ₀ ≤ L → h123 ∈ L → ζ ∈ L → O4 ≤ L := by
  refine ⟨Λ₀_le_O4, h123_mem, ζ_mem, fun L hL h0 hh hz => ?_⟩
  have hi1 : i1 ∈ L := h0 i1_mem_Λ₀
  have h1 : (1 : A) ∈ L := hL.one_mem
  have hm := hL.mul_mem
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := O4B_rows
  refine lat_le_of_rows _ _ fun i => ?_
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin 8) = 0 from rfl, r0]
    exact L.add_mem (L.sub_mem (L.add_mem hh (hm _ _ hh hz)) (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
  · rw [show (⟨1, _⟩ : Fin 8) = 1 from rfl, r1]
    exact L.sub_mem hi1 (hm _ _ hi1 hh)
  · rw [show (⟨2, _⟩ : Fin 8) = 2 from rfl, r2]
    exact L.add_mem (L.sub_mem (hm _ _ hh hz) (hm _ _ hi1 hh)) (hm _ _ (hm _ _ hi1 hh) hz)
  · rw [show (⟨3, _⟩ : Fin 8) = 3 from rfl, r3]
    exact L.add_mem (L.sub_mem hh (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
  · rw [show (⟨4, _⟩ : Fin 8) = 4 from rfl, r4]
    exact L.sub_mem (L.add_mem (L.sub_mem (hm _ _ hh hz) (hm _ _ hi1 hh)) (hm _ _ hi1 hz))
      (hm _ _ (hm _ _ hi1 hh) hz)
  · rw [show (⟨5, _⟩ : Fin 8) = 5 from rfl, r5]
    exact L.add_mem (L.sub_mem (L.add_mem (L.sub_mem (L.sub_mem h1 hh) hz)
      (L.zsmul_mem (hm _ _ hh hz) 2)) (hm _ _ hi1 hh)) (hm _ _ hi1 hz)
  · rw [show (⟨6, _⟩ : Fin 8) = 6 from rfl, r6]
    exact L.sub_mem hi1 (L.zsmul_mem (hm _ _ hi1 hh) 2)
  · rw [show (⟨7, _⟩ : Fin 8) = 7 from rfl, r7]
    exact L.add_mem (L.neg_mem h1) (L.zsmul_mem hh 2)

/-- The regular-trace Gram matrix of `O4B` factors as `B · diag(trd(e_a²)) · Bᵀ`. -/
theorem O4_gram :
    (Matrix.of fun i j => Cl.regTrace ((Cl.mk (O4B i) : A) * Cl.mk (O4B j))) =
      O4B * Matrix.diagonal ![8, -8, -8, -8, -8, -8, -8, 8] * O4Bᵀ := by
  apply eq_of_matBeq; decide +kernel

/-- **Discriminant** (referee S13-10): the regular-trace discriminant of `𝒪₄`
is `4096 = 64²` (the square of that of the Hurwitz order, for
`𝒪₄ ≅ Hur ⊕ Hur`). -/
theorem disc_O4 : disc (g := G) O4B = 4096 := by
  unfold disc
  rw [O4_gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hB : O4B.det = 1 / 64 := by
    have hT : O4B.BlockTriangular id := by apply upperTri_of_check; decide +kernel
    rw [Matrix.det_of_isUpperTriangular hT]
    change ∏ i : Fin 8, O4B i i = 1 / 64
    rw [Fin.prod_univ_eight]; simp [O4B]; norm_num
  rw [hB]
  change (1 / 64 * ∏ i : Fin 8, (![8, -8, -8, -8, -8, -8, -8, 8] : Fin 8 → ℚ) i) * (1 / 64) = 4096
  rw [Fin.prod_univ_eight]
  simp
  norm_num

/-- **Maximality** (l. 6481–6482): `𝒪₄` is a maximal order (indeed the unique
maximal order containing `ℤ[i₁,i₂,i₃]`). Stated, not proved: the referee's
argument is the discriminant `4096` (`disc_O4`) together with the minimal
discriminant of an order in `Hur ⊕ Hur`. -/
theorem O4_maximal : IsMaximalOrder O4 := by
  sorry

/-- **Uniqueness** (l. 6481): every maximal order containing `ℤ[i₁,i₂,i₃]` is `𝒪₄`. -/
theorem O4_unique_maximal : ∀ L : AddSubgroup A, IsMaximalOrder L → Λ₀ ≤ L → L = O4 := by
  sorry

/-! ### The vector lattice `Vec(𝒪₄)` -/

/-- Basis `ζ, i₁, i₂, i₃` of `Vec(𝒪₄) = ℤ⁴ ∪ (ℤ⁴ + ζ)`. -/
def VecO4B : Matrix (Fin 4) (Fin (2 ^ 3)) ℚ :=
  !![1/2, 1/2, 1/2, 0, 1/2, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0]

/-- **`Vec(𝒪₄)`** (l. 6490, referee S13-10): the Clifford vectors of `𝒪₄`
are exactly the `ℤ`-span of `ζ, i₁, i₂, i₃`, i.e. `ℤ⁴ ∪ (ℤ⁴ + ζ)` in the
coordinates `x₀ + x₁ i₁ + x₂ i₂ + x₃ i₃`. -/
theorem vec_O4 (x : A) : (x ∈ O4 ∧ Cl.IsVec x) ↔ x ∈ (lat VecO4B : AddSubgroup A) := by
  constructor
  · rintro ⟨hx, hv⟩
    have h3 : Cl.coords x (3 : Fin 8) = 0 := hv 3 (by decide)
    have h5 : Cl.coords x (5 : Fin 8) = 0 := hv 5 (by decide)
    have h6 : Cl.coords x (6 : Fin 8) = 0 := hv 6 (by decide)
    have h7 : Cl.coords x (7 : Fin 8) = 0 := hv 7 (by decide)
    rw [O4, mem_lat_iff O4B O4D O4B_mul_O4D O4D_mul_O4B] at hx
    have hc : ∀ i, ∃ n : ℤ, vecMul (Cl.coords x) O4D i = n :=
      fun i => ⟨_, ((Rat.den_eq_one_iff _).1 (hx i)).symm⟩
    obtain ⟨n3, e3⟩ := hc 3
    obtain ⟨n5, e5⟩ := hc 5
    obtain ⟨n6, e6⟩ := hc 6
    obtain ⟨n7, e7⟩ := hc 7
    change ∑ i : Fin 8, Cl.coords x i * O4D i 3 = _ at e3
    change ∑ i : Fin 8, Cl.coords x i * O4D i 5 = _ at e5
    change ∑ i : Fin 8, Cl.coords x i * O4D i 6 = _ at e6
    change ∑ i : Fin 8, Cl.coords x i * O4D i 7 = _ at e7
    simp [Fin.sum_univ_eight, O4D, h3, h5, h6, h7] at e3 e5 e6 e7
    rw [mem_lat_iff_exists]
    refine ⟨![-n3, n7 - n3 - n6, n7 - n5, n3 - n7], ?_⟩
    suffices H : ∀ k : Fin 8, Cl.coords x k = ∑ i : Fin 4,
        (((![-n3, n7 - n3 - n6, n7 - n5, n3 - n7] : Fin 4 → ℤ) i : ℤ) : ℚ) * VecO4B i k from
      funext H
    intro k
    fin_cases k <;> simp [Fin.sum_univ_four, VecO4B, h3, h5, h6, h7] <;> linarith
  · intro hx
    refine ⟨?_, ?_⟩
    · have hle : (lat VecO4B : AddSubgroup A) ≤ O4 := by
        apply lat_le_lat_of_check _ O4B O4D O4B_mul_O4D O4D_mul_O4B; decide +kernel
      exact hle hx
    · let V : AddSubgroup A :=
        { carrier := {y | Cl.IsVec y}
          zero_mem' := fun k _ => rfl
          add_mem' := fun {a b} ha hb k hk => by
            change a k + b k = 0; rw [ha k hk, hb k hk, add_zero]
          neg_mem' := fun {a} ha k hk => by change -a k = 0; rw [ha k hk, neg_zero] }
      have hle : (lat VecO4B : AddSubgroup A) ≤ V := by
        refine lat_le_of_rows _ _ fun i => ?_
        change Cl.IsVec (Cl.mk (VecO4B i) : A)
        revert i; decide +kernel
      exact hle hx

/-! ### The unit `α` (finding S13-01) -/

/-- **S13-01, refutation of the printed `α`.** The printed
`α = (i₁ - i₁₂ - i₂₃ - i₃₁)/2` is not in `𝒪₄`, and `α ᾱ = 1 + i₁₂₃/2` is not
a scalar, so it is not a Clifford element. -/
theorem αPrinted_bad :
    αPrinted ∉ O4 ∧ αPrinted * Cl.conj αPrinted = 1 + (1/2 : ℚ) • i123 := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  have := (mem_O4_iff _).1 h
  revert this
  decide +kernel

/-- **Corrected `α`** (divergence, S13-01): `α = (1 - i₁₂ - i₂₃ - i₃₁)/2` lies
in `𝒪₄`, has `α ᾱ = ᾱ α = 1` (so it is a unit with inverse `ᾱ ∈ 𝒪₄`), and
`π_α : x ↦ α x α*` is the cyclic permutation `i₁ ↦ i₃ ↦ i₂ ↦ i₁`, fixing `1`. -/
theorem α_good :
    α ∈ O4 ∧ Cl.conj α ∈ O4 ∧ α * Cl.conj α = 1 ∧ Cl.conj α * α = 1 ∧
    α * 1 * Cl.rev α = 1 ∧ α * i1 * Cl.rev α = i3 ∧ α * i3 * Cl.rev α = i2 ∧
    α * i2 * Cl.rev α = i1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_O4_iff]; decide +kernel
  · rw [mem_O4_iff]; decide +kernel
  · decide +kernel

/-! ### The unit group -/

/-- The generators `i₁, i₂, i₃, ζ, α` (with the corrected `α`) are units of
`𝒪₄` of reduced norm `1`: `u ū = ū u = 1` with `ū ∈ 𝒪₄`. -/
theorem gens_units :
    ∀ u ∈ [i1, i2, i3, ζ, α], u ∈ units O4 := by
  intro u hu
  have key : ∀ u ∈ [i1, i2, i3, ζ, α],
      latCheck O4D u = true ∧ latCheck O4D (Cl.conj u) = true ∧
      u * Cl.conj u = 1 ∧ Cl.conj u * u = 1 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := key u hu
  exact ⟨(mem_O4_iff _).2 h1, Cl.conj u, (mem_O4_iff _).2 h2, h3, h4⟩

/-- **Unit group order** (l. 6548–6549): `|𝒪₄^×| = 576`. Stated, not proved. -/
theorem units_O4_card : (units O4).ncard = 576 := by
  sorry

/-- The `4 × 4` rational matrix of `π_u : x ↦ u x u*` on `V = span(1,i₁,i₂,i₃)`
(column `c` = image of the `c`-th basis vector). -/
def piMat (u : A) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r c => Cl.coords (u * (Cl.blade (![0, 1, 2, 4] c) : A) * Cl.rev u) (![0, 1, 2, 4] r)

/-- **The image `U`** (l. 6577, 6652): `π(𝒪₄^×)` has order `288`. Stated, not
proved. -/
theorem image_units_card : (piMat '' units O4).ncard = 288 := by
  sorry

/-! ### `SL₂(𝒪₄)`: the 20 relations of `sec:rel-gamma-o4` -/

/-- `S₀ = S π_{i₃}` (reading of referee S13-05). -/
def S₀ : M2 3 G := M2.S * M2.piU i3
/-- `S₁ = S π_{i₂}` (reading of referee S13-05). -/
def S₁ : M2 3 G := M2.S * M2.piU i2
/-- `T₀ = τ₁ π_{z₀}`, `z₀ = i₃` (reading of referee S13-05). -/
def T₀ : M2 3 G := M2.tau 1 * M2.piU i3
/-- `T₁ = τ₁ π_{z₁}`, `z₁ = i₂` (reading of referee S13-05). -/
def T₁ : M2 3 G := M2.tau 1 * M2.piU i2

/-- `z₂ = (1 - i₁₂ + i₁₃ - i₂₃)/2`. -/
def z2 : A := Cl.mk ![1/2, 0, 0, -1/2, 0, 1/2, -1/2, 0]
/-- `z₃ = (1 + i₁₂ - i₁₃ + i₂₃)/2`. -/
def z3 : A := Cl.mk ![1/2, 0, 0, 1/2, 0, -1/2, 1/2, 0]
/-- `z₄ = i₂₃`. -/
def z4 : A := i23
/-- `z₅ = (1 - i₃ + i₁₃ + i₂₃)/2`. -/
def z5 : A := Cl.mk ![1/2, 0, 0, 0, -1/2, 1/2, 1/2, 0]
/-- `z₆ = (1 - i₂ + i₁₂ - i₂₃)/2`. -/
def z6 : A := Cl.mk ![1/2, 0, -1/2, 1/2, 0, 0, -1/2, 0]
/-- `z₇ = (1 + i₃ - i₁₃ - i₂₃)/2`. -/
def z7 : A := Cl.mk ![1/2, 0, 0, 0, 1/2, -1/2, -1/2, 0]
/-- `z₈ = (1 + i₂ - i₁₂ + i₂₃)/2`. -/
def z8 : A := Cl.mk ![1/2, 0, 1/2, -1/2, 0, 0, 1/2, 0]

def π2 : M2 3 G := M2.piU z2
def π3 : M2 3 G := M2.piU z3
def π4 : M2 3 G := M2.piU z4
def π5 : M2 3 G := M2.piU z5
def π6 : M2 3 G := M2.piU z6
def π7 : M2 3 G := M2.piU z7
def π8 : M2 3 G := M2.piU z8

/-- The units `z_k` (and `i₂`, `i₃`) lie in `𝒪₄`, have `z z̄ = 1`, and
`(z*)⁻¹ = z'`, so `M2.piU z = diag(z, (z*)⁻¹)` is the paper's `π_z`. -/
theorem piU_units :
    ∀ u ∈ [i2, i3, z2, z3, z4, z5, z6, z7, z8],
      latCheck O4D u = true ∧ u * Cl.conj u = 1 ∧ Cl.rev u * Cl.par u = 1 := by
  decide +kernel

/-- The generators lie in `SL₂(𝒪₄)` in the sense that their pseudo-determinant
`a d* - b c*` is `1`. -/
theorem gens_pdet :
    ∀ M ∈ [S₀, S₁, T₀, T₁, π2, π3, π4, π5, π6, π7, π8], M2.pdet M = 1 := by
  decide +kernel

/-- Relation 1 of `sec:rel-gamma-o4` (l. 6794–6801): `S1 p4 S0` is `±I`. -/
theorem rel_1 : M2.IsPMOne (M2.prod [S₁, π4, S₀]) := by decide +kernel

/-- Relation 2 of `sec:rel-gamma-o4` (l. 6794–6801): `(T0 S0)^3` is `±I`. -/
theorem rel_2 : M2.IsPMOne (M2.prod [T₀, S₀, T₀, S₀, T₀, S₀]) := by decide +kernel

/-- Relation 3 of `sec:rel-gamma-o4` (l. 6794–6801): `(p2 S1 p3 S0)^2` is `±I`. -/
theorem rel_3 : M2.IsPMOne (M2.prod [π2, S₁, π3, S₀, π2, S₁, π3, S₀]) := by decide +kernel

/-- Relation 4 of `sec:rel-gamma-o4` (l. 6794–6801): `p4 S1 S0` is `±I`. -/
theorem rel_4 : M2.IsPMOne (M2.prod [π4, S₁, S₀]) := by decide +kernel

/-- Relation 5 of `sec:rel-gamma-o4` (l. 6794–6801): `(p5 S0)^2` is `±I`. -/
theorem rel_5 : M2.IsPMOne (M2.prod [π5, S₀, π5, S₀]) := by decide +kernel

/-- Relation 6 of `sec:rel-gamma-o4` (l. 6794–6801): `(p7 S0)^2` is `±I`. -/
theorem rel_6 : M2.IsPMOne (M2.prod [π7, S₀, π7, S₀]) := by decide +kernel

/-- Relation 7 of `sec:rel-gamma-o4` (l. 6794–6801): `(T1 S1)^3` is `±I`. -/
theorem rel_7 : M2.IsPMOne (M2.prod [T₁, S₁, T₁, S₁, T₁, S₁]) := by decide +kernel

/-- Relation 8 of `sec:rel-gamma-o4` (l. 6794–6801): `(p3 S0 p2 S1)^2` is `±I`. -/
theorem rel_8 : M2.IsPMOne (M2.prod [π3, S₀, π2, S₁, π3, S₀, π2, S₁]) := by decide +kernel

/-- Relation 9 of `sec:rel-gamma-o4` (l. 6794–6801): `p4 S0 S1` is `±I`. -/
theorem rel_9 : M2.IsPMOne (M2.prod [π4, S₀, S₁]) := by decide +kernel

/-- Relation 10 of `sec:rel-gamma-o4` (l. 6794–6801): `(p6 S1)^2` is `±I`. -/
theorem rel_10 : M2.IsPMOne (M2.prod [π6, S₁, π6, S₁]) := by decide +kernel

/-- Relation 11 of `sec:rel-gamma-o4` (l. 6794–6801): `(p8 S1)^2` is `±I`. -/
theorem rel_11 : M2.IsPMOne (M2.prod [π8, S₁, π8, S₁]) := by decide +kernel

/-- Relation 12 of `sec:rel-gamma-o4` (l. 6794–6801): `T1 p4 T0` is `±I`. -/
theorem rel_12 : M2.IsPMOne (M2.prod [T₁, π4, T₀]) := by decide +kernel

/-- Relation 13 of `sec:rel-gamma-o4` (l. 6794–6801): `(p2 T1 p3 T0)^2` is `±I`. -/
theorem rel_13 : M2.IsPMOne (M2.prod [π2, T₁, π3, T₀, π2, T₁, π3, T₀]) := by decide +kernel

/-- Relation 14 of `sec:rel-gamma-o4` (l. 6794–6801): `p4 T1 T0` is `±I`. -/
theorem rel_14 : M2.IsPMOne (M2.prod [π4, T₁, T₀]) := by decide +kernel

/-- Relation 15 of `sec:rel-gamma-o4` (l. 6794–6801): `(p5 T0)^3` is `±I`. -/
theorem rel_15 : M2.IsPMOne (M2.prod [π5, T₀, π5, T₀, π5, T₀]) := by decide +kernel

/-- Relation 16 of `sec:rel-gamma-o4` (l. 6794–6801): `(p7 T0)^3` is `±I`. -/
theorem rel_16 : M2.IsPMOne (M2.prod [π7, T₀, π7, T₀, π7, T₀]) := by decide +kernel

/-- Relation 17 of `sec:rel-gamma-o4` (l. 6794–6801): `(p3 T0 p2 T1)^2` is `±I`. -/
theorem rel_17 : M2.IsPMOne (M2.prod [π3, T₀, π2, T₁, π3, T₀, π2, T₁]) := by decide +kernel

/-- Relation 18 of `sec:rel-gamma-o4` (l. 6794–6801): `p4 T0 T1` is `±I`. -/
theorem rel_18 : M2.IsPMOne (M2.prod [π4, T₀, T₁]) := by decide +kernel

/-- Relation 19 of `sec:rel-gamma-o4` (l. 6794–6801): `(p6 T1)^3` is `±I`. -/
theorem rel_19 : M2.IsPMOne (M2.prod [π6, T₁, π6, T₁, π6, T₁]) := by decide +kernel

/-- Relation 20 of `sec:rel-gamma-o4` (l. 6794–6801): `(p8 T1)^3` is `±I`. -/
theorem rel_20 : M2.IsPMOne (M2.prod [π8, T₁, π8, T₁, π8, T₁]) := by decide +kernel

/-! ### The index `120` (`prop:index-120`) -/

/-- A Clifford-monoid element (or `0`): `x x̄` is a scalar and `π_x` preserves
Clifford vectors. -/
def IsCliffordOrZero (x : A) : Prop :=
  x = 0 ∨ ((∃ q : ℚ, q ≠ 0 ∧ x * Cl.conj x = q • (1 : A)) ∧
    ∀ v : A, Cl.IsVec v → Cl.IsVec (x * v * Cl.rev x))

/-- `SL₂(L)` for a lattice `L` (paper l. 396–403 / `def:gl2`, the Clifford SL₂):
entries in `L` and in the Clifford monoid (or `0`), pseudo-determinant
`a d* - b c* = 1`, and `a b*, c d*, a* c, b* d ∈ V`. -/
def SL2 (L : AddSubgroup A) : Set (M2 3 G) :=
  {M | M.a ∈ L ∧ M.b ∈ L ∧ M.c ∈ L ∧ M.d ∈ L ∧
    IsCliffordOrZero M.a ∧ IsCliffordOrZero M.b ∧ IsCliffordOrZero M.c ∧ IsCliffordOrZero M.d ∧
    M2.pdet M = 1 ∧ Cl.IsVec (M.a * Cl.rev M.b) ∧ Cl.IsVec (M.c * Cl.rev M.d) ∧
    Cl.IsVec (Cl.rev M.a * M.c) ∧ Cl.IsVec (Cl.rev M.b * M.d)}

/-- **`prop:index-120`(3)** (l. 6834–6934): `SL₂(ℤ[i₁,i₂,i₃])` has index `120`
in `SL₂(𝒪₄)`, phrased as: there is a set of `120` right-coset
representatives `R ⊂ SL₂(𝒪₄)` with every `g ∈ SL₂(𝒪₄)` uniquely of the form
`h r`, `h ∈ SL₂(ℤ[i₁,i₂,i₃])`, `r ∈ R`. (Right cosets `H g`, as noted by the
referee, S13-06(a).) Stated, not proved. -/
theorem index_120 :
    ∃ R : Finset (M2 3 G), R.card = 120 ∧ (∀ r ∈ R, r ∈ SL2 O4) ∧
      ∀ g ∈ SL2 O4, ∃! r, r ∈ R ∧ ∃ h ∈ SL2 Λ₀, g = h * r := by
  sorry

end CliffCases.C111
