import CliffAuto.CasesLarge.Model

/-!
# Generic lemmas for the concrete Clifford model

Generation of lattices by words, and conjugation of lattices, in the concrete
model `CliffCases.Cl` of `Model.lean` (the paper's `Clf(W,q)`, `v² = -q(v)`,
is Mathlib's `CliffordAlgebra (-q)`; the model is the explicit
structure-constant version).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code,
via a workflow orchestration script) working for Taylor Dupuy, 2026-11-08.
Responsibility for the mathematics stays with the human authors; no human has
reviewed this file yet.
-/

namespace CliffCases

open Matrix

variable {m : ℕ} {g : Fin m → ℤ}

theorem Cl.ext_coords {x y : Cl m g} (h : ∀ k, Cl.coords x k = Cl.coords y k) : x = y :=
  funext h

/-- Every blade lies in the standard lattice `ℤ[e₁,…,e_m]`. -/
theorem blade_mem_std (S : Fin (2 ^ m)) :
    (Cl.blade S.val : Cl m g) ∈ lat (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) := by
  have : (Cl.blade S.val : Cl m g) = Cl.mk ((1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) S) := by
    funext j
    change (if j.val = S.val then (1 : ℚ) else 0) = (1 : Matrix _ _ ℚ) S j
    rw [Matrix.one_apply]
    by_cases h : S = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'.symm))]
  rw [this]
  exact row_mem_lat _ S

/-- The words `e_S` and `e_S · gᵢ` in a list of generators. -/
def wordsOf {k : ℕ} (gens : Fin k → Cl m g) : Fin (2 ^ m) × Fin (k + 1) → Cl m g :=
  fun p => Fin.cases (Cl.blade p.1.val) (fun t => Cl.blade p.1.val * gens t) p.2

theorem wordsOf_mem {k : ℕ} (gens : Fin k → Cl m g) (L : AddSubgroup (Cl m g)) (hL : IsOrder L)
    (h0 : lat (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) ≤ L) (hg : ∀ t, gens t ∈ L)
    (p : Fin (2 ^ m) × Fin (k + 1)) : wordsOf gens p ∈ L := by
  obtain ⟨S, t⟩ := p
  cases t using Fin.cases with
  | zero => exact h0 (blade_mem_std S)
  | succ t => exact hL.mul_mem _ _ (h0 (blade_mem_std S)) (hg t)

/-- If every row of `B` is an integral combination of elements of `L`, then
`lat B ≤ L`. -/
theorem lat_le_of_comb {n : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (W : ι → Cl m g) (C : Fin n → ι → ℤ)
    (h : ∀ i, (Cl.mk (B i) : Cl m g) = ∑ j, C i j • W j)
    (L : AddSubgroup (Cl m g)) (hW : ∀ j, W j ∈ L) : lat B ≤ L := by
  refine lat_le_of_rows B L fun i => ?_
  rw [h i]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hW j) _

/-- Kernel-checkable form of the hypothesis of `lat_le_of_comb`. -/
def combCheck {n : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (W : ι → Cl m g) (C : Fin n → ι → ℤ) : Bool :=
  (List.finRange n).all fun i => decide ((Cl.mk (B i) : Cl m g) = ∑ j, C i j • W j)

theorem comb_of_check {n : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (W : ι → Cl m g) (C : Fin n → ι → ℤ) (h : combCheck B W C = true) :
    ∀ i, (Cl.mk (B i) : Cl m g) = ∑ j, C i j • W j := by
  intro i
  unfold combCheck at h
  rw [List.all_eq_true] at h
  simpa using h i (List.mem_finRange i)

/-- The additive map `x ↦ v x w`. -/
def sandwich (v w : Cl m g) : Cl m g →+ Cl m g where
  toFun x := v * x * w
  map_zero' := by rw [Cl.mul_zero, Cl.zero_mul]
  map_add' x y := by rw [Cl.mul_add, Cl.add_mul]

/-- **Conjugation of lattices.** Let `w` have inverse `w'`, and suppose the
product is associative. If `w' Bⱼ w ⊂ L'` and `w L' w' ⊂ L` on bases, then
`L' = w' L w`. -/
theorem conj_lat_eq {n n' : ℕ} (hassoc : ∀ x y z : Cl m g, x * (y * z) = x * y * z)
    (w w' : Cl m g) (hww' : w * w' = 1) (hw'w : w' * w = 1)
    (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) (B' : Matrix (Fin n') (Fin (2 ^ m)) ℚ)
    (h1 : ∀ i, w' * Cl.mk (B i) * w ∈ (lat B' : AddSubgroup (Cl m g)))
    (h2 : ∀ i, w * Cl.mk (B' i) * w' ∈ (lat B : AddSubgroup (Cl m g))) (y : Cl m g) :
    y ∈ (lat B' : AddSubgroup (Cl m g)) ↔ ∃ x ∈ (lat B : AddSubgroup (Cl m g)), y = w' * x * w := by
  have hle : (lat B : AddSubgroup (Cl m g)).map (sandwich w' w) ≤ lat B' := by
    rw [AddSubgroup.map_le_iff_le_comap]
    exact lat_le_of_rows B _ fun i => h1 i
  have hle' : (lat B' : AddSubgroup (Cl m g)).map (sandwich w w') ≤ lat B := by
    rw [AddSubgroup.map_le_iff_le_comap]
    exact lat_le_of_rows B' _ fun i => h2 i
  constructor
  · intro hy
    refine ⟨w * y * w', hle' ⟨y, hy, rfl⟩, ?_⟩
    rw [hassoc w' (w * y) w', hassoc w' w y, hw'w, Cl.one_mul, ← hassoc y w' w, hw'w,
      Cl.mul_one]
  · rintro ⟨x, hx, rfl⟩
    exact hle ⟨x, hx, rfl⟩

/-! ### Associativity from the cocycle identity of the structure constants -/

theorem xor_xor_cancel (a k : Fin (2 ^ m)) : a ^^^ (a ^^^ k) = k := by
  apply Fin.ext
  rw [Cl.xor_val_eq, Cl.xor_val_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_assoc' (a b c : Fin (2 ^ m)) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by
  apply Fin.ext
  rw [Cl.xor_val_eq, Cl.xor_val_eq, Cl.xor_val_eq, Cl.xor_val_eq, Nat.xor_assoc]

/-- `e_a e_b = bladeCoef(a, b) e_{a xor b}`. -/
theorem blade_mul_blade (a b : Fin (2 ^ m)) :
    (Cl.blade a.val : Cl m g) * Cl.blade b.val = bladeCoef m g a.val b.val • Cl.blade (a ^^^ b).val := by
  funext k
  rw [Cl.mul_apply, Finset.sum_eq_single a]
  · change (if a.val = a.val then (1 : ℚ) else 0) * (if (a ^^^ k).val = b.val then 1 else 0) *
        bladeCoef m g a.val (a ^^^ k).val =
      bladeCoef m g a.val b.val * (if k.val = (a ^^^ b).val then 1 else 0)
    by_cases h : a ^^^ k = b
    · have hk : k = a ^^^ b := by rw [← h, xor_xor_cancel]
      rw [h, if_pos rfl, if_pos rfl, if_pos (congrArg Fin.val hk)]; ring
    · have hk : k ≠ a ^^^ b := fun hk => h (by rw [hk, xor_xor_cancel])
      rw [if_neg (fun h' => h (Fin.ext h')), if_neg (fun h' => hk (Fin.ext h'))]; ring
  · intro a' _ ha'
    change (if a'.val = a.val then (1 : ℚ) else 0) * _ * _ = 0
    rw [if_neg (fun h' => ha' (Fin.ext h'))]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The cocycle identity of the structure constants, as a kernel check. -/
def cocycleCheck (m : ℕ) (g : Fin m → ℤ) : Bool :=
  (List.finRange (2 ^ m)).all fun a => (List.finRange (2 ^ m)).all fun b =>
    (List.finRange (2 ^ m)).all fun c =>
      decide (bladeCoef m g b.val c.val * bladeCoef m g a.val (b ^^^ c).val =
        bladeCoef m g a.val b.val * bladeCoef m g (a ^^^ b).val c.val)

theorem mul_assoc_of_cocycle (h : cocycleCheck m g = true) (x y z : Cl m g) :
    x * (y * z) = x * y * z := by
  refine Cl.mul_assoc_of_blades (fun a b c => ?_) x y z
  have hc : bladeCoef m g b.val c.val * bladeCoef m g a.val (b ^^^ c).val =
      bladeCoef m g a.val b.val * bladeCoef m g (a ^^^ b).val c.val := by
    unfold cocycleCheck at h
    have h1 := List.all_eq_true.1 h a (List.mem_finRange a)
    have h2 := List.all_eq_true.1 h1 b (List.mem_finRange b)
    simpa using List.all_eq_true.1 h2 c (List.mem_finRange c)
  have hL : (Cl.blade a.val : Cl m g) * (Cl.blade b.val * Cl.blade c.val) =
      (bladeCoef m g b.val c.val * bladeCoef m g a.val (b ^^^ c).val) •
        Cl.blade (a ^^^ (b ^^^ c)).val := by
    rw [blade_mul_blade b c, Cl.mul_smul, blade_mul_blade a (b ^^^ c), smul_smul]
  have hR : (Cl.blade a.val : Cl m g) * Cl.blade b.val * Cl.blade c.val =
      (bladeCoef m g a.val b.val * bladeCoef m g (a ^^^ b).val c.val) •
        Cl.blade (a ^^^ b ^^^ c).val := by
    rw [blade_mul_blade a b, Cl.smul_mul, blade_mul_blade (a ^^^ b) c, smul_smul]
  rw [hL, hR, hc, xor_assoc']

end CliffCases
