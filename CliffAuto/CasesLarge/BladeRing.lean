import CliffAuto.CasesLarge.Lemmas

/-!
# The blade model `Cl m g` is an associative `ℚ`-algebra, for every `m` and `g`

`CasesLarge/Model.lean` defines the blade model `Cl m g = ℚ^(2^m)` with explicit structure
constants `bladeCoef m g a b = (-1)^{swapCount m a b} · sqFactor m g a b`, and proves
associativity only per instance, by a kernel check (`mul_assoc_of_check`,
`mul_assoc_of_cocycle`). Here we prove the cocycle identity for all `m` and `g`
(`bladeCoef_cocycle`), and build the `Ring` and `Algebra ℚ` instances on `Cl m g` in
general (`Cl.instRing`, `Cl.instAlgebra`). Their fields are the same as those of the
per-file instances `NotInvariant.ringA`, `O4Euclidean.ringA`, `Ex113.ringA`.

We also prove, for all `m` and `g`, the Clifford relations of the generators
`Cl.gen j = e_{2^j}` (`gen_mul_self`, `gen_anticomm`) and that every blade is the ordered
product of its generators (`blade_eq_prod_gen`).

Sign convention: in the model `e_j² = g j`. This is the paper's `Clf` of the form
`-∑ g_j x_j²` (`v² = -q(v)`, `defn:CliffordAlgebra`, auto-tex L1036–1045), i.e. Mathlib's
`CliffordAlgebra` of `∑ g_j x_j²`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 16(a)). No human has reviewed this file yet.
-/

namespace CliffCases

open Finset

/-! ### The cocycle identity -/

section Cocycle

private theorem length_filter_range (p : ℕ → Bool) (s : ℕ) :
    ((List.range s).filter p).length = ∑ t ∈ range s, if p t then 1 else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
    by_cases h : p s <;> simp [h]

private theorem sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ s ∈ range m, f s := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- `swapCount` as a double sum. -/
theorem swapCount_eq_sum (m a b : ℕ) :
    swapCount m a b = ∑ s ∈ range m, ∑ t ∈ range s,
      if a.testBit s ∧ b.testBit t then 1 else 0 := by
  rw [swapCount, sum_map_range]
  refine sum_congr rfl fun s _ => ?_
  by_cases ha : a.testBit s
  · simp [ha, length_filter_range]
  · simp [ha]

/-- The indicator of a bit, in `ZMod 2`. -/
private def χ (a s : ℕ) : ZMod 2 := if a.testBit s then 1 else 0

private theorem χ_xor (a b s : ℕ) : χ (a ^^^ b) s = χ a s + χ b s := by
  unfold χ
  rw [Nat.testBit_xor]
  cases a.testBit s <;> cases b.testBit s <;> decide

private theorem swapCount_cast (m a b : ℕ) :
    (swapCount m a b : ZMod 2) = ∑ s ∈ range m, ∑ t ∈ range s, χ a s * χ b t := by
  rw [swapCount_eq_sum]
  push_cast
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  unfold χ
  by_cases ha : a.testBit s <;> by_cases hb : b.testBit t <;> simp [ha, hb]

private theorem swapCount_xor_right (m a b c : ℕ) :
    (swapCount m a (b ^^^ c) : ZMod 2) = swapCount m a b + swapCount m a c := by
  simp only [swapCount_cast, χ_xor, mul_add, sum_add_distrib]

private theorem swapCount_xor_left (m a b c : ℕ) :
    (swapCount m (a ^^^ b) c : ZMod 2) = swapCount m a c + swapCount m b c := by
  simp only [swapCount_cast, χ_xor, add_mul, sum_add_distrib]

private theorem neg_one_pow_eq_of_cast {n₁ n₂ : ℕ} (h : (n₁ : ZMod 2) = n₂) :
    (-1 : ℤ) ^ n₁ = (-1 : ℤ) ^ n₂ := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem sqFactor_eq_prod (m : ℕ) (g : Fin m → ℤ) (a b : ℕ) :
    sqFactor m g a b = ∏ j : Fin m, if a.testBit j.val && b.testBit j.val then g j else 1 := by
  rw [sqFactor, Fin.prod_univ_def]

theorem sqFactor_cocycle (m : ℕ) (g : Fin m → ℤ) (a b c : ℕ) :
    sqFactor m g b c * sqFactor m g a (b ^^^ c) =
      sqFactor m g a b * sqFactor m g (a ^^^ b) c := by
  simp only [sqFactor_eq_prod, ← prod_mul_distrib, Nat.testBit_xor]
  refine prod_congr rfl fun j _ => ?_
  cases a.testBit j.val <;> cases b.testBit j.val <;> cases c.testBit j.val <;> simp

/-- The cocycle identity of the structure constants, for every `m` and `g`. -/
theorem bladeCoef_cocycle (m : ℕ) (g : Fin m → ℤ) (a b c : ℕ) :
    bladeCoef m g b c * bladeCoef m g a (b ^^^ c) =
      bladeCoef m g a b * bladeCoef m g (a ^^^ b) c := by
  unfold bladeCoef
  rw [← Int.cast_mul, ← Int.cast_mul]
  congr 1
  have hs : (-1 : ℤ) ^ (swapCount m b c + swapCount m a (b ^^^ c)) =
      (-1 : ℤ) ^ (swapCount m a b + swapCount m (a ^^^ b) c) := by
    apply neg_one_pow_eq_of_cast
    push_cast
    rw [swapCount_xor_right, swapCount_xor_left]
    ring
  have hf := sqFactor_cocycle m g a b c
  calc (-1 : ℤ) ^ swapCount m b c * sqFactor m g b c *
        ((-1) ^ swapCount m a (b ^^^ c) * sqFactor m g a (b ^^^ c))
      = (-1 : ℤ) ^ (swapCount m b c + swapCount m a (b ^^^ c)) *
          (sqFactor m g b c * sqFactor m g a (b ^^^ c)) := by ring
    _ = (-1 : ℤ) ^ (swapCount m a b + swapCount m (a ^^^ b) c) *
          (sqFactor m g a b * sqFactor m g (a ^^^ b) c) := by rw [hs, hf]
    _ = _ := by ring

end Cocycle

namespace Cl

variable {m : ℕ} {g : Fin m → ℤ}

/-- Associativity of the blade model, for every `m` and `g`. -/
theorem mul_assoc' (x y z : Cl m g) : x * (y * z) = x * y * z := by
  refine Cl.mul_assoc_of_blades (fun a b c => ?_) x y z
  have hc : bladeCoef m g b.val c.val * bladeCoef m g a.val (b ^^^ c).val =
      bladeCoef m g a.val b.val * bladeCoef m g (a ^^^ b).val c.val := by
    rw [xor_val_eq, xor_val_eq]; exact bladeCoef_cocycle m g _ _ _
  rw [blade_mul_blade b c, Cl.mul_smul, blade_mul_blade a (b ^^^ c), smul_smul,
    blade_mul_blade a b, Cl.smul_mul, blade_mul_blade (a ^^^ b) c, smul_smul, hc, xor_assoc']

/-- The blade model is a ring, for every `m` and `g`. Same fields as the per-file
instances `NotInvariant.ringA`, `O4Euclidean.ringA`, `Ex113.ringA`. -/
instance instRing : Ring (Cl m g) where
  __ := (inferInstance : AddCommGroup (Cl m g))
  mul := (· * ·)
  one := 1
  mul_assoc x y z := (mul_assoc' x y z).symm
  one_mul := Cl.one_mul
  mul_one := Cl.mul_one
  left_distrib := Cl.mul_add
  right_distrib := Cl.add_mul
  zero_mul := Cl.zero_mul
  mul_zero := Cl.mul_zero

/-- The blade model is a `ℚ`-algebra, for every `m` and `g`. -/
instance instAlgebra : Algebra ℚ (Cl m g) := Algebra.ofModule Cl.smul_mul Cl.mul_smul

theorem algebraMap_eq (r : ℚ) : algebraMap ℚ (Cl m g) r = r • (1 : Cl m g) :=
  Algebra.algebraMap_eq_smul_one r

/-! ### Generators and blades -/

theorem blade_zero_eq_one : (blade 0 : Cl m g) = 1 := rfl

/-- The bitmask `2^j` of the generator `e_{j+1}`, as a blade index. -/
def genIdx (j : Fin m) : Fin (2 ^ m) := ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.isLt⟩

theorem swapCount_two_pow (i j : ℕ) (hi : i < m) :
    swapCount m (2 ^ i) (2 ^ j) = if j < i then 1 else 0 := by
  rw [swapCount_eq_sum]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  rw [sum_eq_single i]
  · by_cases hji : j < i
    · rw [if_pos hji, sum_eq_single j]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; simp at h; omega
    · rw [if_neg hji]
      apply sum_eq_zero
      intro t ht
      simp at ht
      simp; omega
  · intro s _ hs; apply sum_eq_zero; intro t _; simp [Ne.symm hs]
  · intro h; simp at h; omega

theorem sqFactor_two_pow (i j : ℕ) (hi : i < m) :
    sqFactor m g (2 ^ i) (2 ^ j) = if i = j then g ⟨i, hi⟩ else 1 := by
  rw [sqFactor_eq_prod]
  simp only [Nat.testBit_two_pow]
  split_ifs with h
  · subst h
    rw [prod_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      have : i ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  · apply prod_eq_one
    intro k _
    by_cases hk : i = k.val
    · subst hk; simp; intro h'; omega
    · simp [hk]

theorem gen_mul_gen (i j : Fin m) :
    (gen i.val : Cl m g) * gen j.val =
      bladeCoef m g (2 ^ i.val) (2 ^ j.val) • blade (2 ^ i.val ^^^ 2 ^ j.val) := by
  have := blade_mul_blade (m := m) (g := g) (genIdx i) (genIdx j)
  rw [xor_val_eq] at this
  exact this

/-- `e_j² = g j`, for every `m` and `g`. -/
theorem gen_mul_self (j : Fin m) : (gen j.val : Cl m g) * gen j.val = (g j : ℚ) • 1 := by
  rw [gen_mul_gen, Nat.xor_self, blade_zero_eq_one]
  unfold bladeCoef
  rw [swapCount_two_pow _ _ j.isLt, sqFactor_two_pow _ _ j.isLt]
  simp

/-- `e_i e_j = - e_j e_i` for `i ≠ j`, for every `m` and `g`. -/
theorem gen_anticomm (i j : Fin m) (h : i ≠ j) :
    (gen i.val : Cl m g) * gen j.val = -((gen j.val : Cl m g) * gen i.val) := by
  have hij : i.val ≠ j.val := fun h' => h (Fin.ext h')
  rw [gen_mul_gen, gen_mul_gen, Nat.xor_comm (2 ^ j.val)]
  unfold bladeCoef
  rw [swapCount_two_pow _ _ i.isLt, sqFactor_two_pow _ _ i.isLt,
    swapCount_two_pow _ _ j.isLt, sqFactor_two_pow _ _ j.isLt, if_neg hij, if_neg hij.symm]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [if_neg (by omega), if_pos hlt]; push_cast; module
  · rw [if_pos hlt, if_neg (by omega)]; push_cast; module

private theorem testBit_mod_lt {r n i : ℕ} (h : (r % 2 ^ n).testBit i = true) : i < n := by
  rw [Nat.testBit_mod_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem bladeCoef_mod_two_pow (r n : ℕ) : bladeCoef m g (r % 2 ^ n) (2 ^ n) = 1 := by
  unfold bladeCoef
  have hs : swapCount m (r % 2 ^ n) (2 ^ n) = 0 := by
    rw [swapCount_eq_sum]
    apply sum_eq_zero; intro s _; apply sum_eq_zero; intro t ht
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := testBit_mod_lt h1
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h2
    simp at ht; omega
  have hf : sqFactor m g (r % 2 ^ n) (2 ^ n) = 1 := by
    rw [sqFactor_eq_prod]
    apply prod_eq_one; intro k _
    rw [if_neg]
    simp only [Bool.and_eq_true, not_and]
    intro h1 h2
    have := testBit_mod_lt h1
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h2
    omega
  rw [hs, hf]; simp

private theorem testBit_false_of_lt {r n i : ℕ} (hr : r < 2 ^ (n + 1)) (hi : n < i) :
    r.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hi))

private theorem xor_mod_two_pow {r n : ℕ} (hr : r < 2 ^ (n + 1)) (hb : r.testBit n = true) :
    r % 2 ^ n ^^^ 2 ^ n = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  rcases lt_trichotomy i n with h | h | h
  · simp [h, show n ≠ i by omega]
  · subst h; simp [hb]
  · simp [show ¬ i < n by omega, show n ≠ i by omega, testBit_false_of_lt hr h]

private theorem mod_two_pow_eq {r n : ℕ} (hr : r < 2 ^ (n + 1)) (hb : r.testBit n = false) :
    r % 2 ^ n = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  rcases lt_trichotomy i n with h | h | h
  · simp [h]
  · subst h; simp [hb]
  · simp [show ¬ i < n by omega, testBit_false_of_lt hr h]

theorem blade_eq_prod_gen_aux (n : ℕ) (hn : n ≤ m) (r : ℕ) (hr : r < 2 ^ n) :
    (blade r : Cl m g) =
      (((List.range n).filter fun j => r.testBit j).map fun j => (gen j : Cl m g)).prod := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst this; simp [blade_zero_eq_one]
  | succ n ih =>
    have hr' : r % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hfil : ((List.range n).filter fun j => r.testBit j) =
        (List.range n).filter fun j => (r % 2 ^ n).testBit j := by
      apply List.filter_congr
      intro x hx
      rw [List.mem_range] at hx
      simp [Nat.testBit_mod_two_pow, hx]
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, hfil,
      ← ih (by omega) _ hr']
    by_cases hb : r.testBit n
    · rw [List.filter_singleton, hb]
      simp only [Bool.cond_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        _root_.mul_one]
      have hn' : n < m := by omega
      have := blade_mul_blade (m := m) (g := g) ⟨r % 2 ^ n, lt_of_lt_of_le hr'
        (Nat.pow_le_pow_right (by norm_num) (by omega))⟩ (genIdx ⟨n, hn'⟩)
      rw [xor_val_eq] at this
      simp only [genIdx] at this
      change (blade r : Cl m g) = blade (r % 2 ^ n) * blade (2 ^ n)
      rw [this]
      rw [bladeCoef_mod_two_pow, xor_mod_two_pow hr hb, one_smul]
    · have hb' : r.testBit n = false := by simpa using hb
      rw [List.filter_singleton, hb']
      simp only [Bool.cond_false, List.map_nil, List.prod_nil, _root_.mul_one]
      rw [mod_two_pow_eq hr hb']

/-- Every blade is the ordered product of its generators, for every `m` and `g`:
`e_S = e_{s₁} ⋯ e_{s_k}` for `S = {s₁ < ⋯ < s_k}` (bit `j` ↔ `Cl.gen j`). -/
theorem blade_eq_prod_gen (k : Fin (2 ^ m)) :
    (blade k.val : Cl m g) =
      (((List.range m).filter fun j => k.val.testBit j).map fun j => (gen j : Cl m g)).prod :=
  blade_eq_prod_gen_aux m le_rfl k.val k.isLt

end Cl

end CliffCases
