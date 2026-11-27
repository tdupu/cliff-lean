import Mathlib

/-!
# A concrete model of the Clifford algebras of §§13–15

`cliff-revised.tex`, §§13–15 (`sec:1-1-1`, `sec:1-1-3`, `sec:1-1-1-1`,
lines 6479–7523) compute in the rational Clifford algebras
`(-1,-1,-1 / ℚ)`, `(-1,-1,-3 / ℚ)` and `(-1,-1,-1,-1 / ℚ)`.

Sign convention. The paper's `Clf(W, q)` has `v² = -q(v)`; Mathlib's
`CliffordAlgebra Q` has `ι(m)² = Q(m)`. So the paper's algebra is Mathlib's
`CliffordAlgebra (-q)`. In the paper's examples the generators satisfy
`i_j² = -1` (and `a₃² = -3` for `a₃ = √3·i₃`).

**Divergence (concrete model).** We do not use Mathlib's `CliffordAlgebra`.
The algebra on `m` anticommuting generators `e₁, …, e_m` with `e_j² = g j`
is modelled as `ℚ^(2^m)`, with coordinates on the blades `e_S`, `S ⊆ {1..m}`
encoded as a bitmask (bit `j-1` ↔ `e_j`; the blade is the product in
increasing order). Multiplication is given by explicit structure constants
`e_S e_T = (-1)^{#{(s,t) : s ∈ S, t ∈ T, t < s}} (∏_{j ∈ S ∩ T} g j) e_{S △ T}`.
This is the paper's `Clf` for the quadratic form `q = -∑ g_j x_j²`, i.e.
Mathlib's `CliffordAlgebra` of the diagonal form `∑ g_j x_j²`. Per instance we
prove the Clifford relations (`e_j² = g j`, `e_i e_j = - e_j e_i`) and
associativity on blades by `decide`; we prove bilinearity of the product in
general. We do not build a `Ring` instance or an isomorphism with Mathlib's
`CliffordAlgebra`.

Lattices (orders) are `ℤ`-spans of the rows of an explicit rational basis
matrix `B`; membership is decided through an explicit inverse `D`
(`mem_lat_iff`). Indices of lattices are computed with
`AddSubgroup.relIndex_eq_abs_det`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id
`claude-opus-5-5`, run in Claude Code through a workflow orchestration
script) working for Taylor Dupuy, on 2026-11-08. The basis matrices used in
the sibling files were computed by the agent with exact rational arithmetic in
Python (`fractions`, `sympy`), adapting the referee scripts recorded in
`ai/2026-11-08-referee-cliff-revised/sec-13-15-cases-large.md`; every fact used
is re-checked by the Lean kernel. Mathematical responsibility stays with the
human authors. No human has yet reviewed this formalization.
-/

namespace CliffCases

open Matrix Module

/-- Number of pairs `(s, t)` with `s ∈ a`, `t ∈ b`, `t < s` (bitmasks, `m` bits). -/
def swapCount (m a b : ℕ) : ℕ :=
  ((List.range m).map fun s =>
    if a.testBit s then ((List.range s).filter fun t => b.testBit t).length else 0).sum

/-- Product of the squares `g j` over the common generators of two blades. -/
def sqFactor (m : ℕ) (g : Fin m → ℤ) (a b : ℕ) : ℤ :=
  ((List.finRange m).map fun j => if a.testBit j.val && b.testBit j.val then g j else 1).prod

/-- Structure constant: `e_a e_b = bladeCoef m g a b • e_{a xor b}`. -/
def bladeCoef (m : ℕ) (g : Fin m → ℤ) (a b : ℕ) : ℚ :=
  (((-1 : ℤ) ^ swapCount m a b * sqFactor m g a b : ℤ) : ℚ)

/-- Number of generators in a blade. -/
def grade (m a : ℕ) : ℕ := ((List.range m).filter fun t => a.testBit t).length

/-- The concrete Clifford algebra on `m` generators with `e_j² = g j`
(the paper's `Clf` of the form `-∑ g_j x_j²`; Mathlib's `CliffordAlgebra`
of `∑ g_j x_j²`). Coordinates on the `2^m` blades. -/
def Cl (m : ℕ) (_g : Fin m → ℤ) : Type := Fin (2 ^ m) → ℚ

namespace Cl

variable {m : ℕ} {g : Fin m → ℤ}

instance : AddCommGroup (Cl m g) := inferInstanceAs (AddCommGroup (Fin (2 ^ m) → ℚ))
instance : Module ℚ (Cl m g) := inferInstanceAs (Module ℚ (Fin (2 ^ m) → ℚ))
/-- Equality test by listing the coordinates (fast in the kernel). -/
def beq (x y : Cl m g) : Bool :=
  (List.finRange (2 ^ m)).all fun k => decide ((x : Fin (2 ^ m) → ℚ) k = (y : Fin (2 ^ m) → ℚ) k)

theorem beq_iff (x y : Cl m g) : beq x y = true ↔ x = y := by
  unfold beq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext k
    simpa using h k (List.mem_finRange k)
  · rintro rfl k _
    simp

instance : DecidableEq (Cl m g) := fun x y => decidable_of_iff _ (beq_iff x y)

/-- View a coordinate vector as an element. -/
def mk (f : Fin (2 ^ m) → ℚ) : Cl m g := f

/-- The coordinate vector of an element. -/
def coords (x : Cl m g) : Fin (2 ^ m) → ℚ := x

@[simp] theorem add_apply (x y : Cl m g) (k : Fin (2 ^ m)) : (x + y) k = x k + y k := rfl
@[simp] theorem neg_apply (x : Cl m g) (k : Fin (2 ^ m)) : (-x) k = -x k := rfl
@[simp] theorem sub_apply (x y : Cl m g) (k : Fin (2 ^ m)) : (x - y) k = x k - y k := rfl
@[simp] theorem smul_apply (c : ℚ) (x : Cl m g) (k : Fin (2 ^ m)) : (c • x) k = c * x k := rfl
@[simp] theorem zero_apply (k : Fin (2 ^ m)) : (0 : Cl m g) k = 0 := rfl
@[simp] theorem zsmul_apply (c : ℤ) (x : Cl m g) (k : Fin (2 ^ m)) :
    (c • x) k = (c : ℚ) * x k := by
  change c • (x k) = _
  rw [zsmul_eq_mul]

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Cl m g) (k : Fin (2 ^ m)) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  Finset.sum_apply k s f

/-- The product, by the explicit structure constants. -/
instance : Mul (Cl m g) :=
  ⟨fun x y k => ∑ a : Fin (2 ^ m), x a * y (a ^^^ k) * bladeCoef m g a.val (a ^^^ k).val⟩

theorem mul_apply (x y : Cl m g) (k : Fin (2 ^ m)) :
    (x * y) k = ∑ a : Fin (2 ^ m), x a * y (a ^^^ k) * bladeCoef m g a.val (a ^^^ k).val := rfl

/-- The unit `1 = e_∅`. -/
instance : One (Cl m g) := ⟨fun k => if k.val = 0 then 1 else 0⟩

/-- The blade with bitmask `k`. -/
def blade (k : ℕ) : Cl m g := fun j => if j.val = k then 1 else 0

/-- The generator `e_{j+1}` (bit `j`). -/
def gen (j : ℕ) : Cl m g := blade (2 ^ j)

/-- Reversion `x ↦ x*` (the paper's `*`): `e_S ↦ (-1)^{|S|(|S|-1)/2} e_S`. -/
def rev (x : Cl m g) : Cl m g := fun k =>
  if (grade m k.val * (grade m k.val - 1) / 2) % 2 = 0 then x k else -x k

/-- Main involution `x ↦ x'`: `e_S ↦ (-1)^{|S|} e_S`. -/
def par (x : Cl m g) : Cl m g := fun k => if grade m k.val % 2 = 0 then x k else -x k

/-- Clifford conjugation `x ↦ x̄ = (x')*`. -/
def conj (x : Cl m g) : Cl m g := rev (par x)

/-- Scalar part. -/
def scalarPart (x : Cl m g) : ℚ := x ⟨0, Nat.two_pow_pos m⟩

/-- `x` is a Clifford vector (paravector), i.e. lies in `V = span(1, e₁, …, e_m)`. -/
def IsVec (x : Cl m g) : Prop := ∀ k : Fin (2 ^ m), 1 < grade m k.val → x k = 0

instance (x : Cl m g) : Decidable (IsVec x) :=
  @Fintype.decidableForallFintype _ _ (fun k => instDecidableForall) _

/-- The regular trace `trd(x) = tr(y ↦ x y) = 2^m · (scalar part of x)`. -/
def regTrace (x : Cl m g) : ℚ := (2 ^ m : ℚ) * scalarPart x

/-! ### Bilinearity -/

theorem mul_add (x y z : Cl m g) : x * (y + z) = x * y + x * z := by
  funext k
  simp only [mul_apply, add_apply, _root_.mul_add, _root_.add_mul, Finset.sum_add_distrib]

theorem add_mul (x y z : Cl m g) : (x + y) * z = x * z + y * z := by
  funext k
  simp only [mul_apply, add_apply, _root_.add_mul, Finset.sum_add_distrib]

theorem smul_mul (c : ℚ) (x y : Cl m g) : (c • x) * y = c • (x * y) := by
  funext k
  simp only [mul_apply, smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem mul_smul (c : ℚ) (x y : Cl m g) : x * (c • y) = c • (x * y) := by
  funext k
  simp only [mul_apply, smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem zero_mul (x : Cl m g) : (0 : Cl m g) * x = 0 := by
  funext k; simp [mul_apply]

theorem mul_zero (x : Cl m g) : x * (0 : Cl m g) = 0 := by
  funext k; simp [mul_apply]

theorem zsmul_mul (c : ℤ) (x y : Cl m g) : (c • x) * y = c • (x * y) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_mul]

theorem mul_zsmul (c : ℤ) (x y : Cl m g) : x * (c • y) = c • (x * y) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, mul_smul]

theorem sum_mul {ι : Type*} (s : Finset ι) (f : ι → Cl m g) (y : Cl m g) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ih]

theorem mul_sum {ι : Type*} (s : Finset ι) (f : ι → Cl m g) (x : Cl m g) :
    x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

end Cl

/-! ### Unit and associativity -/

namespace Cl

variable {m : ℕ} {g : Fin m → ℤ}

theorem swapCount_zero_left (b : ℕ) : swapCount m 0 b = 0 := by
  unfold swapCount
  simp [Nat.zero_testBit]

theorem swapCount_zero_right (a : ℕ) : swapCount m a 0 = 0 := by
  unfold swapCount
  simp [Nat.zero_testBit]

theorem sqFactor_zero_left (b : ℕ) : sqFactor m g 0 b = 1 := by
  unfold sqFactor
  simp [Nat.zero_testBit]

theorem sqFactor_zero_right (a : ℕ) : sqFactor m g a 0 = 1 := by
  unfold sqFactor
  simp [Nat.zero_testBit]

theorem bladeCoef_zero_left (b : ℕ) : bladeCoef m g 0 b = 1 := by
  simp [bladeCoef, swapCount_zero_left, sqFactor_zero_left]

theorem bladeCoef_zero_right (a : ℕ) : bladeCoef m g a 0 = 1 := by
  simp [bladeCoef, swapCount_zero_right, sqFactor_zero_right]

theorem xor_val_eq (a k : Fin (2 ^ m)) : (a ^^^ k).val = a.val ^^^ k.val := by
  rw [Fin.xor_val, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt k.isLt)]

theorem one_mul (x : Cl m g) : (1 : Cl m g) * x = x := by
  funext k
  rw [mul_apply, Finset.sum_eq_single (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))]
  · have h0 : ((⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) ^^^ k) = k := by
      apply Fin.ext; rw [xor_val_eq]; simp
    rw [h0]
    change (if (0 : ℕ) = 0 then (1 : ℚ) else 0) * x k * bladeCoef m g 0 k.val = x k
    rw [bladeCoef_zero_left]; simp
  · intro a _ ha
    have : a.val ≠ 0 := fun h => ha (Fin.ext h)
    change (if a.val = 0 then (1 : ℚ) else 0) * _ * _ = 0
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_one (x : Cl m g) : x * (1 : Cl m g) = x := by
  funext k
  rw [mul_apply, Finset.sum_eq_single k]
  · have h0 : (k ^^^ k) = (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) := by
      apply Fin.ext; rw [xor_val_eq]; simp
    rw [h0]
    change x k * (if (0 : ℕ) = 0 then (1 : ℚ) else 0) * bladeCoef m g k.val 0 = x k
    rw [bladeCoef_zero_right]; simp
  · intro a _ ha
    have : (a ^^^ k).val ≠ 0 := by
      rw [xor_val_eq]
      intro h
      exact ha (Fin.ext (Nat.xor_eq_zero_iff.1 h))
    change _ * (if (a ^^^ k).val = 0 then (1 : ℚ) else 0) * _ = 0
    rw [if_neg this, MulZeroClass.mul_zero, MulZeroClass.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every element is the sum of its coordinates times the blades. -/
theorem eq_sum_blade (x : Cl m g) :
    x = ∑ a : Fin (2 ^ m), coords x a • (blade a.val : Cl m g) := by
  funext k
  rw [sum_apply]
  change coords x k = ∑ a : Fin (2 ^ m), coords x a * (if k.val = a.val then 1 else 0)
  simp only [Fin.val_inj, _root_.mul_ite, _root_.mul_one, MulZeroClass.mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_smul_mul {ι : Type*} (s : Finset ι) (f : ι → ℚ) (u : ι → Cl m g) (y : Cl m g) :
    (∑ i ∈ s, f i • u i) * y = ∑ i ∈ s, f i • (u i * y) := by
  rw [sum_mul]; simp only [smul_mul]

theorem mul_sum_smul {ι : Type*} (s : Finset ι) (f : ι → ℚ) (u : ι → Cl m g) (x : Cl m g) :
    x * (∑ i ∈ s, f i • u i) = ∑ i ∈ s, f i • (x * u i) := by
  rw [mul_sum]; simp only [mul_smul]

/-- Associativity of the model follows from associativity on blades. -/
theorem mul_assoc_of_blades
    (h : ∀ a b c : Fin (2 ^ m), (blade a.val : Cl m g) * (blade b.val * blade c.val) =
      (blade a.val * blade b.val) * blade c.val) (x y z : Cl m g) :
    x * (y * z) = x * y * z := by
  have hL : x * (y * z) = ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
      (coords x a * (coords y b * coords z c)) • (blade a.val * (blade b.val * blade c.val)) := by
    conv_lhs => rw [eq_sum_blade x, eq_sum_blade y, eq_sum_blade z]
    rw [sum_smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_smul_mul, mul_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sum_smul, mul_sum_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, smul_smul, _root_.mul_assoc]
  have hxy : x * y = ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m),
      (coords x a * coords y b) • (blade a.val * blade b.val : Cl m g) := by
    conv_lhs => rw [eq_sum_blade x, eq_sum_blade y]
    rw [sum_smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
  have hR : x * y * z = ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
      (coords x a * (coords y b * coords z c)) • ((blade a.val * blade b.val) * blade c.val) := by
    rw [hxy]
    conv_lhs => rw [eq_sum_blade z]
    rw [sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul, mul_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, _root_.mul_assoc]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [h a b c]

/-- Kernel-checkable form of blade associativity. -/
def bladeAssocCheck (m : ℕ) (g : Fin m → ℤ) : Bool :=
  (List.finRange (2 ^ m)).all fun a => (List.finRange (2 ^ m)).all fun b =>
    (List.finRange (2 ^ m)).all fun c =>
      decide ((blade a.val : Cl m g) * (blade b.val * blade c.val) =
        (blade a.val * blade b.val) * blade c.val)

theorem mul_assoc_of_check (h : bladeAssocCheck m g = true) (x y z : Cl m g) :
    x * (y * z) = x * y * z := by
  refine mul_assoc_of_blades (fun a b c => ?_) x y z
  unfold bladeAssocCheck at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_finRange b)
  rw [List.all_eq_true] at h2
  simpa using h2 c (List.mem_finRange c)

end Cl

/-! ### Lattices -/

section Lattice

variable {m : ℕ} {g : Fin m → ℤ}

/-- The `ℤ`-lattice spanned by the rows of `B`. -/
def lat {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) : AddSubgroup (Cl m g) :=
  AddSubgroup.closure (Set.range fun i => (Cl.mk (B i) : Cl m g))

theorem mem_lat_iff_exists {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) (x : Cl m g) :
    x ∈ lat B ↔ ∃ c : Fin n → ℤ, x = Cl.mk (vecMul (fun i => (c i : ℚ)) B) := by
  unfold lat
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    funext k
    rw [Cl.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Cl.zsmul_apply _ _ _
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc]
    funext k
    rw [Cl.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Cl.zsmul_apply _ _ _

/-- Membership in a full-rank lattice is decided by the inverse basis matrix. -/
theorem mem_lat_iff {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (D : Matrix (Fin (2 ^ m)) (Fin n) ℚ) (hBD : B * D = 1) (hDB : D * B = 1) (x : Cl m g) :
    x ∈ lat B ↔ ∀ i, (vecMul (Cl.coords x) D i).den = 1 := by
  rw [mem_lat_iff_exists]
  constructor
  · rintro ⟨c, rfl⟩ i
    change (vecMul (vecMul (fun i => (c i : ℚ)) B) D i).den = 1
    rw [vecMul_vecMul, hBD, vecMul_one]
    exact Rat.den_intCast (c i)
  · intro h
    refine ⟨fun i => (vecMul (Cl.coords x) D i).num, ?_⟩
    have : (fun i => ((vecMul (Cl.coords x) D i).num : ℚ)) = vecMul (Cl.coords x) D := by
      funext i; exact (Rat.den_eq_one_iff _).1 (h i)
    rw [this, vecMul_vecMul, hDB, vecMul_one]
    rfl

/-- A lattice closed under multiplication on a spanning set is closed under
multiplication. -/
theorem lat_mul_mem {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (h : ∀ i j, (Cl.mk (B i) : Cl m g) * Cl.mk (B j) ∈ lat B) {x y : Cl m g}
    (hx : x ∈ lat B) (hy : y ∈ lat B) : x * y ∈ lat B := by
  unfold lat at *
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun] at hx hy
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  rw [Cl.sum_mul]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [Cl.mul_sum]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rw [Cl.zsmul_mul, Cl.mul_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (h i j) _) _

/-- A lattice `lat B` with basis matrix `B` and inverse `D`, as a `ℚ`-basis
of the algebra. -/
noncomputable def latBasis (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ)
    (D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) (hBD : B * D = 1) (hDB : D * B = 1) :
    Basis (Fin (2 ^ m)) ℚ (Cl m g) :=
  Basis.ofEquivFun
    { toFun := fun x => vecMul (Cl.coords x) D
      invFun := fun c => Cl.mk (vecMul c B)
      map_add' := fun x y => by
        change vecMul (Cl.coords x + Cl.coords y) D = _
        rw [add_vecMul]
      map_smul' := fun c x => by
        change vecMul (c • Cl.coords x) D = _
        rw [smul_vecMul]
        rfl
      left_inv := fun x => by
        change Cl.mk (vecMul (vecMul (Cl.coords x) D) B) = x
        rw [vecMul_vecMul, hDB, vecMul_one]
        rfl
      right_inv := fun c => by
        change vecMul (vecMul c B) D = c
        rw [vecMul_vecMul, hBD, vecMul_one] }

theorem latBasis_apply (B D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) (hBD : B * D = 1)
    (hDB : D * B = 1) (i : Fin (2 ^ m)) :
    (latBasis (g := g) B D hBD hDB i) = Cl.mk (B i) := by
  classical
  unfold latBasis
  rw [Basis.coe_ofEquivFun]
  change Cl.mk (vecMul (Pi.single i 1) B) = _
  rw [single_one_vecMul]
  rfl

theorem lat_eq_closure_latBasis (B D : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) (hBD : B * D = 1)
    (hDB : D * B = 1) :
    (lat B : AddSubgroup (Cl m g)) = AddSubgroup.closure (Set.range (latBasis B D hBD hDB)) := by
  unfold lat
  congr 2
  funext i
  rw [latBasis_apply]

/-- **Index formula.** For full-rank lattices `lat B₁ ≤ lat B₂` (with inverse
matrices `D₁`, `D₂`), `[lat B₂ : lat B₁] = |det (B₁ D₂)|`. -/
theorem relIndex_lat (B₁ D₁ B₂ D₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ)
    (h₁ : B₁ * D₁ = 1) (h₁' : D₁ * B₁ = 1) (h₂ : B₂ * D₂ = 1) (h₂' : D₂ * B₂ = 1)
    (hle : (lat B₁ : AddSubgroup (Cl m g)) ≤ lat B₂) :
    (((lat B₁ : AddSubgroup (Cl m g)).relIndex (lat B₂) : ℕ) : ℚ) = |(B₁ * D₂).det| := by
  classical
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hle (latBasis B₁ D₁ h₁ h₁') (latBasis B₂ D₂ h₂ h₂')
    (lat_eq_closure_latBasis B₁ D₁ h₁ h₁') (lat_eq_closure_latBasis B₂ D₂ h₂ h₂'),
    Basis.det_apply]
  congr 1
  rw [← det_transpose]
  congr 1
  ext i j
  rw [transpose_apply, Basis.toMatrix_apply, latBasis_apply]
  unfold latBasis
  rw [Basis.ofEquivFun_repr_apply]
  change vecMul (B₁ i) D₂ j = _
  rw [mul_apply]
  rfl

/-! #### Kernel-friendly checks -/

/-- Fast equality test for rational matrices (lists the entries). -/
def matBeq {n n' : ℕ} (M N : Matrix (Fin n) (Fin n') ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n').all fun j => decide (M i j = N i j)

theorem eq_of_matBeq {n n' : ℕ} {M N : Matrix (Fin n) (Fin n') ℚ} (h : matBeq M N = true) :
    M = N := by
  unfold matBeq at h
  rw [List.all_eq_true] at h
  ext i j
  have := h i (List.mem_finRange i)
  rw [List.all_eq_true] at this
  simpa using this j (List.mem_finRange j)

theorem upperTri_of_check {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (h : ((List.finRange n).all fun i => (List.finRange n).all fun j =>
      decide (j < i → M i j = 0)) = true) : M.BlockTriangular id := by
  intro i j hij
  rw [List.all_eq_true] at h
  have := h i (List.mem_finRange i)
  rw [List.all_eq_true] at this
  have h2 := this j (List.mem_finRange j)
  rw [decide_eq_true_iff] at h2
  exact h2 hij

/-- Membership test: all coordinates of `x` in the basis `B` (computed with
`D = B⁻¹`) are integers. -/
def latCheck {n : ℕ} (D : Matrix (Fin (2 ^ m)) (Fin n) ℚ) (x : Cl m g) : Bool :=
  (List.finRange n).all fun i => decide ((vecMul (Cl.coords x) D i).den = 1)

theorem latCheck_iff {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (D : Matrix (Fin (2 ^ m)) (Fin n) ℚ) (hBD : B * D = 1) (hDB : D * B = 1) (x : Cl m g) :
    latCheck D x = true ↔ x ∈ lat B := by
  rw [mem_lat_iff B D hBD hDB, latCheck, List.all_eq_true]
  constructor
  · intro h i; simpa using h i (List.mem_finRange i)
  · intro h i _; simpa using h i

/-- Lattice inclusion from the rows. -/
theorem lat_le_of_rows {n' : ℕ} (B₁ : Matrix (Fin n') (Fin (2 ^ m)) ℚ)
    (L : AddSubgroup (Cl m g)) (h : ∀ i, (Cl.mk (B₁ i) : Cl m g) ∈ L) : lat B₁ ≤ L := by
  unfold lat
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Lattice inclusion, checked row by row. -/
theorem lat_le_lat_of_check {n n' : ℕ} (B₁ : Matrix (Fin n') (Fin (2 ^ m)) ℚ)
    (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) (D : Matrix (Fin (2 ^ m)) (Fin n) ℚ)
    (hBD : B * D = 1) (hDB : D * B = 1)
    (h : ((List.finRange n').all fun i => latCheck D (Cl.mk (B₁ i) : Cl m g)) = true) :
    (lat B₁ : AddSubgroup (Cl m g)) ≤ lat B := by
  refine lat_le_of_rows B₁ _ fun i => ?_
  rw [← latCheck_iff B D hBD hDB]
  rw [List.all_eq_true] at h
  exact h i (List.mem_finRange i)

theorem row_mem_lat {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) (i : Fin n) :
    (Cl.mk (B i) : Cl m g) ∈ lat B :=
  AddSubgroup.subset_closure ⟨i, rfl⟩

/-- An order (in the sense of the paper, specialised to the concrete model):
a finitely generated additive subgroup containing `1`, closed under products.
(Full rank is automatic for the overorders considered below, which contain a
full-rank lattice.) -/
structure IsOrder (L : AddSubgroup (Cl m g)) : Prop where
  fg : ∃ (n : ℕ) (v : Fin n → Cl m g), L = AddSubgroup.closure (Set.range v)
  one_mem : (1 : Cl m g) ∈ L
  mul_mem : ∀ x y, x ∈ L → y ∈ L → x * y ∈ L

/-- A lattice with basis `B`, containing `1` and closed under products of basis
vectors (checked by `latCheck`), is an order. -/
theorem lat_isOrder {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ)
    (D : Matrix (Fin (2 ^ m)) (Fin n) ℚ) (hBD : B * D = 1) (hDB : D * B = 1)
    (h1 : latCheck D (1 : Cl m g) = true)
    (hmul : ((List.finRange n).all fun i => (List.finRange n).all fun j =>
      latCheck D ((Cl.mk (B i) : Cl m g) * Cl.mk (B j))) = true) :
    IsOrder (lat B : AddSubgroup (Cl m g)) where
  fg := ⟨n, fun i => Cl.mk (B i), rfl⟩
  one_mem := (latCheck_iff B D hBD hDB 1).1 h1
  mul_mem := fun x y hx hy => by
    refine lat_mul_mem B (fun i j => ?_) hx hy
    rw [← latCheck_iff B D hBD hDB]
    rw [List.all_eq_true] at hmul
    have := hmul i (List.mem_finRange i)
    rw [List.all_eq_true] at this
    exact this j (List.mem_finRange j)

/-- A maximal order: an order not properly contained in another order. -/
def IsMaximalOrder (L : AddSubgroup (Cl m g)) : Prop :=
  IsOrder L ∧ ∀ L', IsOrder L' → L ≤ L' → L' = L

/-- The regular-trace discriminant `det (trd(b_i b_j))` of a basis matrix. -/
def disc {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ m)) ℚ) : ℚ :=
  (Matrix.of fun i j => Cl.regTrace ((Cl.mk (B i) : Cl m g) * Cl.mk (B j))).det

/-- Units of an order. -/
def units (L : AddSubgroup (Cl m g)) : Set (Cl m g) :=
  {x | x ∈ L ∧ ∃ y ∈ L, x * y = 1 ∧ y * x = 1}

/-- **Clifford units** of an order (the paper's `𝒪^× = U(𝒪) ∩ Clf^×`,
`defn:CliffordGroup`): ring units `x` of `L` with `x x̄` a rational scalar and
`x V x* ⊆ V`. In signatures where `Clf ⊗ ℝ` is not a division algebra (for
example `(-1,-1,-1,-1)`, where `Clf ⊗ ℝ ≅ M₂(ℍ)`) this is a proper subset of
`units L`, which is then infinite. -/
def cliffordUnits (L : AddSubgroup (Cl m g)) : Set (Cl m g) :=
  {x | x ∈ units L ∧ (∃ q : ℚ, x * Cl.conj x = q • (1 : Cl m g)) ∧
    ∀ v : Cl m g, Cl.IsVec v → Cl.IsVec (x * v * Cl.rev x)}

end Lattice

/-! ### `2 × 2` matrices over the model -/

/-- A `2 × 2` matrix `[[a, b], [c, d]]` over the concrete algebra. -/
structure M2 (m : ℕ) (g : Fin m → ℤ) where
  a : Cl m g
  b : Cl m g
  c : Cl m g
  d : Cl m g

namespace M2

variable {m : ℕ} {g : Fin m → ℤ}

/-- Entrywise equality test. -/
def beq (x y : M2 m g) : Bool :=
  Cl.beq x.a y.a && Cl.beq x.b y.b && Cl.beq x.c y.c && Cl.beq x.d y.d

theorem beq_iff (x y : M2 m g) : beq x y = true ↔ x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp [beq, Cl.beq_iff, and_assoc]

instance : DecidableEq (M2 m g) := fun x y => decidable_of_iff _ (beq_iff x y)

instance : Mul (M2 m g) :=
  ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
    x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩

instance : One (M2 m g) := ⟨⟨1, 0, 0, 1⟩⟩

instance : Neg (M2 m g) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

/-- `x^k` by repeated multiplication. -/
def pow (x : M2 m g) : ℕ → M2 m g
  | 0 => 1
  | k + 1 => pow x k * x

/-- Product of a list of matrices. -/
def prod (l : List (M2 m g)) : M2 m g := l.foldl (· * ·) 1

/-- `x = ± I`, i.e. `x` is trivial in `PSL₂`. -/
def IsPMOne (x : M2 m g) : Prop := x = 1 ∨ x = -1

instance (x : M2 m g) : Decidable (IsPMOne x) := by unfold IsPMOne; infer_instance

/-- Pseudo-determinant `a d* - b c*`. -/
def pdet (x : M2 m g) : Cl m g := x.a * Cl.rev x.d - x.b * Cl.rev x.c

/-- `S = [[0, 1], [-1, 0]]`. -/
def S : M2 m g := ⟨0, 1, -1, 0⟩

/-- `τ_v = [[1, v], [0, 1]]`. -/
def tau (v : Cl m g) : M2 m g := ⟨1, v, 0, 1⟩

/-- `π_u = diag(u, u')`. For a Clifford unit with `u ū = 1` this is the
paper's `diag(u, (u*)⁻¹)`, since then `(u*)⁻¹ = u'`. -/
def piU (u : Cl m g) : M2 m g := ⟨u, 0, 0, Cl.par u⟩

end M2

end CliffCases
