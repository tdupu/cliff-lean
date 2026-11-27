import CliffAuto.CasesSmall.CliffordSL2

/-!
# The case `(-1,-3/ℚ)` (`cliff-revised.tex` §`S:quat13`, l. 6317–6477)

## AI statement

Written by an AI agent (Claude, Anthropic) working for Taylor Dupuy, in an
automated formalization workflow. Not reviewed by a human. The kernel checks
the proofs; the fidelity of the statements to the manuscript has to be
checked by a human.

## Model

The manuscript's algebra `(-1,-3/ℚ) = ℚ[i, √3 j] ⊂ ℍ` is the Clifford algebra
`Clf(ℚ², x² + 3y²)` with `i₁ = i`, `i₂ = √3 j`. Mathlib's convention
`ι(m)^2 = +Q(m)` makes this `CliffordAlgebra (-q)`,
`-q = CliffordAlgebraQuaternion.Q (-1) (-3)`, which Mathlib identifies with
`ℍ[ℚ,-1,0,-3]` (`CliffordAlgebraQuaternion.equiv`). In this model `i = i₁`,
`j = i₂ = √3 j_Ham` (so `j² = -3`) and `k = ij = √3 k_Ham`. Then

* `ζ = (1 + √3 k)/2 = ⟨1/2, 0, 0, 1/2⟩`,
* `J = (i + √3 j)/2 = ⟨0, 1/2, 1/2, 0⟩`.

The order `𝒪(-1,-3)₂` is modelled as the `ℤ`-span of `1, i, J, ζ`
(`InO2`); `Vec(𝒪) = span(1, i, J)` (referee S12-07).
-/

namespace CasesSmall.Quat13

open scoped Quaternion
open Matrix

/-- The quaternion model `ℍ[ℚ,-1,0,-3]` of `(-1,-3/ℚ) = Clf(ℚ², x²+3y²)`
(Mathlib `CliffordAlgebra (-q)`). -/
abbrev H := ℍ[ℚ,-1,0,-3]

/-- `i = i₁`. -/
def qi : H := ⟨0, 1, 0, 0⟩
/-- `ζ = (1 + √3 k)/2` (manuscript l. 6331). -/
def ζ : H := ⟨1/2, 0, 0, 1/2⟩
/-- `J = (i + √3 j)/2` (manuscript l. 6331). -/
def J : H := ⟨0, 1/2, 1/2, 0⟩

/-- Membership in `𝒪 = 𝒪(-1,-3)₂ = ℤ + ℤ i + ℤ J + ℤ ζ`. -/
def InO2 (x : H) : Prop :=
  ∃ a b c d : ℤ, x = ⟨a + d/2, b + c/2, c/2, d/2⟩

/-- The reduced norm `x x̄ = re² + imI² + 3 imJ² + 3 imK²` of the model. -/
def nrm (x : H) : ℚ := x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2

theorem nrm_mul (x y : H) : nrm (x * y) = nrm x * nrm y := by
  obtain ⟨⟩ := x; obtain ⟨⟩ := y
  simp only [nrm, QuaternionAlgebra.mk_mul_mk]
  ring

theorem nrm_one : nrm 1 = 1 := by simp [nrm]

/-- In the coordinates `a + b i + c J + d ζ` the reduced norm is
`a² + ad + d² + b² + bc + c²`. -/
theorem nrm_coords (a b c d : ℤ) :
    nrm ⟨(a:ℚ) + d/2, b + c/2, c/2, d/2⟩ = ((a^2 + a*d + d^2 + b^2 + b*c + c^2 : ℤ) : ℚ) := by
  simp only [nrm]; push_cast; ring

/-! ### Elements of the order (manuscript l. 6318–6332) -/

/-- `𝒪₂` is closed under multiplication (so it is an order containing `1`). -/
theorem InO2.mul {x y : H} (hx : InO2 x) (hy : InO2 y) : InO2 (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨a', b', c', d', rfl⟩ := hy
  refine ⟨a*a' - b*b' - b*c' - c*c' - d*d', a*b' + b*a' + b*d' + c*d' - d*c',
    a*c' + c*a' - b*d' + d*b' + d*c', a*d' + d*a' + b*c' - c*b' + d*d', ?_⟩
  ext <;> simp <;> ring

theorem InO2.one : InO2 1 := ⟨1, 0, 0, 0, by ext <;> simp⟩

theorem InO2.add {x y : H} (hx : InO2 x) (hy : InO2 y) : InO2 (x + y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨a', b', c', d', rfl⟩ := hy
  exact ⟨a + a', b + b', c + c', d + d', by ext <;> simp <;> ring⟩

theorem InO2.neg {x : H} (hx : InO2 x) : InO2 (-x) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  exact ⟨-a, -b, -c, -d, by ext <;> simp <;> ring⟩

theorem inO2_qi : InO2 qi := ⟨0, 1, 0, 0, by ext <;> simp [qi]⟩
theorem inO2_ζ : InO2 ζ := ⟨0, 0, 0, 1, by ext <;> simp [ζ]⟩
theorem inO2_J : InO2 J := ⟨0, 0, 1, 0, by ext <;> simp [J]⟩

/-- `ζ⁶ = 1`, `J² = -1` (manuscript l. 6331). -/
theorem ζ_pow_six : ζ ^ 6 = 1 := by
  quat_mat [ζ, quat_one_eq_mk]

theorem J_sq : J ^ 2 = -1 := by
  quat_mat [J, quat_one_eq_mk]

/-- `Jζ = i` and `ζJζJ = -1` (manuscript l. 6376, 6380). -/
theorem J_mul_ζ : J * ζ = qi := by
  simp only [J, ζ, qi, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num

theorem ζJζJ : ζ * J * ζ * J = -1 := by
  simp only [J, ζ, QuaternionAlgebra.mk_mul_mk]; ext <;> norm_num

/-- `J`, `Jζ` and `ζJ` are square roots of `-1` (manuscript l. 6376). -/
theorem sq_roots_of_neg_one :
    J * J = -1 ∧ (J * ζ) * (J * ζ) = -1 ∧ (ζ * J) * (ζ * J) = -1 := by
  simp only [J, ζ, QuaternionAlgebra.mk_mul_mk]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> norm_num

/-- Referee S12-08: `(1+√3 j)/2 - (1+√3 k)/2` squares to `-3/2`, i.e. it is a
root of `x² + 3/2` and so not integral (manuscript l. 6322–6326). -/
theorem diff_roots_sq :
    ((⟨1/2, 0, 1/2, 0⟩ : H) - ⟨1/2, 0, 0, 1/2⟩) ^ 2 = ((-3/2 : ℚ) : H) := by
  rw [QuaternionAlgebra.mk_sub_mk, pow_two, QuaternionAlgebra.mk_mul_mk]
  ext <;> norm_num

/-! ### The unit group (manuscript l. 6372–6381) -/

/-- The twelve Clifford units listed in manuscript l. 6374:
`±1, (±1 ± √3k)/2, (±i ± √3j)/2, ±i`. -/
def unitList : List H :=
  [⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨1/2,0,0,1/2⟩, ⟨1/2,0,0,-1/2⟩, ⟨-1/2,0,0,1/2⟩, ⟨-1/2,0,0,-1/2⟩,
   ⟨0,1,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,1/2,1/2,0⟩, ⟨0,1/2,-1/2,0⟩, ⟨0,-1/2,1/2,0⟩, ⟨0,-1/2,-1/2,0⟩]

theorem norm_eq_one_iff (a b c d : ℤ) :
    a^2 + a*d + d^2 + b^2 + b*c + c^2 = 1 ↔
      (b = 0 ∧ c = 0 ∧ ((a = 1 ∧ d = 0) ∨ (a = -1 ∧ d = 0) ∨ (a = 0 ∧ d = 1) ∨
        (a = 0 ∧ d = -1) ∨ (a = 1 ∧ d = -1) ∨ (a = -1 ∧ d = 1))) ∨
      (a = 0 ∧ d = 0 ∧ ((b = 1 ∧ c = 0) ∨ (b = -1 ∧ c = 0) ∨ (b = 0 ∧ c = 1) ∨
        (b = 0 ∧ c = -1) ∨ (b = 1 ∧ c = -1) ∨ (b = -1 ∧ c = 1))) := by
  constructor
  · intro h
    have ha : a ≤ 1 := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (b + 2*c), sq_nonneg (2*b + c), sq_nonneg (2*a+d), sq_nonneg c, sq_nonneg d]
    have ha' : -1 ≤ a := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (b + 2*c), sq_nonneg (2*b + c), sq_nonneg (2*a+d), sq_nonneg c, sq_nonneg d]
    have hd : d ≤ 1 := by nlinarith [sq_nonneg (2*a + d), sq_nonneg (b + 2*c), sq_nonneg (2*b + c), sq_nonneg (a+2*d), sq_nonneg c, sq_nonneg a]
    have hd' : -1 ≤ d := by nlinarith [sq_nonneg (2*a + d), sq_nonneg (b + 2*c), sq_nonneg (2*b + c), sq_nonneg (a+2*d), sq_nonneg c, sq_nonneg a]
    have hb : b ≤ 1 := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (2*a + d), sq_nonneg (b + 2*c), sq_nonneg (2*b+c), sq_nonneg c, sq_nonneg d]
    have hb' : -1 ≤ b := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (2*a + d), sq_nonneg (b + 2*c), sq_nonneg (2*b+c), sq_nonneg c, sq_nonneg d]
    have hc : c ≤ 1 := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (2*a + d), sq_nonneg (2*b + c), sq_nonneg (b+2*c), sq_nonneg b, sq_nonneg d]
    have hc' : -1 ≤ c := by nlinarith [sq_nonneg (a + 2*d), sq_nonneg (2*a + d), sq_nonneg (2*b + c), sq_nonneg (b+2*c), sq_nonneg b, sq_nonneg d]
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp_all
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

/-- The Clifford unit group of `𝒪₂` is exactly the twelve listed elements
(manuscript l. 6372–6375): an element `x ∈ 𝒪₂` has an inverse in `𝒪₂` iff it
is one of the twelve. -/
theorem units_O2 (x : H) : (InO2 x ∧ ∃ y, InO2 y ∧ x * y = 1) ↔ x ∈ unitList := by
  constructor
  · rintro ⟨⟨a, b, c, d, rfl⟩, y, ⟨a', b', c', d', rfl⟩, hxy⟩
    -- reduced norms multiply to `1`
    have key : ((a^2 + a*d + d^2 + b^2 + b*c + c^2 : ℤ) : ℚ) *
        ((a'^2 + a'*d' + d'^2 + b'^2 + b'*c' + c'^2 : ℤ) : ℚ) = 1 := by
      rw [← nrm_coords, ← nrm_coords, ← nrm_mul, hxy, nrm_one]
    have hpos1 : 0 ≤ a^2 + a*d + d^2 + b^2 + b*c + c^2 := by
      nlinarith [sq_nonneg (2*a + d), sq_nonneg (2*b + c), sq_nonneg c, sq_nonneg d]
    have hpos2 : 0 ≤ a'^2 + a'*d' + d'^2 + b'^2 + b'*c' + c'^2 := by
      nlinarith [sq_nonneg (2*a' + d'), sq_nonneg (2*b' + c'), sq_nonneg c', sq_nonneg d']
    have key' : (a^2 + a*d + d^2 + b^2 + b*c + c^2) *
        (a'^2 + a'*d' + d'^2 + b'^2 + b'*c' + c'^2) = 1 := by exact_mod_cast key
    have hn : a^2 + a*d + d^2 + b^2 + b*c + c^2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one key' with h | h
      · exact h
      · omega
    rw [norm_eq_one_iff] at hn
    rcases hn with (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [unitList, QuaternionAlgebra.mk.injEq]
  · intro hx
    simp only [unitList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1,0,0,0, by ext <;> norm_num⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1,0,0,0, by ext <;> norm_num⟩, ⟨-1,0,0,0⟩, ⟨-1,0,0,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,0,0,1, by ext <;> norm_num⟩, ⟨1/2,0,0,-1/2⟩, ⟨1,0,0,-1, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨1,0,0,-1, by ext <;> norm_num⟩, ⟨1/2,0,0,1/2⟩, ⟨0,0,0,1, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨-1,0,0,1, by ext <;> norm_num⟩, ⟨-1/2,0,0,-1/2⟩, ⟨0,0,0,-1, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,0,0,-1, by ext <;> norm_num⟩, ⟨-1/2,0,0,1/2⟩, ⟨-1,0,0,1, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,1,0,0, by ext <;> norm_num⟩, ⟨0,-1,0,0⟩, ⟨0,-1,0,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,-1,0,0, by ext <;> norm_num⟩, ⟨0,1,0,0⟩, ⟨0,1,0,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,0,1,0, by ext <;> norm_num⟩, ⟨0,-1/2,-1/2,0⟩, ⟨0,0,-1,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,1,-1,0, by ext <;> norm_num⟩, ⟨0,-1/2,1/2,0⟩, ⟨0,-1,1,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,-1,1,0, by ext <;> norm_num⟩, ⟨0,1/2,-1/2,0⟩, ⟨0,1,-1,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩
    · exact ⟨⟨0,0,-1,0, by ext <;> norm_num⟩, ⟨0,1/2,1/2,0⟩, ⟨0,0,1,0, by ext <;> norm_num⟩,
        by ext <;> norm_num⟩

/-- `𝒪^× = ⟨ζ, J⟩` (manuscript l. 6374): every listed unit is `ζ^m J^e` with
`m < 6`, `e < 2`, and all twelve such words are listed. -/
theorem unitList_eq_words :
    unitList = [ζ^0 * J^0, ζ^3 * J^0, ζ^1 * J^0, ζ^5 * J^0, ζ^2 * J^0, ζ^4 * J^0,
      ζ^5 * J^1, ζ^2 * J^1, ζ^0 * J^1, ζ^4 * J^1, ζ^1 * J^1, ζ^3 * J^1] := by
  quat_mat [unitList, ζ, J, quat_one_eq_mk]

/-- Referee S12-03 (repairs manuscript l. 6376): the orders of the twelve units,
in the order of `unitList`. There are `1, 1, 2, 6, 2` units of orders
`1, 2, 3, 4, 6` (the manuscript says `1, 1, 4, 4, 2`). -/
theorem unitList_orders :
    unitList.map orderOf = [1, 2, 6, 6, 3, 3, 4, 4, 4, 4, 4, 4] := by
  simp only [unitList, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · quat_mat [quat_one_eq_mk]
    · intro m hm hm0
      interval_cases m <;> quat_mat [quat_one_eq_mk]

/-! ### Generators (manuscript l. 6414–6431) -/

/-- `S = [[0,-1],[1,0]]` (manuscript l. 6419). -/
def S : Matrix (Fin 2) (Fin 2) H := !![0, -1; 1, 0]
/-- `τ_J = [[1,J],[0,1]]`. -/
def τJ : Matrix (Fin 2) (Fin 2) H := !![1, J; 0, 1]
/-- `τ_i = [[1,i],[0,1]]`. -/
def τi : Matrix (Fin 2) (Fin 2) H := !![1, qi; 0, 1]
/-- `τ_1 = [[1,1],[0,1]]`. -/
def τ1 : Matrix (Fin 2) (Fin 2) H := !![1, 1; 0, 1]
/-- `π_ζ = diag(ζ, ζ)` (manuscript l. 6427). -/
def πζ : Matrix (Fin 2) (Fin 2) H := !![ζ, 0; 0, ζ]
/-- `π_J = diag(J, -J)` (manuscript l. 6429). -/
def πJ : Matrix (Fin 2) (Fin 2) H := !![J, 0; 0, -J]

/-- The six generators satisfy the Clifford-algebraic `SL₂` conditions
`Δ = 1`, `a^*c, b^*d ∈ V` (manuscript l. 6418–6431 with eqn:clifford-algebraic). -/
theorem generators_mem_SL2 :
    IsCliffordSL2 S ∧ IsCliffordSL2 τJ ∧ IsCliffordSL2 τi ∧ IsCliffordSL2 τ1 ∧
      IsCliffordSL2 πζ ∧ IsCliffordSL2 πJ := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    quat_mat [S, τJ, τi, τ1, πζ, πJ, J, ζ, qi]

/-- All entries of the generators lie in `𝒪₂`. -/
theorem generators_integral :
    (∀ i j, InO2 (S i j)) ∧ (∀ i j, InO2 (τJ i j)) ∧ (∀ i j, InO2 (τi i j)) ∧
      (∀ i j, InO2 (τ1 i j)) ∧ (∀ i j, InO2 (πζ i j)) ∧ (∀ i j, InO2 (πJ i j)) := by
  have h0 : InO2 0 := ⟨0, 0, 0, 0, by ext <;> simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [S, τJ, τi, τ1, πζ, πJ, h0, InO2.one, InO2.one.neg, inO2_J, inO2_J.neg, inO2_ζ, inO2_qi]

/-! ### Relations (manuscript l. 6448–6470, referee S12-05, S12-06) -/

/-- The wall generators `b = π_J π_ζ`, `c = π_ζ π_J`, `d = τ_J π_J`
(referee S12-06 naming; manuscript l. 6449). -/
def gb : Matrix (Fin 2) (Fin 2) H := πJ * πζ
/-- `c = π_ζ π_J`. -/
def gc : Matrix (Fin 2) (Fin 2) H := πζ * πJ
/-- `d = τ_J π_J`. -/
def gd : Matrix (Fin 2) (Fin 2) H := τJ * πJ

/-- Referee S12-05 (repairs the typo `τ_j → τ_J` at manuscript l. 6460):
`τ_i = (τ_J π_J)(π_ζ π_J)(τ_J π_J)(π_J π_ζ)` in `PSL₂`. -/
theorem τi_word : PSLEq τi (gd * gc * gd * gb) := by
  quat_mat [gb, gc, gd, τi, τJ, πJ, πζ, J, ζ, qi, quat_one_eq_mk, quat_zero_eq_mk]

/-- Manuscript l. 6466–6470: the products `τ_1 b`, `τ_1 c`, `τ_1 d`, `b S`,
`c S` have order dividing `2` in `PSL₂`. -/
theorem rel_order_two :
    PSLEq ((τ1 * gb) ^ 2) 1 ∧ PSLEq ((τ1 * gc) ^ 2) 1 ∧ PSLEq ((τ1 * gd) ^ 2) 1 ∧
      PSLEq ((gb * S) ^ 2) 1 ∧ PSLEq ((gc * S) ^ 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> quat_mat [gb, gc, gd, τ1, τJ, πJ, πζ, S, J, ζ, quat_one_eq_mk, quat_zero_eq_mk]

/-- Manuscript l. 6469–6471: products of two of `b, c, d` have order dividing
`3`, and `(τ_1 S)^3 = (τ_J π_J S)^3 = 1`, all in `PSL₂`. -/
theorem rel_order_three :
    PSLEq ((gb * gc) ^ 3) 1 ∧ PSLEq ((gb * gd) ^ 3) 1 ∧ PSLEq ((gc * gd) ^ 3) 1 ∧
      PSLEq ((τ1 * S) ^ 3) 1 ∧ PSLEq ((gd * S) ^ 3) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> quat_mat [gb, gc, gd, τ1, τJ, πJ, πζ, S, J, ζ, quat_one_eq_mk, quat_zero_eq_mk]

/-- Referee S12-06: the involution (switch) relations `b² = c² = d² = S² = 1`
in `PSL₂`, missing from the manuscript's list (l. 6463–6470). -/
theorem rel_involutions :
    PSLEq (gb ^ 2) 1 ∧ PSLEq (gc ^ 2) 1 ∧ PSLEq (gd ^ 2) 1 ∧ PSLEq (S ^ 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> quat_mat [gb, gc, gd, τJ, πJ, πζ, S, J, ζ, quat_one_eq_mk, quat_zero_eq_mk]

/-- Referee coverage (S12-06): `τ_J = d c b c` and `π_J = c b c` in `PSL₂`. -/
theorem τJ_word : PSLEq τJ (gd * gc * gb * gc) ∧ PSLEq πJ (gc * gb * gc) := by
  refine ⟨?_, ?_⟩ <;> quat_mat [gb, gc, gd, τJ, πJ, πζ, J, ζ, quat_one_eq_mk, quat_zero_eq_mk]

/-- Manuscript l. 6455 (verified by the referee, S12-05):
`⟨π_ζ, π_J⟩ = ⟨π_ζ π_J, π_J π_ζ⟩`. With `π_J = c b c` (`τJ_word`) this is
witnessed by `π_ζ = b c` in `PSL₂`. -/
theorem πζ_word : PSLEq πζ (gb * gc) := by
  quat_mat [gb, gc, πJ, πζ, J, ζ]

/-- The translations commute (`τ_1, τ_i, τ_J`), as checked by the referee. -/
theorem translations_commute :
    τ1 * τi = τi * τ1 ∧ τ1 * τJ = τJ * τ1 ∧ τi * τJ = τJ * τi := by
  refine ⟨?_, ?_, ?_⟩ <;> quat_mat [τ1, τi, τJ, J, qi, quat_one_eq_mk, quat_zero_eq_mk]

end CasesSmall.Quat13
