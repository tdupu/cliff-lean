import CliffAuto.CasesLarge.C111Domain
import CliffAuto.Domains.FundamentalDomain

/-!
# Stage 1 (work in progress)
-/

open Matrix

noncomputable section

namespace CliffAuto.CasesO4.O4F

open CliffCases CliffCases.C111

/-- `V₄ ⊗ ℝ`, with coordinates `(a, b, c, d) = (x 0, x 1, x 2, x 3)` on `1, i₁, i₂, i₃`. -/
abbrev V := Fin 4 → ℝ

/-- Real `4 × 4` matrices, acting on `V` by `mulVec`. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-! ### The lattice `Vec(𝒪₄)` -/

/-- `Vec(𝒪₄) = ℤ⁴ ∪ (ℤ⁴ + (½,½,½,½))`, as the points `k/2` with `k ∈ ℤ⁴` of constant parity. -/
def Λ : AddSubgroup V where
  carrier := {x | ∃ k : Fin 4 → ℤ, (∀ i, Even (k i - k 0)) ∧ ∀ i, x i = (k i : ℝ) / 2}
  zero_mem' := ⟨0, fun i => by simp, fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk, hx⟩ ⟨l, hl, hy⟩
    refine ⟨k + l, fun i => ?_, fun i => ?_⟩
    · have := (hk i).add (hl i)
      simp only [Pi.add_apply]
      convert this using 1; ring
    · simp only [Pi.add_apply, hx, hy]; push_cast; ring
  neg_mem' := by
    rintro x ⟨k, hk, hx⟩
    refine ⟨-k, fun i => ?_, fun i => ?_⟩
    · have := (hk i).neg
      simp only [Pi.neg_apply]
      convert this using 1; ring
    · simp only [Pi.neg_apply, hx]; push_cast; ring

theorem mem_Λ {x : V} : x ∈ Λ ↔ ∃ k : Fin 4 → ℤ, (∀ i, Even (k i - k 0)) ∧ ∀ i, x i = (k i : ℝ) / 2 :=
  Iff.rfl


theorem den_one_iff (q : ℚ) : q.den = 1 ↔ ∃ n : ℤ, q = n :=
  ⟨fun h => ⟨q.num, (Rat.den_eq_one_iff q).1 h |>.symm⟩, by rintro ⟨n, rfl⟩; rfl⟩

theorem inVecO4_coords (v : Fin 4 → ℚ) : InVecO4 v ↔
    (∃ n : ℤ, 4 * v 0 = n) ∧ (∃ n : ℤ, -(2 * v 0) + 2 * v 1 = n) ∧
    (∃ n : ℤ, -(2 * v 0) + 2 * v 2 = n) ∧ (∃ n : ℤ, -(2 * v 0) = n) ∧
    (∃ n : ℤ, -(2 * v 0) + 2 * v 3 = n) ∧ (∃ n : ℤ, -v 2 - v 3 = n) ∧
    (∃ n : ℤ, 2 * v 0 - v 1 - v 3 = n) ∧ (∃ n : ℤ, -v 0 - v 3 = n) := by
  rw [InVecO4, mem_O4_iff, latCheck, List.all_eq_true]
  simp only [List.mem_finRange, decide_eq_true_eq, true_implies, den_one_iff]
  change (∀ x : Fin 8, _) ↔ _
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [vecMul, dotProduct, Fin.sum_univ_eight, O4D, Cl.coords, Cl.mk]
  ring_nf

theorem inVecO4_iff (v : Fin 4 → ℚ) : InVecO4 v ↔
    ∃ k : Fin 4 → ℤ, (∀ i, Even (k i - k 0)) ∧ ∀ i, v i = (k i : ℚ) / 2 := by
  rw [inVecO4_coords]
  constructor
  · rintro ⟨-, -, -, ⟨N3, h3⟩, -, ⟨N5, h5⟩, ⟨N6, h6⟩, ⟨N7, h7⟩⟩
    refine ⟨![-N3, -3 * N3 + 2 * N7 - 2 * N6, -2 * N5 + 2 * N7 - N3, -2 * N7 + N3], ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨-N3 + N7 - N6, by simp; ring⟩
      · exact ⟨-N5 + N7, by simp; ring⟩
      · exact ⟨-N7 + N3, by simp; ring⟩
    · intro i; fin_cases i <;> simp <;> linarith
  · rintro ⟨k, hk, hv⟩
    obtain ⟨r1, h1⟩ := hk 1
    obtain ⟨r2, h2⟩ := hk 2
    obtain ⟨r3, h3⟩ := hk 3
    have e1 : (k 1 : ℚ) = k 0 + 2 * r1 := by rw [show k 1 = k 0 + (r1 + r1) by omega]; push_cast; ring
    have e2 : (k 2 : ℚ) = k 0 + 2 * r2 := by rw [show k 2 = k 0 + (r2 + r2) by omega]; push_cast; ring
    have e3 : (k 3 : ℚ) = k 0 + 2 * r3 := by rw [show k 3 = k 0 + (r3 + r3) by omega]; push_cast; ring
    rw [hv 0, hv 1, hv 2, hv 3, e1, e2, e3]
    refine ⟨⟨2 * k 0, by push_cast; ring⟩, ⟨2 * r1, by push_cast; ring⟩, ⟨2 * r2, by push_cast; ring⟩,
      ⟨-k 0, by push_cast; ring⟩, ⟨2 * r3, by push_cast; ring⟩, ⟨-k 0 - r2 - r3, by push_cast; ring⟩,
      ⟨-r1 - r3, by push_cast; ring⟩, ⟨-k 0 - r3, by push_cast; ring⟩⟩

theorem mem_Λ_iff_vec (x : V) : x ∈ Λ ↔ ∃ v : Fin 4 → ℚ, InVecO4 v ∧ ∀ i, x i = v i := by
  constructor
  · rintro ⟨k, hk, hx⟩
    refine ⟨fun i => (k i : ℚ) / 2, (inVecO4_iff _).2 ⟨k, hk, fun i => rfl⟩, fun i => ?_⟩
    rw [hx]; push_cast; ring
  · rintro ⟨v, hv, hx⟩
    obtain ⟨k, hk, hv'⟩ := (inVecO4_iff v).1 hv
    exact ⟨k, hk, fun i => by rw [hx, hv']; push_cast; ring⟩

/-- The point `k/2`. -/
def half (k : Fin 4 → ℤ) : V := fun i => (k i : ℝ) / 2

theorem half_mem (k : Fin 4 → ℤ) (hk : ∀ i, Even (k i - k 0)) : half k ∈ Λ := ⟨k, hk, fun _ => rfl⟩

/-- The coordinate vector `e_i`. -/
def ev (i : Fin 4) : V := Pi.single i 1

/-- `(½, ½, ½, ½)`. -/
def hv : V := fun _ => 1 / 2

theorem ev_mem (i : Fin 4) : ev i ∈ Λ := by
  refine ⟨fun j => if j = i then 2 else 0, fun j => ?_, fun j => ?_⟩
  · by_cases h1 : j = i <;> by_cases h2 : (0 : Fin 4) = i <;> simp [h1, h2]
  · by_cases h : j = i
    · subst h; simp [ev]
    · simp [ev, h]

theorem hv_mem : hv ∈ Λ := ⟨fun _ => 1, fun _ => by simp, fun _ => by simp [hv]⟩

/-- A matrix maps `Λ` into itself as soon as it maps `e₀, …, e₃` and `(½,½,½,½)` into `Λ`. -/
theorem mapsTo_Λ {A : M4} (he : ∀ i, A *ᵥ ev i ∈ Λ) (hh : A *ᵥ hv ∈ Λ) {x : V} (hx : x ∈ Λ) :
    A *ᵥ x ∈ Λ := by
  obtain ⟨k, hk, hx⟩ := hx
  choose r hr using hk
  have hx' : x = ((r 0 : ℤ) : ℝ) • ev 0 + ((r 1 : ℤ) : ℝ) • ev 1 + ((r 2 : ℤ) : ℝ) • ev 2 +
      ((r 3 : ℤ) : ℝ) • ev 3 + ((k 0 : ℤ) : ℝ) • hv := by
    have hr' : ∀ i, (k i : ℝ) = k 0 + 2 * r i := fun i => by
      have := hr i; rw [show k i = k 0 + 2 * r i by omega]; push_cast; ring
    have h0 : (r 0 : ℝ) = 0 := by have := hr' 0; linarith
    funext j
    fin_cases j <;> simp [ev, hv, hx] <;>
      linarith [hr' 0, hr' 1, hr' 2, hr' 3]
  rw [hx']
  simp only [mulVec_add, mulVec_smul]
  refine Λ.add_mem (Λ.add_mem (Λ.add_mem (Λ.add_mem ?_ ?_) ?_) ?_) ?_ <;>
    rw [Int.cast_smul_eq_zsmul]
  exacts [Λ.zsmul_mem (he 0) _, Λ.zsmul_mem (he 1) _, Λ.zsmul_mem (he 2) _,
    Λ.zsmul_mem (he 3) _, Λ.zsmul_mem hh _]

/-! ### Lattice automorphisms -/

/-- `A` is orthogonal and `A(Λ) = Λ`. -/
def IsAut (A : M4) : Prop := Aᵀ * A = 1 ∧ ∀ x, x ∈ Λ ↔ A *ᵥ x ∈ Λ

theorem IsAut.mul_tr {A : M4} (h : IsAut A) : A * Aᵀ = 1 := mul_eq_one_comm.1 h.1

theorem IsAut.dot {A : M4} (h : IsAut A) (x y : V) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h.1, one_mulVec]

theorem IsAut.tr {A : M4} (h : IsAut A) : IsAut Aᵀ := by
  refine ⟨by rw [transpose_transpose]; exact h.mul_tr, fun x => ?_⟩
  rw [h.2 (Aᵀ *ᵥ x), mulVec_mulVec, h.mul_tr, one_mulVec]

theorem isAut_one : IsAut 1 := ⟨by simp, fun x => by simp⟩

theorem IsAut.mul {A B : M4} (hA : IsAut A) (hB : IsAut B) : IsAut (A * B) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA.1, Matrix.one_mul, hB.1]
  · rw [← mulVec_mulVec, hB.2, hA.2]

/-- The automorphism group `Aut(Vec(𝒪₄)) ∩ O(4)` (a submonoid of `M₄(ℝ)`, in fact a group). -/
def Aut : Submonoid M4 where
  carrier := {A | IsAut A}
  one_mem' := isAut_one
  mul_mem' := fun ha hb => ha.mul hb

theorem mem_Aut {A : M4} : A ∈ Aut ↔ IsAut A := Iff.rfl

/-! ### Integer certificates for automorphisms -/

/-- The real matrix `P/2`. -/
def toR (P : Fin 4 → Fin 4 → ℤ) : M4 := Matrix.of fun r c => (P r c : ℝ) / 2

/-- `f 0 + f 1 + f 2 + f 3`. -/
def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

/-- All entries of `k` have the same parity. -/
def SameParity (k : Fin 4 → ℤ) : Prop := ∀ i, (k i - k 0) % 2 = 0

instance (k : Fin 4 → ℤ) : Decidable (SameParity k) := by unfold SameParity; infer_instance

theorem SameParity.even {k : Fin 4 → ℤ} (h : SameParity k) (i : Fin 4) : Even (k i - k 0) :=
  Int.even_iff.2 (h i)

/-- The conditions under which `P/2` maps `Λ` into itself: its columns, and half the sum of its
columns, lie in `2Λ`. -/
def MapsOK (P : Fin 4 → Fin 4 → ℤ) : Prop :=
  (∀ c, SameParity (fun r => P r c)) ∧ (∀ r, 2 * (sum4 (P r) / 2) = sum4 (P r)) ∧
    SameParity (fun r => sum4 (P r) / 2)

instance (P : Fin 4 → Fin 4 → ℤ) : Decidable (MapsOK P) := by unfold MapsOK; infer_instance

theorem mapsTo_of {P : Fin 4 → Fin 4 → ℤ} (h : MapsOK P) {x : V} (hx : x ∈ Λ) :
    toR P *ᵥ x ∈ Λ := by
  obtain ⟨hc, hs, hp⟩ := h
  refine mapsTo_Λ (fun i => ?_) ?_ hx
  · refine ⟨fun r => P r i, (hc i).even, fun r => ?_⟩
    simp [toR, ev, mulVec, dotProduct, Pi.single_apply]
  · refine ⟨fun r => sum4 (P r) / 2, hp.even, fun r => ?_⟩
    have e : ((sum4 (P r) / 2 : ℤ) : ℝ) = (sum4 (P r) : ℝ) / 2 := by
      have := hs r
      have h' : (2 : ℝ) * ((sum4 (P r) / 2 : ℤ) : ℝ) = sum4 (P r) := by exact_mod_cast this
      linarith
    rw [e]
    simp [toR, hv, mulVec, dotProduct, Fin.sum_univ_four, sum4]
    ring

/-- Integer certificate that `P/2` is an automorphism: `PᵀP = 4`, and `P`, `Pᵀ` satisfy
`MapsOK`. -/
def AutOK (P : Fin 4 → Fin 4 → ℤ) : Prop :=
  (∀ i j, sum4 (fun r => P r i * P r j) = if i = j then 4 else 0) ∧ MapsOK P ∧
    MapsOK (fun r c => P c r)

instance (P : Fin 4 → Fin 4 → ℤ) : Decidable (AutOK P) := by unfold AutOK; infer_instance

/-- `p 0 && p 1 && p 2 && p 3` (fast kernel checks). -/
def all4 (p : Fin 4 → Bool) : Bool := p 0 && p 1 && p 2 && p 3

theorem all4_iff (p : Fin 4 → Bool) : all4 p = true ↔ ∀ i, p i = true := by
  simp only [all4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

/-- Boolean form of `SameParity`. -/
def parB (k : Fin 4 → ℤ) : Bool := all4 fun i => (k i - k 0) % 2 == 0

theorem parB_spec {k : Fin 4 → ℤ} (h : parB k = true) : SameParity k := by
  intro i; have := (all4_iff _).1 h i; simpa using this

/-- Boolean form of `MapsOK`. -/
def mapsB (P : Fin 4 → Fin 4 → ℤ) : Bool :=
  all4 (fun c => parB (fun r => P r c)) && all4 (fun r => 2 * (sum4 (P r) / 2) == sum4 (P r)) &&
    parB (fun r => sum4 (P r) / 2)

theorem mapsB_spec {P : Fin 4 → Fin 4 → ℤ} (h : mapsB P = true) : MapsOK P := by
  simp only [mapsB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun c => parB_spec ((all4_iff _).1 h1 c), fun r => ?_, parB_spec h3⟩
  have := (all4_iff _).1 h2 r; simpa using this

/-- Boolean form of `AutOK`. -/
def autB (P : Fin 4 → Fin 4 → ℤ) : Bool :=
  all4 (fun i => all4 fun j => sum4 (fun r => P r i * P r j) == if i = j then 4 else 0) &&
    mapsB P && mapsB (fun r c => P c r)

theorem autB_spec {P : Fin 4 → Fin 4 → ℤ} (h : autB P = true) : AutOK P := by
  simp only [autB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i j => ?_, mapsB_spec h2, mapsB_spec h3⟩
  have := (all4_iff _).1 ((all4_iff _).1 h1 i) j
  simpa using this

theorem isAut_of {P : Fin 4 → Fin 4 → ℤ} (h : AutOK P) : IsAut (toR P) := by
  obtain ⟨ho, hm, hmt⟩ := h
  have horth : (toR P)ᵀ * toR P = 1 := by
    ext i j
    have := ho i j
    simp only [sum4] at this
    have h' : ((P 0 i * P 0 j + P 1 i * P 1 j + P 2 i * P 2 j + P 3 i * P 3 j : ℤ) : ℝ) =
        ((if i = j then 4 else 0 : ℤ) : ℝ) := by rw [this]
    push_cast at h'
    simp only [toR, mul_apply, transpose_apply, of_apply, Fin.sum_univ_four, one_apply]
    split_ifs at h' ⊢ <;> linarith
  refine ⟨horth, fun x => ⟨fun hx => mapsTo_of hm hx, fun hx => ?_⟩⟩
  have ht : (toR P)ᵀ = toR (fun r c => P c r) := by ext i j; simp [toR]
  have := mapsTo_of hmt hx
  rwa [← ht, mulVec_mulVec, horth, one_mulVec] at this

/-! ### The short vectors -/

/-- The `24` vectors of `Λ` of norm `1` (the `D₄` roots `±eᵢ`, `(±½,±½,±½,±½)`), doubled. -/
def S2 : Fin 24 → Fin 4 → ℤ :=
  ![![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
    ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
    ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]

theorem short_aux : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ c ∈ Finset.Icc (-2 : ℤ) 2, ∀ d ∈ Finset.Icc (-2 : ℤ) 2,
    (b - a) % 2 = 0 → (c - a) % 2 = 0 → (d - a) % 2 = 0 → a * a + b * b + c * c + d * d = 4 →
    ∃ j : Fin 24, S2 j = ![a, b, c, d] := by
  decide

theorem dot_self_half (k : Fin 4 → ℤ) :
    half k ⬝ᵥ half k = ((k 0 * k 0 + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 : ℤ) : ℝ) / 4 := by
  simp [dotProduct, Fin.sum_univ_four, half]; ring

/-- The vectors of `Λ` of norm `1` are the `24` short vectors. -/
theorem short {x : V} (hx : x ∈ Λ) (h1 : x ⬝ᵥ x = 1) : ∃ j, x = half (S2 j) := by
  obtain ⟨k, hk, hx⟩ := hx
  have hxk : x = half k := funext hx
  subst hxk
  have hsum : k 0 * k 0 + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 = 4 := by
    rw [dot_self_half] at h1
    have : ((k 0 * k 0 + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 : ℤ) : ℝ) = 4 := by linarith
    exact_mod_cast this
  have hb : ∀ i, k i ∈ Finset.Icc (-2 : ℤ) 2 := fun i => by
    rw [Finset.mem_Icc]
    have h0 := mul_self_nonneg (k 0); have h1 := mul_self_nonneg (k 1)
    have h2 := mul_self_nonneg (k 2); have h3 := mul_self_nonneg (k 3)
    fin_cases i <;> constructor <;> simp <;> nlinarith
  have hp : ∀ i, (k i - k 0) % 2 = 0 := fun i => Int.even_iff.1 (hk i)
  obtain ⟨j, hj⟩ := short_aux _ (hb 0) _ (hb 1) _ (hb 2) _ (hb 3) (hp 1) (hp 2) (hp 3) hsum
  refine ⟨j, funext fun i => ?_⟩
  rw [hj]; fin_cases i <;> rfl

/-! ### Chambers: uniqueness -/

/-- `y` lies in the closed Weyl chamber `{0 ≤ d ≤ c ≤ b, b + c + d ≤ a}`. -/
def IsDom (y : V) : Prop := 0 ≤ y 3 ∧ y 3 ≤ y 2 ∧ y 2 ≤ y 1 ∧ y 1 + y 2 + y 3 ≤ y 0

/-- `y` lies in the open Weyl chamber. -/
def IsDomS (y : V) : Prop := 0 < y 3 ∧ y 3 < y 2 ∧ y 2 < y 1 ∧ y 1 + y 2 + y 3 < y 0

theorem weak (k : Fin 4) {z : V} (hz : IsDom z) (j : Fin 24)
    (hj : (0 < k → S2 j 0 = 0) ∧ (1 < k → S2 j 1 = 0) ∧ (2 < k → S2 j 2 = 0)) :
    ∑ r, (S2 j r : ℝ) * z r ≤ 2 * z k := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  fin_cases k <;> fin_cases j <;> simp [S2, Fin.sum_univ_four] at hj ⊢ <;> linarith

theorem strict (k : Fin 4) {y : V} (hy : IsDomS y) (j : Fin 24)
    (hj : (0 < k → S2 j 0 = 0) ∧ (1 < k → S2 j 1 = 0) ∧ (2 < k → S2 j 2 = 0))
    (hne : S2 j k ≠ 2) :
    ∑ r, (S2 j r : ℝ) * y r < 2 * y k := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  fin_cases k <;> fin_cases j <;> simp [S2, Fin.sum_univ_four] at hj hne ⊢ <;> linarith

theorem unit_vec (f : Fin 4 → ℝ) (k : Fin 4) (hk : f k = 1) (hs : ∑ c, f c * f c = 1) :
    ∀ c, f c = if k = c then 1 else 0 := by
  rw [Fin.sum_univ_four] at hs
  have h0 := mul_self_nonneg (f 0); have h1 := mul_self_nonneg (f 1)
  have h2 := mul_self_nonneg (f 2); have h3 := mul_self_nonneg (f 3)
  intro c
  fin_cases k <;> fin_cases c <;> simp at hk ⊢ <;> rw [hk] at hs <;> nlinarith

theorem step {A : M4} (hA : IsAut A) {y : V} (hy : IsDomS y) (hz : IsDom (A *ᵥ y)) (k : Fin 4)
    (prev : ∀ i, i < k → (∀ c, A i c = if i = c then 1 else 0) ∧
      (∀ r, A r i = if r = i then 1 else 0)) :
    (∀ c, A k c = if k = c then 1 else 0) ∧ (∀ r, A r k = if r = k then 1 else 0) := by
  have hrow : (fun c => A k c) = Aᵀ *ᵥ ev k := by
    funext c; simp [mulVec, dotProduct, ev, Pi.single_apply]
  have hcol : (fun r => A r k) = A *ᵥ ev k := by
    funext r; simp [mulVec, dotProduct, ev, Pi.single_apply]
  have hev : ev k ⬝ᵥ ev k = 1 := by simp [ev, dotProduct, Pi.single_apply]
  have hrn : (fun c => A k c) ⬝ᵥ (fun c => A k c) = 1 := by rw [hrow, hA.tr.dot, hev]
  have hcn : (fun r => A r k) ⬝ᵥ (fun r => A r k) = 1 := by rw [hcol, hA.dot, hev]
  obtain ⟨jr, hjr⟩ := short (by rw [hrow]; exact (hA.tr.2 _).1 (ev_mem k)) hrn
  obtain ⟨jc, hjc⟩ := short (by rw [hcol]; exact (hA.2 _).1 (ev_mem k)) hcn
  have er : ∀ c, A k c = (S2 jr c : ℝ) / 2 := fun c => congrFun hjr c
  have ec : ∀ r, A r k = (S2 jc r : ℝ) / 2 := fun r => congrFun hjc r
  -- the two relations
  have r1 : (A *ᵥ y) k = ∑ c, A k c * y c := rfl
  have r2 : y k = ∑ r, A r k * (A *ᵥ y) r := by
    have : Aᵀ *ᵥ (A *ᵥ y) = y := by rw [mulVec_mulVec, hA.1, one_mulVec]
    conv_lhs => rw [← this]
    rfl
  -- vanishing conditions
  have zr : ∀ i, i < k → S2 jr i = 0 := fun i hi => by
    have h := (prev i hi).2 k
    rw [er] at h; simp only [ne_of_gt hi, ite_false] at h
    exact_mod_cast (by linarith : ((S2 jr i : ℤ) : ℝ) = 0)
  have zc : ∀ i, i < k → S2 jc i = 0 := fun i hi => by
    have h := (prev i hi).1 k
    rw [ec] at h; simp only [ne_of_lt hi, ite_false] at h
    exact_mod_cast (by linarith : ((S2 jc i : ℤ) : ℝ) = 0)
  have hw := weak k hz jc ⟨zc 0, zc 1, zc 2⟩
  have hkk : S2 jr k = 2 := by
    by_contra hne
    have hs := strict k hy jr ⟨zr 0, zr 1, zr 2⟩ hne
    have e1 : ∑ c, (S2 jr c : ℝ) * y c = 2 * (A *ᵥ y) k := by
      rw [r1, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; rw [er]; ring
    have e2 : ∑ r, (S2 jc r : ℝ) * (A *ᵥ y) r = 2 * y k := by
      rw [r2, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; rw [ec]; ring
    linarith
  have h1 : A k k = 1 := by rw [er, hkk]; norm_num
  refine ⟨unit_vec (fun c => A k c) k h1 hrn, fun r => ?_⟩
  have := unit_vec (fun r => A r k) k h1 hcn r
  rw [this]; by_cases h : r = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Simple transitivity on chambers.** An automorphism `A` mapping a point of the open
chamber into the closed chamber is the identity. -/
theorem eq_one_of_dom {A : M4} (hA : IsAut A) {y : V} (hy : IsDomS y) (hz : IsDom (A *ᵥ y)) :
    A = 1 := by
  have s0 := step hA hy hz 0 (fun i hi => absurd hi (Fin.not_lt_zero i))
  have s1 := step hA hy hz 1 (fun i hi => by
    have : i = 0 := by omega
    subst this; exact s0)
  have s2 := step hA hy hz 2 (fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    exacts [s0, s1])
  have s3 := step hA hy hz 3 (fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [s0, s1, s2])
  ext r c
  rw [one_apply]
  fin_cases r
  exacts [s0.1 c, s1.1 c, s2.1 c, s3.1 c]

/-! ### The simple reflections and `W(F₄)` -/

/-- `2 s₁`, `s₁` the reflection in `e₁ - e₂` (`(a,b,c,d) ↦ (a,c,b,d)`). -/
def P1 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]]
/-- `2 s₂`, `s₂` the reflection in `e₂ - e₃` (`(a,b,c,d) ↦ (a,b,d,c)`). -/
def P2 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2], ![0, 0, 2, 0]]
/-- `2 s₃`, `s₃` the reflection in `e₃` (`(a,b,c,d) ↦ (a,b,c,-d)`). -/
def P3 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, -2]]
/-- `2 s₄`, `s₄` the reflection in `½(e₀ - e₁ - e₂ - e₃)`. -/
def P4 : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- The simple reflections of `F₄` for the base `e₁ - e₂, e₂ - e₃, e₃, ½(e₀ - e₁ - e₂ - e₃)`
(the base named in the proof of the lemma, l. 7003). -/
def simpleRefl : Set M4 := {toR P1, toR P2, toR P3, toR P4}

/-- **`W(F₄)`**: the group generated by the simple reflections (a Coxeter group; since the
generators are involutions, the submonoid they generate is a group). -/
def WF4 : Submonoid M4 := Submonoid.closure simpleRefl

theorem simpleRefl_aut : simpleRefl ⊆ Aut := by
  intro A hA
  simp only [simpleRefl, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl | rfl <;> exact isAut_of (by decide)

theorem WF4_le_Aut : WF4 ≤ Aut := Submonoid.closure_le.2 simpleRefl_aut

theorem simpleRefl_symm {A : M4} (hA : A ∈ simpleRefl) : Aᵀ = A := by
  simp only [simpleRefl, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [toR, P1, P2, P3, P4])

theorem WF4_transpose {A : M4} (hA : A ∈ WF4) : Aᵀ ∈ WF4 := by
  induction hA using Submonoid.closure_induction with
  | mem x hx => rw [simpleRefl_symm hx]; exact Submonoid.subset_closure hx
  | one => rw [transpose_one]; exact WF4.one_mem
  | mul x y _ _ hx hy => rw [transpose_mul]; exact WF4.mul_mem hy hx

/-- The finitely many matrices whose columns are short vectors. -/
def colMat (t : Fin 4 → Fin 24) : M4 := Matrix.of fun r c => (S2 (t c) r : ℝ) / 2

theorem col_short {A : M4} (hA : IsAut A) (c : Fin 4) : ∃ j, ∀ r, A r c = (S2 j r : ℝ) / 2 := by
  have hcol : (fun r => A r c) = A *ᵥ ev c := by
    funext r; simp [mulVec, dotProduct, ev, Pi.single_apply]
  have hev : ev c ⬝ᵥ ev c = 1 := by simp [ev, dotProduct, Pi.single_apply]
  obtain ⟨j, hj⟩ := short (x := fun r => A r c) (by rw [hcol]; exact (hA.2 _).1 (ev_mem c))
    (by rw [hcol, hA.dot, hev])
  exact ⟨j, fun r => congrFun hj r⟩

theorem Aut_subset_range : (Aut : Set M4) ⊆ Set.range colMat := by
  intro A hA
  choose t ht using col_short hA
  exact ⟨t, by ext r c; simp [colMat, ht]⟩

theorem Aut_finite : (Aut : Set M4).Finite := (Set.finite_range _).subset Aut_subset_range

theorem WF4_finite : (WF4 : Set M4).Finite := Aut_finite.subset WF4_le_Aut

/-- A strictly dominant vector. -/
def ρ : V := ![10, 3, 2, 1]

theorem isDomS_ρ : IsDomS ρ := by simp [IsDomS, ρ]; norm_num

/-- Every point can be moved into the closed chamber by `W(F₄)`. -/
theorem exists_dom (x : V) : ∃ g ∈ WF4, IsDom (g *ᵥ x) := by
  obtain ⟨g, hg, hmax⟩ := WF4_finite.toFinset.exists_max_image (fun g => (g *ᵥ x) ⬝ᵥ ρ)
    ⟨1, by simp [WF4.one_mem]⟩
  rw [Set.Finite.mem_toFinset] at hg
  have key : ∀ P, toR P ∈ simpleRefl → (toR P *ᵥ (g *ᵥ x)) ⬝ᵥ ρ ≤ (g *ᵥ x) ⬝ᵥ ρ := by
    intro P hP
    have := hmax (toR P * g) (by
      rw [Set.Finite.mem_toFinset]; exact WF4.mul_mem (Submonoid.subset_closure hP) hg)
    rwa [← mulVec_mulVec] at this
  refine ⟨g, hg, ?_⟩
  set y := g *ᵥ x
  have k1 := key P1 (by simp [simpleRefl])
  have k2 := key P2 (by simp [simpleRefl])
  have k3 := key P3 (by simp [simpleRefl])
  have k4 := key P4 (by simp [simpleRefl])
  simp only [toR, P1, P2, P3, P4, ρ, mulVec, dotProduct, Fin.sum_univ_four, of_apply] at k1 k2 k3 k4
  norm_num at k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **`W(F₄) = Aut(Vec(𝒪₄)) ∩ O(4)`** (l. 6909: `Aut(D₄) = Aut(F₄) = W(F₄)`). -/
theorem WF4_eq_Aut : WF4 = Aut := by
  refine le_antisymm WF4_le_Aut fun A hA => ?_
  obtain ⟨g, hg, hd⟩ := exists_dom (A *ᵥ ρ)
  have hgA : IsAut (g * A) := (WF4_le_Aut hg : IsAut g).mul hA
  rw [mulVec_mulVec] at hd
  have h1 := eq_one_of_dom hgA isDomS_ρ hd
  have : A = gᵀ := by
    have hg' : IsAut g := WF4_le_Aut hg
    calc A = (gᵀ * g) * A := by rw [hg'.1, Matrix.one_mul]
      _ = gᵀ * (g * A) := Matrix.mul_assoc _ _ _
      _ = gᵀ := by rw [h1, Matrix.mul_one]
  rw [this]; exact WF4_transpose hg

/-! ### The 24-cell and the Voronoi cell -/

/-- **The 24-cell** `C₂₄ = {x : |x_j| ≤ 1/2, ∑_j ± x_j ≤ 1}` (l. 6969). -/
def C24 : Set V :=
  {x | (∀ j, |x j| ≤ 1 / 2) ∧ ∀ ε : Fin 4 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) → ∑ j, ε j * x j ≤ 1}

/-- The sign vector of `x`. -/
def sgn (x : V) : Fin 4 → ℤ := fun j => if 0 ≤ x j then 1 else -1

theorem sgn_mul (x : V) (j : Fin 4) : (sgn x j : ℝ) * x j = |x j| := by
  unfold sgn; split_ifs with h
  · simp [abs_of_nonneg h]
  · push Not at h; simp [abs_of_neg h]

theorem mem_C24 {x : V} : x ∈ C24 ↔ (∀ j, |x j| ≤ 1 / 2) ∧ ∑ j, |x j| ≤ 1 := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h ε hε => ?_⟩
  · have := h (fun j => (sgn x j : ℝ)) (fun j => by unfold sgn; split_ifs <;> simp)
    simpa only [sgn_mul] using this
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
    rcases hε j with e | e <;> rw [e]
    · simpa using le_abs_self (x j)
    · simpa using neg_le_abs (x j)

/-- The Voronoi cell of `0` in `Λ`. -/
def Vor (x : V) : Prop := ∀ μ ∈ Λ, 2 * (x ⬝ᵥ μ) ≤ μ ⬝ᵥ μ

/-- The strict Voronoi condition. -/
def VorS (x : V) : Prop := ∀ μ ∈ Λ, μ ≠ 0 → 2 * (x ⬝ᵥ μ) < μ ⬝ᵥ μ

theorem even_bound (x : ℝ) (n : ℤ) (hx : |x| ≤ 1 / 2) : x * (2 * n) ≤ n * n := by
  rcases abs_le.1 hx with ⟨h1, h2⟩
  rcases le_or_gt 0 n with hn | hn
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rcases eq_or_lt_of_le hn with h | h
    · rw [← h]; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith

theorem even_bound_strict (x : ℝ) (n : ℤ) (hx : |x| < 1 / 2) (hn : n ≠ 0) :
    x * (2 * n) < n * n := by
  rcases abs_lt.1 hx with ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hn with hn | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith

theorem odd_bound (x : ℝ) (m : ℤ) (hx : |x| ≤ 1 / 2) : x * (2 * m + 1) ≤ |x| + m * (m + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have : x * (2 * m + 1) ≤ |x| * (2 * m + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self x) (by linarith)
    nlinarith [abs_nonneg x]
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have : x * (2 * m + 1) ≤ |x| * (-(2 * m + 1)) := by
      have : x * (2 * m + 1) = (-x) * (-(2 * m + 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (neg_le_abs x) (by linarith)
    nlinarith [abs_nonneg x]

theorem sum4_eq (f : Fin 4 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- Points of `C₂₄` lie in the Voronoi cell. -/
theorem vor_of_C24 {x : V} (hx : x ∈ C24) : Vor x := by
  rw [mem_C24] at hx
  obtain ⟨hb, hs⟩ := hx
  rintro μ ⟨k, hk, hμ⟩
  have hμ' : μ = half k := funext hμ
  subst hμ'
  rw [dot_self_half]
  simp only [dotProduct, half, sum4_eq] at hs ⊢
  obtain ⟨r, hr⟩ := hk 0
  rcases Int.even_or_odd (k 0) with ⟨n0, h0⟩ | ⟨n0, h0⟩
  · -- all even
    have : ∀ j, ∃ n : ℤ, k j = 2 * n := fun j => by
      obtain ⟨r, hr⟩ := hk j; exact ⟨r + n0, by omega⟩
    choose n hn using this
    simp only [hn]; push_cast
    have := even_bound _ (n 0) (hb 0); have := even_bound _ (n 1) (hb 1)
    have := even_bound _ (n 2) (hb 2); have := even_bound _ (n 3) (hb 3)
    nlinarith
  · have : ∀ j, ∃ m : ℤ, k j = 2 * m + 1 := fun j => by
      obtain ⟨r, hr⟩ := hk j; exact ⟨r + n0, by omega⟩
    choose m hm using this
    simp only [hm]; push_cast
    have := odd_bound _ (m 0) (hb 0); have := odd_bound _ (m 1) (hb 1)
    have := odd_bound _ (m 2) (hb 2); have := odd_bound _ (m 3) (hb 3)
    nlinarith

/-- The open 24-cell. -/
def C24o : Set V := {x | (∀ j, |x j| < 1 / 2) ∧ ∑ j, |x j| < 1}

theorem vorS_of_C24o {x : V} (hx : x ∈ C24o) : VorS x := by
  obtain ⟨hb, hs⟩ := hx
  have hb' : ∀ j, |x j| ≤ 1 / 2 := fun j => (hb j).le
  rintro μ ⟨k, hk, hμ⟩ hne
  have hμ' : μ = half k := funext hμ
  subst hμ'
  rw [dot_self_half]
  simp only [dotProduct, half, sum4_eq] at hs ⊢
  rcases Int.even_or_odd (k 0) with ⟨n0, h0⟩ | ⟨n0, h0⟩
  · have : ∀ j, ∃ n : ℤ, k j = 2 * n := fun j => by
      obtain ⟨r, hr⟩ := hk j; exact ⟨r + n0, by omega⟩
    choose n hn using this
    have hnz : ∃ j, n j ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (funext fun j => by simp [half, hn, hc])
    simp only [hn]; push_cast
    have e0 := even_bound _ (n 0) (hb' 0); have e1 := even_bound _ (n 1) (hb' 1)
    have e2 := even_bound _ (n 2) (hb' 2); have e3 := even_bound _ (n 3) (hb' 3)
    obtain ⟨j, hj⟩ := hnz
    have := even_bound_strict _ (n j) (hb j) hj
    fin_cases j <;> simp at this <;> nlinarith
  · have : ∀ j, ∃ m : ℤ, k j = 2 * m + 1 := fun j => by
      obtain ⟨r, hr⟩ := hk j; exact ⟨r + n0, by omega⟩
    choose m hm using this
    simp only [hm]; push_cast
    have := odd_bound _ (m 0) (hb' 0); have := odd_bound _ (m 1) (hb' 1)
    have := odd_bound _ (m 2) (hb' 2); have := odd_bound _ (m 3) (hb' 3)
    nlinarith

/-- The Voronoi cell is contained in `C₂₄`. -/
theorem C24_of_vor {x : V} (hx : Vor x) : x ∈ C24 := by
  rw [mem_C24]
  refine ⟨fun j => abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · have := hx (-ev j) (Λ.neg_mem (ev_mem j))
    simp [ev, dotProduct, Pi.single_apply] at this; linarith
  · have := hx (ev j) (ev_mem j)
    simp [ev, dotProduct, Pi.single_apply] at this; linarith
  · have hm : half (sgn x) ∈ Λ := half_mem _ fun i => by
      unfold sgn; split_ifs <;> simp
    have := hx _ hm
    have e : x ⬝ᵥ half (sgn x) = (∑ j, |x j|) / 2 := by
      simp only [dotProduct, half, ← sgn_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : half (sgn x) ⬝ᵥ half (sgn x) = 1 := by
      rw [dot_self_half]; unfold sgn; split_ifs <;> norm_num
    rw [e, e2] at this; linarith

theorem C24_iff_vor {x : V} : x ∈ C24 ↔ Vor x := ⟨vor_of_C24, C24_of_vor⟩

theorem IsAut.vor {A : M4} (hA : IsAut A) {x : V} (hx : Vor x) : Vor (A *ᵥ x) := by
  intro μ hμ
  have hμ' : Aᵀ *ᵥ μ ∈ Λ := (hA.tr.2 μ).1 hμ
  have e : μ = A *ᵥ (Aᵀ *ᵥ μ) := by rw [mulVec_mulVec, hA.mul_tr, one_mulVec]
  have := hx _ hμ'
  rw [e, hA.dot, hA.dot]; exact this

theorem IsAut.vorS {A : M4} (hA : IsAut A) {x : V} (hx : VorS x) : VorS (A *ᵥ x) := by
  intro μ hμ hne
  have hμ' : Aᵀ *ᵥ μ ∈ Λ := (hA.tr.2 μ).1 hμ
  have e : μ = A *ᵥ (Aᵀ *ᵥ μ) := by rw [mulVec_mulVec, hA.mul_tr, one_mulVec]
  have hne' : Aᵀ *ᵥ μ ≠ 0 := fun h => hne (by rw [e, h, mulVec_zero])
  have := hx _ hμ' hne'
  rw [e, hA.dot, hA.dot]; exact this

theorem IsAut.C24 {A : M4} (hA : IsAut A) {x : V} (hx : x ∈ C24) : A *ᵥ x ∈ C24 :=
  C24_of_vor (hA.vor (vor_of_C24 hx))

/-- Two points of the Voronoi cell, one in its interior, differing by a lattice vector,
coincide. -/
theorem lam_eq_zero {w l : V} (hw : VorS w) (hwl : Vor (w + l)) (hl : l ∈ Λ) : l = 0 := by
  by_contra hne
  have h1 := hwl l hl
  have h2 := hw (-l) (Λ.neg_mem hl) (neg_ne_zero.2 hne)
  simp only [dotProduct_neg, neg_dotProduct, neg_neg, add_dotProduct] at h1 h2
  have : 0 < l ⬝ᵥ l := by
    have := hw l hl hne; have := hw (-l) (Λ.neg_mem hl) (neg_ne_zero.2 hne)
    simp only [dotProduct_neg, neg_dotProduct, neg_neg] at this; linarith
  linarith

/-- Every point is congruent modulo `Λ` to a point of `C₂₄`. -/
theorem exists_C24 (x : V) : ∃ l ∈ Λ, x - l ∈ C24 := by
  set l1 : V := fun i => (round (x i) : ℝ)
  have hl1 : l1 ∈ Λ := ⟨fun i => 2 * round (x i), fun i => ⟨round (x i) - round (x 0), by ring⟩,
    fun i => by simp [l1]⟩
  set y := x - l1
  have hy : ∀ j, |y j| ≤ 1 / 2 := fun j => by simpa [y, l1] using abs_sub_round (x j)
  by_cases hs : ∑ j, |y j| ≤ 1
  · exact ⟨l1, hl1, mem_C24.2 ⟨hy, hs⟩⟩
  · push Not at hs
    have hm : half (sgn y) ∈ Λ := half_mem _ fun i => by unfold sgn; split_ifs <;> simp
    refine ⟨l1 + half (sgn y), Λ.add_mem hl1 hm, mem_C24.2 ⟨fun j => ?_, ?_⟩⟩
    · have : (x - (l1 + half (sgn y))) j = y j - (sgn y j : ℝ) / 2 := by
        simp [y, half]; ring
      rw [this]
      have := hy j
      unfold sgn; split_ifs with h
      · rw [abs_of_nonneg h] at this; rw [abs_le]; push_cast; constructor <;> linarith
      · push Not at h; rw [abs_of_neg h] at this; rw [abs_le]; push_cast; constructor <;> linarith
    · have : ∀ j, |(x - (l1 + half (sgn y))) j| = 1 / 2 - |y j| := fun j => by
        have : (x - (l1 + half (sgn y))) j = y j - (sgn y j : ℝ) / 2 := by
          simp [y, half]; ring
        rw [this]
        have := hy j
        unfold sgn; split_ifs with h
        · rw [abs_of_nonneg h] at this ⊢; push_cast
          rw [abs_of_nonpos (by linarith)]; ring
        · push Not at h; rw [abs_of_neg h] at this ⊢; push_cast
          rw [abs_of_nonneg (by linarith)]; ring
      simp only [this, sum4_eq] at hs ⊢
      linarith

/-! ### The simplex `L` -/

/-- **The locus `L`** (l. 6999): `0 ≤ d ≤ c ≤ b ≤ a ≤ 1/2`, `a ≥ b + c + d`. -/
def Lset : Set V :=
  {x | 0 ≤ x 3 ∧ x 3 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ x 1 + x 2 + x 3 ≤ x 0}

/-- The interior of `L`. -/
def Lstrict : Set V := {x | 0 < x 3 ∧ x 3 < x 2 ∧ x 2 < x 1 ∧ x 1 + x 2 + x 3 < x 0 ∧ x 0 < 1 / 2}

theorem Lset_eq : Lset = C24 ∩ {x | IsDom x} := by
  ext x
  simp only [Lset, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_C24, IsDom, sum4_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have a0 : 0 ≤ x 0 := by linarith
    have a1 : 0 ≤ x 1 := by linarith
    have a2 : 0 ≤ x 2 := by linarith
    refine ⟨⟨fun j => ?_, ?_⟩, h1, h2, h3, h6⟩
    · fin_cases j <;> simp <;> rw [abs_le] <;> constructor <;> linarith
    · rw [abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonneg a2, abs_of_nonneg h1]; linarith
  · rintro ⟨⟨hb, -⟩, h1, h2, h3, h6⟩
    have := (abs_le.1 (hb 0)).2
    refine ⟨h1, h2, h3, by linarith, this, h6⟩

theorem Lset_subset_C24 : Lset ⊆ C24 := fun _ hx => (Lset_eq ▸ hx).1

theorem isDom_of_Lset {x : V} (hx : x ∈ Lset) : IsDom x := (Lset_eq ▸ hx).2

theorem Lstrict_C24o {x : V} (hx : x ∈ Lstrict) : x ∈ C24o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  have a0 : 0 < x 0 := by linarith
  have a1 : 0 < x 1 := by linarith
  have a2 : 0 < x 2 := by linarith
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp <;> rw [abs_lt] <;> constructor <;> linarith
  · rw [sum4_eq, abs_of_pos a0, abs_of_pos a1, abs_of_pos a2, abs_of_pos h1]; linarith

theorem Lstrict_dom {x : V} (hx : x ∈ Lstrict) : IsDomS x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx; exact ⟨h1, h2, h3, h4⟩

theorem isOpen_Lstrict : IsOpen Lstrict := by
  have : Lstrict = {x : V | 0 < x 3} ∩ {x | x 3 < x 2} ∩ {x | x 2 < x 1} ∩
      {x | x 1 + x 2 + x 3 < x 0} ∩ {x | x 0 < 1 / 2} := by
    ext x; simp [Lstrict, and_assoc]
  rw [this]
  refine ((((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter (isOpen_lt ?_ ?_)).inter
    (isOpen_lt ?_ ?_)).inter (isOpen_lt ?_ ?_) <;> fun_prop

theorem isClosed_Lset : IsClosed Lset := by
  have : Lset = {x : V | 0 ≤ x 3} ∩ {x | x 3 ≤ x 2} ∩ {x | x 2 ≤ x 1} ∩ {x | x 1 ≤ x 0} ∩
      {x | x 0 ≤ 1 / 2} ∩ {x | x 1 + x 2 + x 3 ≤ x 0} := by
    ext x; simp [Lset, and_assoc]
  rw [this]
  refine (((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_) <;> fun_prop

/-- A point of `interior S` can be moved a little in any direction inside `S`. -/
theorem exists_add_smul_mem {S : Set V} {p : V} (hp : p ∈ interior S) (e : V) :
    ∃ δ : ℝ, 0 < δ ∧ p + δ • e ∈ S := by
  have hc : Continuous fun s : ℝ => p + s • e := by fun_prop
  have h : ∀ᶠ s in nhds (0 : ℝ), p + s • e ∈ S := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by positivity, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- The closure of a convex-type open set, by moving towards an interior point. -/
theorem closure_eq_of_segment {S T : Set V} (hST : T ⊆ S) (hS : IsClosed S) (c : V)
    (h : ∀ p ∈ S, ∀ s : ℝ, 0 < s → s < 1 → p + s • (c - p) ∈ T) : closure T = S := by
  apply le_antisymm (closure_minimal hST hS)
  intro p hp
  have hc : Continuous fun s : ℝ => p + s • (c - p) := by fun_prop
  have ht : Filter.Tendsto (fun s : ℝ => p + s • (c - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact h p hp s hs.1 hs.2

theorem Lstrict_subset : Lstrict ⊆ Lset := by
  rintro x ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1.le, h2.le, h3.le, by linarith, h5.le, h4.le⟩

theorem interior_Lset : interior Lset = Lstrict := by
  apply le_antisymm
  · intro p hp
    obtain ⟨d1, hd1, h1⟩ := exists_add_smul_mem hp ![0, 0, 0, -1]
    obtain ⟨d2, hd2, h2⟩ := exists_add_smul_mem hp ![0, 0, -1, 1]
    obtain ⟨d3, hd3, h3⟩ := exists_add_smul_mem hp ![0, -1, 1, 0]
    obtain ⟨d4, hd4, h4⟩ := exists_add_smul_mem hp ![-1, 0, 0, 0]
    obtain ⟨d5, hd5, h5⟩ := exists_add_smul_mem hp ![1, 0, 0, 0]
    simp only [Lset, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    simp at h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · exact interior_maximal Lstrict_subset isOpen_Lstrict

theorem closure_Lstrict : closure Lstrict = Lset := by
  refine closure_eq_of_segment Lstrict_subset isClosed_Lset ![2 / 5, 3 / 20, 1 / 10, 1 / 20] ?_
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩ s hs0 hs1
  have hu : 0 < 1 - s := by linarith
  simp only [Lstrict, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hu.le h1]
  · nlinarith [mul_nonneg hu.le (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg hu.le (sub_nonneg.2 h3)]
  · nlinarith [mul_nonneg hu.le (sub_nonneg.2 h6)]
  · nlinarith [mul_nonneg hu.le (sub_nonneg.2 h5)]

/-! ### `L6997-lemma`: `L` is a fundamental domain for `Vec(𝒪₄) ⋊ W(F₄)` -/

/-- The affine group `Vec(𝒪₄) ⋊ W(F₄)`, as pairs `(A, λ)` acting by `x ↦ A x + λ`. -/
def GammaL : Set (M4 × V) := {p | p.1 ∈ WF4 ∧ p.2 ∈ Λ}

/-- The action `x ↦ A x + λ`. -/
def actL (p : M4 × V) (x : V) : V := p.1 *ᵥ x + p.2

/-- The identity of `Vec(𝒪₄) ⋊ W(F₄)`. -/
def IsIdL (p : M4 × V) : Prop := p.1 = 1 ∧ p.2 = 0

/-- Every point is `A y + λ` with `y ∈ L`, `A ∈ W(F₄)`, `λ ∈ Λ`. -/
theorem cover_L (x : V) : ∃ A ∈ WF4, ∃ l ∈ Λ, ∃ y ∈ Lset, A *ᵥ y + l = x := by
  obtain ⟨l, hl, hx⟩ := exists_C24 x
  obtain ⟨g, hg, hd⟩ := exists_dom (x - l)
  have hgA : IsAut g := WF4_le_Aut hg
  refine ⟨gᵀ, WF4_transpose hg, l, hl, g *ᵥ (x - l), ?_, ?_⟩
  · rw [Lset_eq]; exact ⟨hgA.C24 hx, hd⟩
  · rw [mulVec_mulVec, hgA.1, one_mulVec, sub_add_cancel]

/-- Two points of `L`, the first in its interior, congruent under `Vec(𝒪₄) ⋊ W(F₄)`, are
equal, and the element is trivial. -/
theorem disj_L {A : M4} (hA : IsAut A) {l : V} (hl : l ∈ Λ) {y : V} (hy : y ∈ Lstrict)
    (hz : A *ᵥ y + l ∈ Lset) : A = 1 ∧ l = 0 := by
  have hl0 : l = 0 := lam_eq_zero (hA.vorS (vorS_of_C24o (Lstrict_C24o hy)))
    (vor_of_C24 (Lset_subset_C24 hz)) hl
  subst hl0
  rw [add_zero] at hz
  exact ⟨eq_one_of_dom hA (Lstrict_dom hy) (isDom_of_Lset hz), rfl⟩

theorem fd_L : CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain (Set.univ : Set V)
    GammaL actL IsIdL (interior Lset) := by
  rw [interior_Lset]
  refine ⟨isOpen_Lstrict, Set.subset_univ _, fun _ _ _ _ => trivial, fun x _ => ?_, ?_⟩
  · obtain ⟨A, hA, l, hl, y, hy, rfl⟩ := cover_L x
    exact ⟨(A, l), ⟨hA, hl⟩, y, ⟨by rw [closure_Lstrict]; exact hy, trivial⟩, rfl⟩
  · rintro ⟨A, l⟩ ⟨hA, hl⟩ d hd hγ
    exact disj_L (WF4_le_Aut hA) hl hd (Lstrict_subset hγ)

theorem fd_L_C24 : CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain C24
    (WF4 : Set M4) (fun A x => A *ᵥ x) (fun A => A = 1) (interior Lset) := by
  rw [interior_Lset]
  refine ⟨isOpen_Lstrict, fun x hx => Lset_subset_C24 (Lstrict_subset hx),
    fun A hA y hy => (WF4_le_Aut hA : IsAut A).C24 hy.2, fun x hx => ?_, ?_⟩
  · obtain ⟨g, hg, hd⟩ := exists_dom x
    have hgA : IsAut g := WF4_le_Aut hg
    refine ⟨gᵀ, WF4_transpose hg, g *ᵥ x, ⟨?_, hgA.C24 hx⟩, ?_⟩
    · rw [closure_Lstrict, Lset_eq]; exact ⟨hgA.C24 hx, hd⟩
    · simp only; rw [mulVec_mulVec, hgA.1, one_mulVec]
  · intro A hA d hd hγ
    have := disj_L (WF4_le_Aut hA) Λ.zero_mem hd (by rw [add_zero]; exact Lstrict_subset hγ)
    exact this.1

/-- The vertices of `L`. -/
def vert : Fin 5 → V :=
  ![0, ![1 / 2, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![1 / 2, 1 / 4, 1 / 4, 0], ![1 / 2, 1 / 6, 1 / 6, 1 / 6]]

theorem convex_Lset : Convex ℝ Lset := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  simp only [Lset, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left x2 ha,
    mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left x4 ha,
    mul_le_mul_of_nonneg_left x5 ha, mul_le_mul_of_nonneg_left x6 ha,
    mul_le_mul_of_nonneg_left y2 hb, mul_le_mul_of_nonneg_left y3 hb,
    mul_le_mul_of_nonneg_left y4 hb, mul_le_mul_of_nonneg_left y5 hb,
    mul_le_mul_of_nonneg_left y6 hb]

/-- `L` is the `4`-simplex with vertices `0, (½,0,0,0), (½,½,0,0), (½,¼,¼,0), (½,⅙,⅙,⅙)`. -/
theorem Lset_eq_convexHull : Lset = convexHull ℝ (Set.range vert) := by
  apply le_antisymm
  · rintro x ⟨h1, h2, h3, h4, h5, h6⟩
    let t : Fin 5 → ℝ := ![1 - 2 * x 0, 2 * (x 0 - x 1 - x 2 - x 3), 2 * (x 1 - x 2),
      4 * (x 2 - x 3), 6 * x 3]
    have ht : ∀ i ∈ Finset.univ, 0 ≤ t i := by
      intro i _; fin_cases i <;> simp [t] <;> linarith
    have hs : ∑ i, t i = 1 := by simp [t, Fin.sum_univ_five]; ring
    have hx : ∑ i, t i • vert i = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
      fin_cases j <;> simp [t, vert] <;> ring
    rw [← hx]
    exact (convex_convexHull ℝ _).sum_mem ht hs fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  · refine convexHull_min ?_ convex_Lset
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [vert, Lset] <;> norm_num

/-! ### Volumes -/

open MeasureTheory

/-- The ordered simplex `0 ≤ x₀ ≤ x₁ ≤ x₂ ≤ x₃ ≤ 1`. -/
def Osimp : Set V := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ 1}

theorem isClosed_Osimp : IsClosed Osimp := by
  have : Osimp = {x : V | 0 ≤ x 0} ∩ {x | x 0 ≤ x 1} ∩ {x | x 1 ≤ x 2} ∩ {x | x 2 ≤ x 3} ∩
      {x | x 3 ≤ 1} := by
    ext x; simp [Osimp, and_assoc]
  rw [this]
  refine ((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_) <;> fun_prop

theorem mono_iff (y : V) : Monotone y ↔ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    exacts [h0, h1, h2]

/-- The hyperplanes `x_p = x_q`, `p ≠ q`, are null. -/
theorem volume_diag : volume {x : V | ∃ p q, p ≠ q ∧ x p = x q} = 0 := by
  have hsub : {x : V | ∃ p q, p ≠ q ∧ x p = x q} ⊆
      ⋃ p : Fin 4, ⋃ q : Fin 4, ⋃ (_ : p ≠ q),
        ((LinearMap.ker ((LinearMap.proj p : V →ₗ[ℝ] ℝ) - LinearMap.proj q) : Submodule ℝ V) :
          Set V) := by
    rintro x ⟨p, q, hpq, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, q, hpq, by simp [h]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p => measure_iUnion_null fun q =>
    measure_iUnion_null fun hpq => Measure.addHaar_submodule _ _ ?_)
  intro htop
  have : ev p ∈ LinearMap.ker ((LinearMap.proj p : V →ₗ[ℝ] ℝ) - LinearMap.proj q) := by
    rw [htop]; trivial
  simp [ev, Ne.symm hpq] at this

theorem volume_Osimp : volume Osimp = 1 / 24 := by
  set f : Equiv.Perm (Fin 4) → Set V := fun σ => (fun x => x ∘ σ) ⁻¹' Osimp
  have hcube : Set.Icc (0 : V) 1 = ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), f σ := by
    ext x
    simp only [Set.mem_Icc, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, f,
      Set.mem_preimage]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨Tuple.sort x, ?_⟩
      obtain ⟨m0, m1, m2⟩ := (mono_iff _).1 (Tuple.monotone_sort x)
      exact ⟨h0 _, m0, m1, m2, h1 _⟩
    · rintro ⟨σ, h0, h1, h2, h3, h4⟩
      have hb : ∀ j, 0 ≤ (x ∘ σ) j ∧ (x ∘ σ) j ≤ 1 := fun j => by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          constructor <;> linarith
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := (hb (σ.symm i)).1; simpa using this
      · have := (hb (σ.symm i)).2; simpa using this
  have hmeas : ∀ σ, volume (f σ) = volume Osimp := by
    intro σ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm
    have : f σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm) ⁻¹' Osimp := by
      ext x
      simp only [f, Set.mem_preimage]
      have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ.symm) x = x ∘ σ := by
        funext b
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 4 => ℝ) σ.symm x (σ b)
        simpa using this
      rw [e]
    rw [this, hmp.measure_preimage isClosed_Osimp.measurableSet.nullMeasurableSet]
  have hdisj : (↑(Finset.univ : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).Pairwise
      (Function.onFun (AEDisjoint volume) f) := by
    intro σ _ τ _ hστ
    refine measure_mono_null ?_ volume_diag
    rintro x ⟨hx1, hx2⟩
    simp only [f, Set.mem_preimage, Osimp, Set.mem_ofPred_eq] at hx1 hx2
    have m1 : Monotone (x ∘ σ) := (mono_iff _).2 ⟨hx1.2.1, hx1.2.2.1, hx1.2.2.2.1⟩
    have m2 : Monotone (x ∘ τ) := (mono_iff _).2 ⟨hx2.2.1, hx2.2.2.1, hx2.2.2.2.1⟩
    have heq := Tuple.unique_monotone m1 m2
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra h; push Not at h; exact hστ (Equiv.ext h)
    exact ⟨σ i, τ i, hi, congrFun heq i⟩
  have hnm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), NullMeasurableSet (f σ) volume :=
    fun σ _ => (isClosed_Osimp.preimage (by fun_prop)).measurableSet.nullMeasurableSet
  have h1 := measure_biUnion_finset₀ hdisj hnm
  rw [← hcube, Real.volume_Icc_pi] at h1
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one,
    hmeas, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  rw [h1]; norm_num

/-- The linear map taking the ordered simplex onto `L`. -/
def Amat : M4 :=
  !![0, 0, 0, 1 / 2; -1 / 12, -1 / 4, 1 / 2, 0; -1 / 12, 1 / 4, 0, 0; 1 / 6, 0, 0, 0]

theorem det_Amat : Amat.det = 1 / 96 := by
  have h : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Amat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, h]
  norm_num

theorem Lset_eq_image : Lset = (Matrix.toLin' Amat) '' Osimp := by
  ext x
  simp only [Set.mem_image, Matrix.toLin'_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨![6 * x 3, 4 * x 2 + 2 * x 3, 2 * x 1 + 2 * x 2 + 2 * x 3, 2 * x 0], ?_, ?_⟩
    · simp only [Osimp, Set.mem_ofPred_eq]
      simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · funext j
      fin_cases j <;> simp [Amat, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · rintro ⟨X, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    simp only [Lset, Set.mem_ofPred_eq]
    simp [Amat, mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The volume of `L`** is `1/2304`. -/
theorem volume_Lset : volume Lset = 1 / 2304 := by
  rw [Lset_eq_image, Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_Amat,
    volume_Osimp]
  rw [abs_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp only [ENNReal.ofReal_one]
  rw [show (ENNReal.ofReal 96) = (96 : ENNReal) by norm_num]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one,
    mul_one, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

/-! ### `|W(F₄)| = 1152` -/

/-- Doubled inner product of two short vectors. -/
def dotS (a b : Fin 24) : ℤ := sum4 (fun r => S2 a r * S2 b r)

/-- The `4`-tuples of pairwise orthogonal short vectors (columns of the elements of `W(F₄)`). -/
def tuples : List (Fin 24 × Fin 24 × Fin 24 × Fin 24) :=
  (List.finRange 24).flatMap fun a =>
    ((List.finRange 24).filter fun b => decide (dotS a b = 0)).flatMap fun b =>
      ((List.finRange 24).filter fun c => decide (dotS a c = 0 ∧ dotS b c = 0)).flatMap fun c =>
        ((List.finRange 24).filter fun d =>
          decide (dotS a d = 0 ∧ dotS b d = 0 ∧ dotS c d = 0)).map fun d => (a, b, c, d)

/-- The column indices of a tuple. -/
def tvec (t : Fin 24 × Fin 24 × Fin 24 × Fin 24) : Fin 4 → Fin 24 :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

/-- The doubled matrix of a tuple. -/
def tupP (t : Fin 24 × Fin 24 × Fin 24 × Fin 24) : Fin 4 → Fin 4 → ℤ := fun r c => S2 (tvec t c) r

/-- The code of a tuple, for a linear-time duplicate check. -/
def tcode (t : Fin 24 × Fin 24 × Fin 24 × Fin 24) : ℕ :=
  t.1.val * 13824 + t.2.1.val * 576 + t.2.2.1.val * 24 + t.2.2.2.val

theorem tuples_length : tuples.length = 1152 := by decide +kernel

theorem tuples_chain : List.IsChain (· < ·) (tuples.map tcode) := by decide +kernel

theorem tuples_autB : tuples.all (fun t => autB (tupP t)) = true := by decide +kernel

theorem tuples_aut : ∀ t ∈ tuples, IsAut (toR (tupP t)) := fun t ht =>
  isAut_of (autB_spec (List.all_eq_true.1 tuples_autB t ht))

theorem tuples_nodup : tuples.Nodup :=
  List.Nodup.of_map tcode ((List.isChain_iff_pairwise.1 tuples_chain).nodup)

theorem S2_inj : ∀ a b : Fin 24, S2 a = S2 b → a = b := by decide

theorem tupP_inj : Function.Injective fun t => toR (tupP t) := by
  intro t t' h
  have hc : ∀ c, tvec t c = tvec t' c := fun c => S2_inj _ _ (funext fun r => by
    have := congrFun (congrFun h r) c
    simp only [toR, tupP, of_apply] at this
    exact_mod_cast (by linarith : ((S2 (tvec t c) r : ℤ) : ℝ) = S2 (tvec t' c) r))
  obtain ⟨a, b, c, d⟩ := t; obtain ⟨a', b', c', d'⟩ := t'
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [tvec] at h0 h1 h2 h3
  simp_all

theorem Aut_eq_image : (Aut : Set M4) = (fun t => toR (tupP t)) '' {t | t ∈ tuples} := by
  apply le_antisymm
  · intro A hA
    have hA' : IsAut A := hA
    choose j hj using col_short hA'
    have horth : ∀ c c', c ≠ c' → dotS (j c) (j c') = 0 := fun c c' hcc => by
      have := congrFun (congrFun hA'.1 c) c'
      simp only [mul_apply, transpose_apply, one_apply, hcc, ite_false, hj, sum4_eq] at this
      have h' : ((dotS (j c) (j c') : ℤ) : ℝ) = 0 := by
        simp only [dotS, sum4]; push_cast; linarith
      exact_mod_cast h'
    refine ⟨(j 0, j 1, j 2, j 3), ?_, ?_⟩
    · simp only [tuples, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_filter, List.mem_map,
        List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨j 0, j 1, horth 0 1 (by decide), j 2, ⟨horth 0 2 (by decide), horth 1 2 (by decide)⟩,
        j 3, ⟨horth 0 3 (by decide), horth 1 3 (by decide), horth 2 3 (by decide)⟩, rfl⟩
    · ext r c
      fin_cases c <;> simp [toR, tupP, tvec, hj]
  · rintro _ ⟨t, ht, rfl⟩
    exact tuples_aut t ht

/-- **`|W(F₄)| = 1152`.** -/
theorem WF4_ncard : (WF4 : Set M4).ncard = 1152 := by
  rw [WF4_eq_Aut, Aut_eq_image, Set.ncard_image_of_injective _ tupP_inj]
  have : {t | t ∈ tuples} = (tuples.toFinset : Set _) := by ext t; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup tuples_nodup, tuples_length]

/-! ### Chambers -/

/-- The chamber `A(L)`. -/
def chamber (A : M4) : Set V := (fun x => A *ᵥ x) '' Lset

theorem chamber_eq (A : M4) : chamber A = Matrix.toLin' A '' Lset := by
  rw [chamber]; congr 1

theorem IsAut.abs_det {A : M4} (hA : IsAut A) : |A.det| = 1 := by
  have := congrArg Matrix.det hA.1
  rw [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]

theorem volume_chamber {A : M4} (hA : IsAut A) : volume (chamber A) = volume Lset := by
  rw [chamber_eq, Measure.addHaar_image_linearMap, LinearMap.det_toLin', hA.abs_det]; simp

/-- The walls of the chamber. -/
def walls : Set V := {y | y 3 = 0 ∨ y 3 = y 2 ∨ y 2 = y 1 ∨ y 1 + y 2 + y 3 = y 0}

theorem ker_ne_top (ℓ : V →ₗ[ℝ] ℝ) (v : V) (hv : ℓ v ≠ 0) : LinearMap.ker ℓ ≠ ⊤ := by
  intro h
  have : v ∈ LinearMap.ker ℓ := by rw [h]; trivial
  exact hv this

theorem volume_walls : volume walls = 0 := by
  let pr : Fin 4 → (V →ₗ[ℝ] ℝ) := fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  let ℓ0 : V →ₗ[ℝ] ℝ := pr 3
  let ℓ1 : V →ₗ[ℝ] ℝ := pr 3 - pr 2
  let ℓ2 : V →ₗ[ℝ] ℝ := pr 2 - pr 1
  let ℓ3 : V →ₗ[ℝ] ℝ := pr 1 + pr 2 + pr 3 - pr 0
  have hsub : walls ⊆ (LinearMap.ker ℓ0 : Set V) ∪ LinearMap.ker ℓ1 ∪ LinearMap.ker ℓ2 ∪
      LinearMap.ker ℓ3 := by
    rintro y (h | h | h | h)
    · left; left; left; simp [ℓ0, pr, h]
    · left; left; right; simp [ℓ1, pr, h]
    · left; right; simp [ℓ2, pr, h]
    · right; simp [ℓ3, pr, ← h]
  refine measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null
    ?_ ?_) ?_) ?_)
  · exact Measure.addHaar_submodule _ _ (ker_ne_top _ (ev 3) (by simp [ℓ0, pr, ev]))
  · exact Measure.addHaar_submodule _ _ (ker_ne_top _ (ev 3) (by simp [ℓ1, pr, ev]))
  · exact Measure.addHaar_submodule _ _ (ker_ne_top _ (ev 2) (by simp [ℓ2, pr, ev]))
  · exact Measure.addHaar_submodule _ _ (ker_ne_top _ (ev 0) (by simp [ℓ3, pr, ev]))

theorem isDomS_of_not_walls {y : V} (hy : y ∈ Lset) (hw : y ∉ walls) : IsDomS y := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hy
  simp only [walls, Set.mem_ofPred_eq, not_or] at hw
  obtain ⟨w1, w2, w3, w4⟩ := hw
  exact ⟨lt_of_le_of_ne h1 (Ne.symm w1), lt_of_le_of_ne h2 w2, lt_of_le_of_ne h3 w3,
    lt_of_le_of_ne h6 w4⟩

theorem eq_of_chamber_inter {A B : M4} (hA : IsAut A) (hB : IsAut B) {y : V} (hy : IsDomS y)
    {y' : V} (hy' : y' ∈ Lset) (h : A *ᵥ y = B *ᵥ y') : A = B := by
  have hBA : IsAut (Bᵀ * A) := hB.tr.mul hA
  have : (Bᵀ * A) *ᵥ y = y' := by rw [← mulVec_mulVec, h, mulVec_mulVec, hB.1, one_mulVec]
  have h1 := eq_one_of_dom hBA hy (this ▸ isDom_of_Lset hy')
  calc A = (B * Bᵀ) * A := by rw [hB.mul_tr, Matrix.one_mul]
    _ = B * (Bᵀ * A) := Matrix.mul_assoc _ _ _
    _ = B := by rw [h1, Matrix.mul_one]

theorem chamber_aedisj {A B : M4} (hA : IsAut A) (hB : IsAut B) (hAB : A ≠ B) :
    volume (chamber A ∩ chamber B) = 0 := by
  have hsub : chamber A ∩ chamber B ⊆ Matrix.toLin' A '' walls := by
    rintro x ⟨⟨y, hy, rfl⟩, ⟨y', hy', hxy⟩⟩
    refine ⟨y, ?_, by simp [Matrix.toLin'_apply]⟩
    by_contra hw
    exact hAB (eq_of_chamber_inter hA hB (isDomS_of_not_walls hy hw) hy' hxy.symm)
  refine measure_mono_null hsub ?_
  rw [Measure.addHaar_image_linearMap, volume_walls, mul_zero]

theorem isCompact_Lset : IsCompact Lset := by
  refine (isCompact_Icc (a := (fun _ => -1 : V)) (b := fun _ => 1)).of_isClosed_subset
    isClosed_Lset ?_
  intro x hx
  have h := (Lset_eq ▸ hx).1
  rw [mem_C24] at h
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> have := abs_le.1 (h.1 j) <;> simp <;> linarith

theorem measurable_chamber (A : M4) : MeasurableSet (chamber A) :=
  (isCompact_Lset.image (Continuous.matrix_mulVec continuous_const continuous_id)).isClosed.measurableSet

/-- A union of `|T|` distinct chambers has volume `|T| · vol(L)`. -/
theorem volume_biUnion_chamber (T : Finset M4) (hT : ∀ A ∈ T, IsAut A) :
    volume (⋃ A ∈ T, chamber A) = T.card * volume Lset := by
  rw [measure_biUnion_finset₀ (fun A hA B hB hAB => chamber_aedisj (hT A hA) (hT B hB) hAB)
    (fun A _ => (measurable_chamber A).nullMeasurableSet)]
  rw [Finset.sum_congr rfl fun A hA => volume_chamber (hT A hA), Finset.sum_const, nsmul_eq_mul]

/-- `W(F₄)` as a finset. -/
noncomputable def Wfin : Finset M4 := WF4_finite.toFinset

theorem Wfin_card : Wfin.card = 1152 := by
  rw [Wfin, ← Set.ncard_eq_toFinset_card _ WF4_finite, WF4_ncard]

theorem mem_Wfin {A : M4} : A ∈ Wfin ↔ A ∈ WF4 := Set.Finite.mem_toFinset _

/-- `C₂₄` is the union of the `1152` chambers `w(L)`, `w ∈ W(F₄)`. -/
theorem C24_eq_biUnion : C24 = ⋃ A ∈ Wfin, chamber A := by
  ext x
  simp only [Set.mem_iUnion, mem_Wfin, exists_prop]
  constructor
  · intro hx
    obtain ⟨g, hg, hd⟩ := exists_dom x
    have hgA : IsAut g := WF4_le_Aut hg
    refine ⟨gᵀ, WF4_transpose hg, g *ᵥ x, ?_, ?_⟩
    · rw [Lset_eq]; exact ⟨hgA.C24 hx, hd⟩
    · simp only; rw [mulVec_mulVec, hgA.1, one_mulVec]
  · rintro ⟨A, hA, y, hy, rfl⟩
    exact (WF4_le_Aut hA : IsAut A).C24 (Lset_subset_C24 hy)

/-- **The volume of `C₂₄`** is `1/2`. -/
theorem volume_C24 : volume C24 = 1 / 2 := by
  rw [C24_eq_biUnion, volume_biUnion_chamber _ fun A hA => WF4_le_Aut (mem_Wfin.1 hA),
    Wfin_card, volume_Lset]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one]
  rw [Nat.cast_ofNat, show (2304 : ENNReal) = 1152 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-! ### The Clifford units of `𝒪₄` -/


/-- Structure constants `e_a e_b = tab a b e_{a xor b}`. -/
def tab : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, -1, 1, 1, -1], ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, 1, -1, -1, 1, -1, 1]]

theorem tab_eq : ∀ a b : Fin 8, bladeCoef 3 G a.val b.val = (tab a b : ℚ) := by decide +kernel

/-- `f 0 + ⋯ + f 7`. -/
def sum8 (f : Fin 8 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum8_eq (f : Fin 8 → ℤ) : sum8 f = ∑ k, f k := by rw [Fin.sum_univ_eight]; rfl

/-- The product `(4x)(4y) = 16xy` in integer coordinates. -/
def imul (m n : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => sum8 fun a => m a * n (a ^^^ k) * tab a (a ^^^ k)

def mk4 (m : Fin 8 → ℤ) : A := Cl.mk fun k => (m k : ℚ) / 4

theorem mkd_mul (m n : Fin 8 → ℤ) (a b : ℚ) :
    (Cl.mk fun k => (m k : ℚ) / a : A) * Cl.mk (fun k => (n k : ℚ) / b) =
      Cl.mk fun k => (imul m n k : ℚ) / (a * b) := by
  funext k
  rw [Cl.mul_apply]
  simp only [Cl.mk, imul, sum8_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [show ((a' ^^^ k : Fin (2^3)).val) = ((a' ^^^ k : Fin 8)).val from rfl]
  rw [tab_eq a' (a' ^^^ k)]
  ring

theorem mk4_mul (m n : Fin 8 → ℤ) : mk4 m * mk4 n = Cl.mk fun k => (imul m n k : ℚ) / 16 := by
  rw [mk4, mk4, mkd_mul]; norm_num


/-- Reversion signs on the blades `1, i₁, i₂, i₁₂, i₃, i₁₃, i₂₃, i₁₂₃`. -/
def revS : Fin 8 → ℤ := ![1, 1, 1, -1, 1, -1, -1, -1]
/-- Clifford-conjugation signs. -/
def conjS : Fin 8 → ℤ := ![1, -1, -1, -1, -1, -1, -1, 1]

theorem grade_vals : CliffCases.grade 3 0 = 0 ∧ CliffCases.grade 3 1 = 1 ∧ CliffCases.grade 3 2 = 1 ∧
    CliffCases.grade 3 3 = 2 ∧ CliffCases.grade 3 4 = 1 ∧ CliffCases.grade 3 5 = 2 ∧
    CliffCases.grade 3 6 = 2 ∧ CliffCases.grade 3 7 = 3 := by decide

theorem rev_mk4 (m : Fin 8 → ℤ) : Cl.rev (mk4 m) = mk4 (fun k => revS k * m k) := by
  funext k
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := grade_vals
  fin_cases k <;> simp [Cl.rev, mk4, Cl.mk, revS, g0, g1, g2, g3, g4, g5, g6, g7] <;> ring

theorem conj_mk4 (m : Fin 8 → ℤ) : Cl.conj (mk4 m) = mk4 (fun k => conjS k * m k) := by
  funext k
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := grade_vals
  fin_cases k <;> simp [Cl.conj, Cl.rev, Cl.par, mk4, Cl.mk, conjS, g0, g1, g2, g3, g4, g5, g6, g7] <;> ring

/-- `4x` for the element `x = ∑ nᵢ Bᵢ` of `𝒪₄` with lattice coordinates `n`. -/
def mvec (n : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![n 0, n 0 + 2 * n 1, n 0 + 2 * n 2, n 0 + 2 * n 3, n 0 + 2 * n 4,
    3 * n 0 + 2 * n 2 + 2 * n 3 + 2 * n 4 + 4 * n 5, n 0 + 2 * n 1 + 2 * n 3 + 2 * n 4 + 4 * n 6,
    3 * n 0 + 2 * n 3 + 2 * n 4 + 4 * n 7]

theorem vecMul_O4B (n : Fin 8 → ℤ) :
    (Cl.mk (vecMul (fun i => (n i : ℚ)) O4B) : A) = mk4 (mvec n) := by
  funext k
  fin_cases k <;> simp [vecMul, dotProduct, Fin.sum_univ_eight, O4B, mk4, Cl.mk, mvec] <;> ring

/-- Integers `a, a+1, …, b`. -/
def irange (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map fun i : ℕ => a + (i : ℤ)

theorem mem_irange {a b x : ℤ} : x ∈ irange a b ↔ a ≤ x ∧ x ≤ b := by
  unfold irange; rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
  · intro h; exact ⟨(x - a).toNat, List.mem_range.2 (by omega), by omega⟩

/-- `z²`. -/
def isq (z : ℤ) : ℤ := z * z

/-- Partial sums of `∑ₖ (4xₖ)²` along the triangular basis. -/
def p1 (n0 n1 : ℤ) : ℤ := isq n0 + isq (n0 + 2 * n1)
def p2 (n0 n1 n2 : ℤ) : ℤ := p1 n0 n1 + isq (n0 + 2 * n2)
def p3 (n0 n1 n2 n3 : ℤ) : ℤ := p2 n0 n1 n2 + isq (n0 + 2 * n3)
def p4 (n0 n1 n2 n3 n4 : ℤ) : ℤ := p3 n0 n1 n2 n3 + isq (n0 + 2 * n4)
def p5 (n0 n1 n2 n3 n4 n5 : ℤ) : ℤ :=
  p4 n0 n1 n2 n3 n4 + isq (3 * n0 + 2 * n2 + 2 * n3 + 2 * n4 + 4 * n5)
def p6 (n0 n1 n2 n3 n4 n5 n6 : ℤ) : ℤ :=
  p5 n0 n1 n2 n3 n4 n5 + isq (n0 + 2 * n1 + 2 * n3 + 2 * n4 + 4 * n6)
def p7 (n0 n1 n2 n3 n4 n5 n6 n7 : ℤ) : ℤ :=
  p6 n0 n1 n2 n3 n4 n5 n6 + isq (3 * n0 + 2 * n3 + 2 * n4 + 4 * n7)

/-- The lattice coordinates of the elements `x ∈ 𝒪₄` with `∑ xₖ² ≤ 1`. -/
def enumN : List (Fin 8 → ℤ) :=
  (irange (-4) 4).flatMap fun n0 =>
  ((irange (-4) 4).filter fun n1 => decide (p1 n0 n1 ≤ 16)).flatMap fun n1 =>
  ((irange (-4) 4).filter fun n2 => decide (p2 n0 n1 n2 ≤ 16)).flatMap fun n2 =>
  ((irange (-4) 4).filter fun n3 => decide (p3 n0 n1 n2 n3 ≤ 16)).flatMap fun n3 =>
  ((irange (-4) 4).filter fun n4 => decide (p4 n0 n1 n2 n3 n4 ≤ 16)).flatMap fun n4 =>
  ((irange (-10) 10).filter fun n5 => decide (p5 n0 n1 n2 n3 n4 n5 ≤ 16)).flatMap fun n5 =>
  ((irange (-10) 10).filter fun n6 => decide (p6 n0 n1 n2 n3 n4 n5 n6 ≤ 16)).flatMap fun n6 =>
  ((irange (-10) 10).filter fun n7 => decide (p7 n0 n1 n2 n3 n4 n5 n6 n7 ≤ 16)).map fun n7 =>
    ![n0, n1, n2, n3, n4, n5, n6, n7]

theorem p7_eq (n : Fin 8 → ℤ) :
    p7 (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) = ∑ k, mvec n k * mvec n k := by
  simp [p7, p6, p5, p4, p3, p2, p1, isq, mvec, Fin.sum_univ_eight]

theorem mem_enumN {n : Fin 8 → ℤ} (h : ∑ k, mvec n k * mvec n k ≤ 16) : n ∈ enumN := by
  rw [← p7_eq] at h
  have s0 := mul_self_nonneg (n 0)
  have s1 := mul_self_nonneg (n 0 + 2 * n 1)
  have s2 := mul_self_nonneg (n 0 + 2 * n 2)
  have s3 := mul_self_nonneg (n 0 + 2 * n 3)
  have s4 := mul_self_nonneg (n 0 + 2 * n 4)
  have s5 := mul_self_nonneg (3 * n 0 + 2 * n 2 + 2 * n 3 + 2 * n 4 + 4 * n 5)
  have s6 := mul_self_nonneg (n 0 + 2 * n 1 + 2 * n 3 + 2 * n 4 + 4 * n 6)
  have s7 := mul_self_nonneg (3 * n 0 + 2 * n 3 + 2 * n 4 + 4 * n 7)
  simp only [p7, p6, p5, p4, p3, p2, p1, isq] at h
  have b : ∀ z : ℤ, z * z ≤ 16 → -4 ≤ z ∧ z ≤ 4 := fun z hz => by
    constructor <;> nlinarith
  obtain ⟨a0, b0⟩ := b (n 0) (by linarith)
  obtain ⟨a1, b1⟩ := b (n 0 + 2 * n 1) (by linarith)
  obtain ⟨a2, b2⟩ := b (n 0 + 2 * n 2) (by linarith)
  obtain ⟨a3, b3⟩ := b (n 0 + 2 * n 3) (by linarith)
  obtain ⟨a4, b4⟩ := b (n 0 + 2 * n 4) (by linarith)
  obtain ⟨a5, b5⟩ := b (3 * n 0 + 2 * n 2 + 2 * n 3 + 2 * n 4 + 4 * n 5) (by linarith)
  obtain ⟨a6, b6⟩ := b (n 0 + 2 * n 1 + 2 * n 3 + 2 * n 4 + 4 * n 6) (by linarith)
  obtain ⟨a7, b7⟩ := b (3 * n 0 + 2 * n 3 + 2 * n 4 + 4 * n 7) (by linarith)
  have hn : n = ![n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7] := by
    funext k; fin_cases k <;> rfl
  rw [hn]
  simp only [enumN, List.mem_flatMap, List.mem_filter, List.mem_map, mem_irange, p7, p6, p5, p4, p3, p2, p1, isq]
  refine ⟨n 0, by omega, n 1, ⟨by omega, decide_eq_true (by linarith)⟩, n 2,
    ⟨by omega, decide_eq_true (by linarith)⟩, n 3, ⟨by omega, decide_eq_true (by linarith)⟩,
    n 4, ⟨by omega, decide_eq_true (by linarith)⟩, n 5, ⟨by omega, decide_eq_true (by linarith)⟩,
    n 6, ⟨by omega, decide_eq_true (by linarith)⟩, n 7,
    ⟨⟨by omega, decide_eq_true (by linarith)⟩, rfl⟩⟩


/-! ### Units -/

theorem conj_apply (x : A) (k : Fin 8) : Cl.conj x k = (conjS k : ℚ) * x k := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := grade_vals
  fin_cases k <;> simp [Cl.conj, Cl.rev, Cl.par, conjS, g0, g1, g2, g3, g4, g5, g6, g7]

theorem conj_smul (c : ℚ) (x : A) : Cl.conj (c • x) = c • Cl.conj x := by
  funext k; simp only [conj_apply, Cl.smul_apply]; ring

theorem conj_conj (x : A) : Cl.conj (Cl.conj x) = x := by
  funext k; simp only [conj_apply]
  have : (conjS k : ℚ) * conjS k = 1 := by fin_cases k <;> simp [conjS]
  linear_combination x k * this

theorem conj_zero : Cl.conj (0 : A) = 0 := by funext k; simp [conj_apply]

theorem one_apply0 : (1 : A) 0 = 1 := rfl

theorem one_applyA (k : Fin 8) : (1 : A) k = if k = 0 then 1 else 0 := by fin_cases k <;> rfl

theorem oneA_ne_zero : (1 : A) ≠ 0 := fun h => by
  have := congrFun h 0; rw [one_apply0] at this; simp at this

theorem assoc (x y z : A) : x * (y * z) = x * y * z :=
  Cl.mul_assoc_of_check (m := 3) (g := G) blade_assoc x y z

theorem scalar_coord (x : A) : (x * Cl.conj x) 0 = ∑ k, x k * x k := by
  rw [Cl.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : (a ^^^ (0 : Fin (2 ^ 3))) = a := by fin_cases a <;> rfl
  rw [h0, conj_apply, show bladeCoef 3 G a.val a.val = (tab a a : ℚ) from tab_eq a a]
  fin_cases a <;> simp [conjS, tab]

/-- The integer matrix of `O4D`. -/
def O4Dz : Fin 8 → Fin 8 → ℤ :=
  ![![4, -2, -2, -2, -2, 0, 2, -1], ![0, 2, 0, 0, 0, 0, -1, 0], ![0, 0, 2, 0, 0, -1, 0, 0],
    ![0, 0, 0, 2, 0, -1, -1, -1], ![0, 0, 0, 0, 2, -1, -1, -1], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

theorem O4D_eq (i j : Fin 8) : O4D i j = (O4Dz i j : ℚ) := by
  fin_cases i <;> fin_cases j <;> simp [O4D, O4Dz]


theorem div4 (z : ℤ) : (∃ n : ℤ, (z : ℚ) / 4 = n) ↔ (4 : ℤ) ∣ z := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by have : (z : ℚ) = 4 * n := by linarith [hn]
                 exact_mod_cast this⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, by push_cast; ring⟩

theorem mem_O4_mk4 (m : Fin 8 → ℤ) : mk4 m ∈ O4 ↔ ∀ i, (4 : ℤ) ∣ sum8 fun k => m k * O4Dz k i := by
  rw [mem_O4_iff, latCheck, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq, den_one_iff]
  change (∀ i : Fin 8, _) ↔ _
  refine forall_congr' fun i => ?_
  rw [← div4]
  have : vecMul (Cl.coords (mk4 m)) O4D i = ((sum8 fun k => m k * O4Dz k i : ℤ) : ℚ) / 4 := by
    rw [sum8_eq]
    simp only [vecMul, dotProduct, mk4, Cl.coords, Cl.mk, O4D_eq]
    push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]

theorem O4_mk4 {u : A} (hu : u ∈ O4) : ∃ n, u = mk4 (mvec n) := by
  obtain ⟨c, hc⟩ := (mem_lat_iff_exists O4B u).1 hu
  exact ⟨c, hc.trans (vecMul_O4B c)⟩

/-- `𝒪₄` is stable under Clifford conjugation. -/
theorem conj_mem {u : A} (hu : u ∈ O4) : Cl.conj u ∈ O4 := by
  obtain ⟨n, rfl⟩ := O4_mk4 hu
  rw [conj_mk4, mem_O4_mk4]
  intro i
  fin_cases i
  · exact ⟨n 0, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨-n 0 - n 1, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨-n 0 - n 2, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨-n 0 - n 3, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨-n 0 - n 4, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨-n 5, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨n 0 - n 6, by simp [sum8, mvec, conjS, O4Dz]; ring⟩
  · exact ⟨n 0 + n 3 + n 4 + n 7, by simp [sum8, mvec, conjS, O4Dz]; ring⟩

/-- Scalars of `𝒪₄` are integers. -/
theorem scalar_mem_O4 {q : ℚ} (h : q • (1 : A) ∈ O4) : ∃ z : ℤ, q = z := by
  rw [mem_O4_iff, latCheck, List.all_eq_true] at h
  have := h 7 (List.mem_finRange _)
  simp only [decide_eq_true_eq, den_one_iff] at this
  obtain ⟨n, hn⟩ := this
  have e : vecMul (Cl.coords (q • (1 : A))) O4D 7 = -q := by
    simp only [vecMul, dotProduct, O4D_eq]
    change ∑ x : Fin 8, _ = _
    rw [Fin.sum_univ_eight]
    simp [Cl.coords, O4Dz, one_applyA]
  exact ⟨-n, by rw [e] at hn; push_cast; linarith⟩

/-! ### Kernel checks on the units -/



def all8 (p : Fin 8 → Bool) : Bool := (List.finRange 8).all p

theorem all8_iff (p : Fin 8 → Bool) : all8 p = true ↔ ∀ i, p i = true := by
  simp [all8, List.all_eq_true]

def beq8 (v w : Fin 8 → ℤ) : Bool := all8 fun k => v k == w k

theorem beq8_iff {v w : Fin 8 → ℤ} : beq8 v w = true ↔ v = w := by
  simp [beq8, all8_iff, funext_iff]

/-- `16 · 1`. -/
def e16 : Fin 8 → ℤ := fun k => if k = 0 then 16 else 0
/-- Clifford conjugate, in coordinates. -/
def conjv (m : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => conjS k * m k
/-- Reversion, in coordinates. -/
def revv (m : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => revS k * m k
/-- `4 e_b`. -/
def e4 (b : Fin 8) : Fin 8 → ℤ := fun k => if k = b then 4 else 0
/-- The blades `1, i₁, i₂, i₃` of `V₄`. -/
def Vi : Fin 4 → Fin 8 := ![0, 1, 2, 4]

/-- `64 π_u(e_c)_r` for `u = m/4`. -/
def piRaw (m : Fin 8 → ℤ) (r c : Fin 4) : ℤ := imul (imul m (e4 (Vi c))) (revv m) (Vi r)
/-- `2 π_u`. -/
def ipi (m : Fin 8 → ℤ) : Fin 4 → Fin 4 → ℤ := fun r c => piRaw m r c / 32

/-- `u i_b u*` is a Clifford vector for the four basis vectors. -/
def vecOK (m : Fin 8 → ℤ) : Bool :=
  all4 fun c => (imul (imul m (e4 (Vi c))) (revv m) 3 == 0 && imul (imul m (e4 (Vi c))) (revv m) 5 == 0 &&
    imul (imul m (e4 (Vi c))) (revv m) 6 == 0 && imul (imul m (e4 (Vi c))) (revv m) 7 == 0)

/-- `m/4` is a Clifford unit of `𝒪₄` with `u ū = 1`. -/
def goodM (m : Fin 8 → ℤ) : Bool :=
  (sum8 fun k => m k * m k) == 16 && beq8 (imul m (conjv m)) e16 && beq8 (imul (conjv m) m) e16 &&
  all8 (fun i => (sum8 fun k => m k * O4Dz k i) % 4 == 0) &&
  all8 (fun i => (sum8 fun k => conjv m k * O4Dz k i) % 4 == 0) && vecOK m

/-- The properties of a unit proved in `cliffordUnit_mem`. -/
def good (n : Fin 8 → ℤ) : Bool :=
  (sum8 fun k => mvec n k * mvec n k) == 16 && beq8 (imul (mvec n) (conjv (mvec n))) e16 &&
    beq8 (imul (conjv (mvec n)) (mvec n)) e16 &&
    all8 (fun i => (sum8 fun k => conjv (mvec n) k * O4Dz k i) % 4 == 0)

/-- The lattice coordinates of the `576` Clifford units of `𝒪₄`. -/
def unitN : List (Fin 8 → ℤ) := enumN.filter good

theorem unitN_length : unitN.length = 576 := by decide +kernel

theorem smul_one_apply0 (q : ℚ) : (q • (1 : A)) 0 = q := by
  rw [Cl.smul_apply, one_apply0, mul_one]

theorem mk4_eq_one_iff {w : Fin 8 → ℤ} (h : (Cl.mk fun k => (w k : ℚ) / 16 : A) = 1) : w = e16 := by
  funext k
  have := congrFun h k
  rw [one_applyA] at this
  simp only [Cl.mk] at this
  unfold e16
  split_ifs at this ⊢
  · have : (w k : ℚ) = 16 := by linarith
    exact_mod_cast this
  · have : (w k : ℚ) = 0 := by linarith
    exact_mod_cast this

/-- **Completeness of the unit list**: every Clifford unit of `𝒪₄` is one of the `576`. -/
theorem cliffordUnit_mem {u : A} (hu : u ∈ cliffordUnits O4) : ∃ n ∈ unitN, u = mk4 (mvec n) := by
  obtain ⟨⟨hu0, y, hy0, huy, hyu⟩, ⟨q, hq⟩, -⟩ := hu
  have hc0 : Cl.conj u ∈ O4 := conj_mem hu0
  have h1 : Cl.conj u = q • y := by
    calc Cl.conj u = (y * u) * Cl.conj u := by rw [hyu, Cl.one_mul]
      _ = y * (u * Cl.conj u) := (assoc _ _ _).symm
      _ = q • y := by rw [hq, Cl.mul_smul, Cl.mul_one]
  obtain ⟨z, hz⟩ := scalar_mem_O4 (hq ▸ O4_isOrder.mul_mem _ _ hu0 hc0)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : u = 0 := by rw [← conj_conj u, h1, zero_smul, conj_zero]
    rw [this, Cl.zero_mul] at huy; exact oneA_ne_zero huy.symm
  have hy : y = q⁻¹ • Cl.conj u := by rw [h1, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have h2 : Cl.conj u * u = q • 1 := by rw [h1, Cl.smul_mul, hyu]
  have h3 : y * Cl.conj y = q⁻¹ • (1 : A) := by
    rw [hy, conj_smul, conj_conj, Cl.smul_mul, Cl.mul_smul, h2, smul_smul, smul_smul]
    congr 1; field_simp
  obtain ⟨w, hw⟩ := scalar_mem_O4 (h3 ▸ O4_isOrder.mul_mem _ _ hy0 (conj_mem hy0))
  have hqs : q = ∑ k, u k * u k := by rw [← scalar_coord, hq, smul_one_apply0]
  have hqpos : 0 < q := by
    rcases lt_or_gt_of_ne hq0 with h | h
    · exfalso; have : (0 : ℚ) ≤ ∑ k, u k * u k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      linarith
    · exact h
  have hq1 : q = 1 := by
    have hzw : (z : ℚ) * w = 1 := by rw [← hz, ← hw, mul_inv_cancel₀ hq0]
    have hzw' : z * w = 1 := by exact_mod_cast hzw
    have hzp : 0 < z := by exact_mod_cast (hz ▸ hqpos)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hzw' with h | h
    · rw [hz, h]; simp
    · omega
  subst hq1
  obtain ⟨n, rfl⟩ := O4_mk4 hu0
  have hS : (sum8 fun k => mvec n k * mvec n k) = 16 := by
    have h' : ∑ k, ((mvec n k : ℚ) / 4) * ((mvec n k : ℚ) / 4) = 1 := hqs.symm
    have : ((sum8 fun k => mvec n k * mvec n k : ℤ) : ℚ) = 16 := by
      rw [sum8_eq]; push_cast
      have e : ∑ k, (mvec n k : ℚ) * mvec n k = 16 * ∑ k, ((mvec n k : ℚ) / 4) * ((mvec n k : ℚ) / 4) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, h', mul_one]
    exact_mod_cast this
  refine ⟨n, List.mem_filter.2 ⟨mem_enumN (by rw [← sum8_eq, hS]), ?_⟩, rfl⟩
  rw [conj_mk4, mk4_mul, one_smul] at hq
  rw [conj_mk4, mk4_mul, one_smul] at h2
  rw [conj_mk4, mem_O4_mk4] at hc0
  simp only [good, Bool.and_eq_true, beq_iff_eq, beq8_iff, all8_iff]
  exact ⟨⟨⟨hS, mk4_eq_one_iff hq⟩, mk4_eq_one_iff h2⟩, fun i => Int.emod_eq_zero_of_dvd (hc0 i)⟩

end CliffAuto.CasesO4.O4F
