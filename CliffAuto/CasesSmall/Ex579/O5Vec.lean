import CliffAuto.CasesSmall.Ex579.O5

/-!
# Unlabelled example at auto tex L579–604, item (4), continued: Vec lattices

`Vec(𝒪_{5,k}) = ℤ⁵ + ℤ s_k`, `Vec(𝒪_{5,!}) = ℤ⁵`, distinctness of the six orders, and the
codewords. See `CliffAuto/CasesSmall/Ex579/O5.lean` (models, AI statement) and
`CliffAuto/CasesSmall/Ex579.lean` (statement and divergences). Split from `O5.lean` to keep the
peak memory of each file low.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex579.O5

open CliffCases Matrix
open CliffAuto.CasesO5.NotInvariant (A E vi O50 O50B O50D O50_inv O5b O5bB O5bD O5b_inv
  orders Λ₀ Λ₀_le maximal_O50 maximal_O5b vec_expand isVec_E isVec_sum vecSub vecSub_mem)

/-! ### Vec lattices -/

/-- `∑ c_l i_l`. -/
def vecOf (c : Fin 5 → ℚ) : A := ∑ l, c l • E l

/-- The codeword `c_k ∈ 𝔽₂⁵` (as `0/1` integers): zero at `k`, one elsewhere. -/
def cw (k : Fin 5) (l : Fin 5) : ℤ := if l = k then 0 else 1

/-- `s_k = (i₀ + ⋯ ^i_k ⋯ + i₄)/2 = (c_k · I)/2`. -/
def s (k : Fin 5) : A := vecOf fun l => (cw k l : ℚ) / 2

/-- Index of the replaced basis vector. -/
def j0 (k : Fin 5) : Fin 5 := if k = 0 then 1 else 0

/-- Basis of `Vec(𝒪_{5,k})`: `i_r` for `r ≠ j0 k`, and `s_k` in place of `i_{j0 k}`. -/
def Bv (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun r l => if r = j0 k then (cw k l : ℚ) / 2 else if r = l then 1 else 0

/-- Its inverse. -/
def Tv (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun l r => if l = j0 k then (if r = j0 k then 2 else -(cw k r : ℚ)) else if l = r then 1 else 0

/-- The integral functional `x ↦ ∑ μ_j x_j`. -/
def fL (μ : Fin (2 ^ 4) → ℤ) : A →ₗ[ℚ] ℚ where
  toFun x := ∑ j, (μ j : ℚ) * x j
  map_add' x y := by simp only [Cl.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Cl.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Functionals for `𝒪_{5,k}` (`k = 0, …, 4`): `fL (μs k r)` restricted to `V` is the `r`-th
coordinate in the basis `Bv k`. -/
def μs : Fin 5 → Fin 5 → Fin (2 ^ 4) → ℤ := ![
  ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1], ![0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 1, 0], ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, -1, 0]],
  ![![2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 1, 0], ![-1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0], ![-1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, -1, 0]],
  ![![2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 1, -2, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]],
  ![![2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1], ![-1, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0]],
  ![![2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1]]]

/-- Functionals for `𝒪_{5,!}`: `fL (μb r)` restricted to `V` is the `r`-th coordinate. -/
def μb : Fin 5 → Fin (2 ^ 4) → ℤ :=
  ![![1, 0, 0, -1, 0, -13, 5, 2, 0, -1, 5, 2, 5, 2, -4, -3], ![0, 1, 0, -1, 0, -5, 2, 1, 0, -1, 2, 1, 2, 1, -2, -1], ![0, 0, 1, -1, 0, -6, 3, 1, 0, -2, 3, 1, 2, 2, -3, -1], ![0, 0, 0, -2, 1, -5, 3, 1, 0, -2, 2, 2, 3, 1, -3, -1], ![0, 0, 0, -2, 0, -6, 2, 2, 1, -1, 3, 1, 3, 1, -3, -1]]

theorem Tv_Bv : ∀ k, matBeq (Tv k * Bv k) 1 = true := by decide +kernel

theorem fL_E : ∀ k r l, fL (μs k r) (E l) = Tv k l r := by decide +kernel

theorem fLb_E : ∀ r l, fL (μb r) (E l) = if l = r then 1 else 0 := by decide +kernel

/-- Integer test. -/
def IsInt (q : ℚ) : Prop := ∃ z : ℤ, q = z

theorem isInt_of_den {q : ℚ} (h : q.den = 1) : IsInt q := ⟨q.num, (Rat.den_eq_one_iff _).1 h |>.symm⟩

/-- An additive functional integral on the rows of `B` is integral on `lat B`. -/
theorem int_on_lat (f : A →+ ℚ) {n : ℕ} (B : Matrix (Fin n) (Fin (2 ^ 4)) ℚ)
    (h : ∀ a, IsInt (f (Cl.mk (B a)))) : ∀ x ∈ (lat B : AddSubgroup A), IsInt (f x) := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨a, rfl⟩ := hy; exact h a
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy; obtain ⟨b, hb⟩ := hz; exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
  | neg y _ hy => obtain ⟨a, ha⟩ := hy; exact ⟨-a, by rw [map_neg, ha]; push_cast; ring⟩

theorem int_rows0 : ∀ r a, (fL (μs 0 r) (Cl.mk (B5 0 a))).den = 1 := by decide +kernel
theorem int_rows1 : ∀ r a, (fL (μs 1 r) (Cl.mk (B5 1 a))).den = 1 := by decide +kernel
theorem int_rows2 : ∀ r a, (fL (μs 2 r) (Cl.mk (B5 2 a))).den = 1 := by decide +kernel
theorem int_rows3 : ∀ r a, (fL (μs 3 r) (Cl.mk (B5 3 a))).den = 1 := by decide +kernel
theorem int_rows4 : ∀ r a, (fL (μs 4 r) (Cl.mk (B5 4 a))).den = 1 := by decide +kernel

theorem int_rows (k r : Fin 5) (a : Fin (2 ^ 4)) : (fL (μs k r) (Cl.mk (B5 k a))).den = 1 := by
  fin_cases k
  · exact int_rows0 r a
  · exact int_rows1 r a
  · exact int_rows2 r a
  · exact int_rows3 r a
  · exact int_rows4 r a

theorem int_O5b_rows : ∀ r a, (fL (μb r) (Cl.mk (O5bB a))).den = 1 := by decide +kernel

theorem int_O5 (k r : Fin 5) (x : A) (hx : x ∈ O5k k) : IsInt (fL (μs k r) x) := by
  rw [O5k_eq_lat] at hx
  exact int_on_lat (fL (μs k r)).toAddMonoidHom (B5 k)
    (fun a => isInt_of_den (int_rows k r a)) x hx

theorem int_O5b (r : Fin 5) (x : A) (hx : x ∈ O5b) : IsInt (fL (μb r) x) :=
  int_on_lat (fL (μb r)).toAddMonoidHom O5bB (fun a => isInt_of_den (int_O5b_rows r a)) x hx

/-- `c ↦ ∑ c_l i_l` as a linear map. -/
def vecL : (Fin 5 → ℚ) →ₗ[ℚ] A where
  toFun := vecOf
  map_add' x y := by simp only [vecOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [vecOf, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
    Finset.smul_sum]

theorem fL_vecOf (μ : Fin (2 ^ 4) → ℤ) (c : Fin 5 → ℚ) :
    fL μ (vecOf c) = ∑ l, c l * fL μ (E l) := by
  simp only [vecOf, map_sum, map_smul, smul_eq_mul]

/-- Dual-basis argument: if the functionals `μ r` are integral on `O` and restrict on `V` to the
columns of `T`, and `T B = 1`, then every vector of `O` is an integral combination of the
`vecOf (B r)`. -/
theorem vec_le {O : AddSubgroup A} {μ : Fin 5 → Fin (2 ^ 4) → ℤ} {B T : Matrix (Fin 5) (Fin 5) ℚ}
    (hTB : T * B = 1) (hint : ∀ r, ∀ x ∈ O, IsInt (fL (μ r) x))
    (hval : ∀ r l, fL (μ r) (E l) = T l r) (x : A) (hx : x ∈ O) (hv : Cl.IsVec x) :
    x ∈ AddSubgroup.closure (Set.range fun r => vecOf (B r)) := by
  set c : Fin 5 → ℚ := fun l => x (vi l)
  have hxc : x = vecOf c := vec_expand x hv
  have hn : ∀ r, IsInt ((c ᵥ* T) r) := by
    intro r
    have h := hint r x hx
    rwa [hxc, fL_vecOf, show (∑ l, c l * fL (μ r) (E l)) = (c ᵥ* T) r by
      simp only [hval, vecMul, dotProduct]] at h
  choose n hn using hn
  have hc : c = (fun r => (n r : ℚ)) ᵥ* B := by
    rw [← funext hn, vecMul_vecMul, hTB, vecMul_one]
  rw [hxc, hc, show vecOf ((fun r => (n r : ℚ)) ᵥ* B) = vecL ((fun r => (n r : ℚ)) ᵥ* B) from rfl,
    vecMul_eq_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun r _ => ?_
  rw [map_smul, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (Set.mem_range_self (f := fun r => vecOf (B r)) r)) _

theorem vec_ge {O : AddSubgroup A} {G : Fin 5 → A} (hG : ∀ r, G r ∈ O) (hGv : ∀ r, Cl.IsVec (G r))
    (x : A) (hx : x ∈ AddSubgroup.closure (Set.range G)) : x ∈ O ∧ Cl.IsVec x := by
  have : AddSubgroup.closure (Set.range G) ≤ O ⊓ vecSub.toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨r, rfl⟩; exact ⟨hG r, hGv r⟩)
  exact this hx

theorem isVec_vecOf (c : Fin 5 → ℚ) : Cl.IsVec (vecOf c) := isVec_sum c

theorem Tv_mul_Bv (k : Fin 5) : Tv k * Bv k = 1 := eq_of_matBeq (Tv_Bv k)

/-- The generators `vecOf (Bv k r)`: `s_k` at `r = j0 k`, `i_r` otherwise. -/
theorem gen_eq : ∀ k r, vecOf (Bv k r) = if r = j0 k then s k else E r := by decide +kernel

theorem s_mem0 : latCheck O50D (wq 0 * s 0 * wq' 0) = true := by decide +kernel
theorem s_mem1 : latCheck O50D (wq 1 * s 1 * wq' 1) = true := by decide +kernel
theorem s_mem2 : latCheck O50D (wq 2 * s 2 * wq' 2) = true := by decide +kernel
theorem s_mem3 : latCheck O50D (wq 3 * s 3 * wq' 3) = true := by decide +kernel
theorem s_mem4 : latCheck O50D (wq 4 * s 4 * wq' 4) = true := by decide +kernel

theorem s_mem (k : Fin 5) : s k ∈ O5k k := by
  rw [mem_O5_iff]
  fin_cases k
  · exact s_mem0
  · exact s_mem1
  · exact s_mem2
  · exact s_mem3
  · exact s_mem4

theorem E_mem_Λ₀ (l : Fin 5) : E l ∈ Λ₀ := blade_mem_std (vi l)

theorem gen_mem (k r : Fin 5) : vecOf (Bv k r) ∈ O5k k := by
  rw [gen_eq]
  split_ifs
  · exact s_mem k
  · exact Λ₀_le_O5 k (E_mem_Λ₀ r)

/-- `Vec(𝒪_{5,k})` is spanned by the basis `Bv k`. -/
theorem vec_O5k_basis (k : Fin 5) :
    {x | x ∈ O5k k ∧ Cl.IsVec x} = AddSubgroup.closure (Set.range fun r => vecOf (Bv k r)) := by
  ext x
  refine ⟨fun ⟨hx, hv⟩ => vec_le (Tv_mul_Bv k) (int_O5 k) (fL_E k) x hx hv,
    vec_ge (gen_mem k) (fun r => isVec_vecOf _) x⟩

/-- `i_{j0} = 2 s_k - ∑_{l ≠ k, j0} i_l`. -/
theorem E_j0 : ∀ k, E (j0 k) = (2 : ℤ) • s k - ∑ l, (if l = k ∨ l = j0 k then 0 else 1 : ℤ) • E l := by
  decide +kernel

/-- **`Vec(𝒪_{5,k}) = ℤ⁵ + ℤ s_k`**: the cubic lattice plus the extra generator
`s_k = (i₀ + ⋯ ^i_k ⋯ + i₄)/2`. -/
theorem vec_O5k (k : Fin 5) :
    {x | x ∈ O5k k ∧ Cl.IsVec x} = AddSubgroup.closure (insert (s k) (Set.range E)) := by
  rw [vec_O5k_basis]
  apply congrArg
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨r, rfl⟩
    simp only [gen_eq]
    split_ifs
    · exact AddSubgroup.subset_closure (Set.mem_insert _ _)
    · exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨r, rfl⟩)
  · rw [AddSubgroup.closure_le]
    have hg : ∀ r, vecOf (Bv k r) ∈ AddSubgroup.closure (Set.range fun r => vecOf (Bv k r)) :=
      fun r => AddSubgroup.subset_closure ⟨r, rfl⟩
    have hs : s k ∈ AddSubgroup.closure (Set.range fun r => vecOf (Bv k r)) := by
      have := hg (j0 k); rwa [gen_eq, if_pos rfl] at this
    have hE : ∀ l, l ≠ j0 k → E l ∈ AddSubgroup.closure (Set.range fun r => vecOf (Bv k r)) := by
      intro l hl; have := hg l; rwa [gen_eq, if_neg hl] at this
    rintro _ (rfl | ⟨l, rfl⟩)
    · exact hs
    · by_cases hl : l = j0 k
      · subst hl
        rw [E_j0]
        refine AddSubgroup.sub_mem _ (AddSubgroup.zsmul_mem _ hs _)
          (AddSubgroup.sum_mem _ fun m _ => ?_)
        split_ifs with hm
        · rw [zero_smul]; exact AddSubgroup.zero_mem _
        · rw [one_smul]; exact hE m (fun h => hm (Or.inr h))
      · exact hE l hl

/-- **`Vec(𝒪_{5,!}) = ℤ⁵`**, the standard cubic lattice. -/
theorem vec_O5b : {x | x ∈ O5b ∧ Cl.IsVec x} = AddSubgroup.closure (Set.range E) := by
  have hB : ∀ r, vecOf ((1 : Matrix (Fin 5) (Fin 5) ℚ) r) = E r := by decide +kernel
  have hval : ∀ r l, fL (μb r) (E l) = (1 : Matrix (Fin 5) (Fin 5) ℚ) l r := by
    intro r l; rw [fLb_E, Matrix.one_apply]
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    have := vec_le (B := 1) (mul_one 1) int_O5b hval x hx hv
    have h2 : (fun r => vecOf ((1 : Matrix (Fin 5) (Fin 5) ℚ) r)) = E := funext hB
    rw [h2] at this
    exact this
  · exact vec_ge (G := E) (fun r => Λ₀_le.2 (E_mem_Λ₀ r)) isVec_E x

/-! ### The six orders are distinct; the codes -/

theorem s_not_mem0 : ∀ k : Fin 5, k ≠ 0 → latCheck O50D (wq 0 * s k * wq' 0) = false := by
  decide +kernel
theorem s_not_mem1 : ∀ k : Fin 5, k ≠ 1 → latCheck O50D (wq 1 * s k * wq' 1) = false := by
  decide +kernel
theorem s_not_mem2 : ∀ k : Fin 5, k ≠ 2 → latCheck O50D (wq 2 * s k * wq' 2) = false := by
  decide +kernel
theorem s_not_mem3 : ∀ k : Fin 5, k ≠ 3 → latCheck O50D (wq 3 * s k * wq' 3) = false := by
  decide +kernel
theorem s_not_mem4 : ∀ k : Fin 5, k ≠ 4 → latCheck O50D (wq 4 * s k * wq' 4) = false := by
  decide +kernel

theorem s_not_mem_O5k (k l : Fin 5) (h : k ≠ l) : latCheck O50D (wq l * s k * wq' l) = false := by
  fin_cases l
  · exact s_not_mem0 k h
  · exact s_not_mem1 k h
  · exact s_not_mem2 k h
  · exact s_not_mem3 k h
  · exact s_not_mem4 k h

theorem s_not_mem_O5b : ∀ k, latCheck O5bD (s k) = false := by decide +kernel

theorem O5k_ne (k l : Fin 5) (h : k ≠ l) : O5k k ≠ O5k l := by
  intro he
  have := s_mem k
  rw [he, mem_O5_iff, s_not_mem_O5k k l h] at this
  exact Bool.false_ne_true this

theorem O5k_ne_O5b (k : Fin 5) : O5k k ≠ O5b := by
  intro he
  have := s_mem k
  rw [he] at this
  change s k ∈ lat O5bB at this
  rw [← latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2, s_not_mem_O5b k] at this
  exact Bool.false_ne_true this

/-- The codeword `c_k` has Hamming weight `4` (the codes `⟨c_k⟩` are doubly even `[5,1,4]`
codes), and the five codewords are distinct. -/
theorem cw_weight : ∀ k, (Finset.univ.filter fun l => cw k l = 1).card = 4 := by decide
theorem cw_injective : Function.Injective cw := by
  intro k l h
  by_contra hkl
  have := congrFun h k
  simp [cw, hkl] at this

/-- `s_k = (c_k · I)/2` with `I = (i₀, …, i₄)`. -/
theorem s_eq (k : Fin 5) : s k = vecOf fun l => (cw k l : ℚ) / 2 := rfl

end CliffAuto.CasesSmall.Ex579.O5
