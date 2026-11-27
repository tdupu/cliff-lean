import CliffAuto.CasesLarge.BladeModelBridge
import CliffAuto.Orders.Units

/-!
# Blade-model Clifford units are `Orders/Units.cliffordUnits` (AUDIT-2026-11-13 §6 gap 4)

NIGHT-QUEUE item 14. `CasesLarge/Model.lean` defines, for an additive subgroup
`L ⊂ Cl m g` of the blade model, the Clifford units `CliffCases.cliffordUnits L`:
`x ∈ L` with an inverse in `L`, `x x̄ ∈ ℚ·1`, and `x V x* ⊆ V` (with `V` the paravectors,
`Cl.IsVec`, `x̄ = Cl.conj x`, `x* = Cl.rev x`). `Orders/Units.lean` defines, for a subring
`O ⊂ Clf (wSumSq d)`, `Units.cliffordUnits d O = U(O) ∩ Clf^×` (`defn:CliffordGroup`).

Through `bladeEquiv g d hd : Cl m g ≃ₐ[ℚ] Clf (wSumSq d)` (`BladeModelBridge.lean`, item 16)
we prove, for every `m`, `g` and `d` with `g j = -d j`:

* `isVec_iff`: `Cl.IsVec x ↔ bladeEquiv x ∈ Vec (wSumSq d)` (paravectors `span(1, W)`);
* `bladeEquiv_par`, `bladeEquiv_rev`, `bladeEquiv_conj`: `Cl.par`, `Cl.rev`, `Cl.conj`
  go to `involute` (the paper's `parity`), `reverse` (the paper's `transpose`) and `bar`;
* `mem_cliffordUnits_iff`, `image_cliffordUnits`, `ncard_cliffordUnits`: for a blade-model
  order `L` (`CliffCases.IsOrder L`: `1 ∈ L`, closed under products, finitely generated),
  `x ∈ cliffordUnits L ↔ bladeEquiv x ∈ Units.cliffordUnits d (orderImage hd L hL)`, where
  `orderImage` is the image subring of `L`.

**Divergence (hypothesis).** `Units.cliffordUnits` takes a `Subring`, the blade side an
`AddSubgroup`. We require `hL : CliffCases.IsOrder L` (only `one_mem` and `mul_mem` are
used) to build the subring `orderSubring L hL` with carrier `L`.

Sign computations: the image of a blade is an ordered product of pairwise anticommuting
generators (`bladeEquiv_blade`), so `involute` multiplies it by `(-1)^k` and `reverse` by
`(-1)^{k(k-1)/2}`, `k` the grade (`involute_prod`, `antihom_prod`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 14). No human has reviewed this file yet.
-/

namespace CliffCases.BladeUnitsBridge

open CliffAuto.Clifford CliffCases CliffCases.BladeModelBridge Finset Module CliffordAlgebra

/-! ### Signs of products of anticommuting elements -/

section Signs

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem mul_prod_anticomm (f : ℕ → A) (a : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, f a * f j = -(f j * f a)) :
    f a * (l.map f).prod = ((-1 : ℚ) ^ l.length) • ((l.map f).prod * f a) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hb := h b List.mem_cons_self
    have ih := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [← mul_assoc, hb, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_comm, mul_smul,
      neg_one_smul, mul_assoc]

theorem involute_prod (φ : A →ₐ[ℚ] A) (f : ℕ → A) (l : List ℕ)
    (h : ∀ j ∈ l, φ (f j) = -f j) :
    φ (l.map f).prod = ((-1 : ℚ) ^ l.length) • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul]
    rw [h b List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), mul_smul_comm,
      pow_succ, mul_comm, mul_smul, neg_one_smul, neg_mul, smul_neg]

theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ n =>
    have : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

theorem antihom_prod (σ : A → A) (hσmul : ∀ a b, σ (a * b) = σ b * σ a) (hσ1 : σ 1 = 1)
    (f : ℕ → A) (l : List ℕ) (hl : l.Nodup) (hfix : ∀ j ∈ l, σ (f j) = f j)
    (hanti : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → f i * f j = -(f j * f i)) :
    σ (l.map f).prod = ((-1 : ℚ) ^ (l.length * (l.length - 1) / 2)) • (l.map f).prod := by
  induction l with
  | nil => simp [hσ1]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ih := ih hl.2 (fun j hj => hfix j (List.mem_cons_of_mem _ hj))
      (fun i hi j hj => hanti i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
    have hc := mul_prod_anticomm f a l (fun j hj =>
      hanti a List.mem_cons_self j (List.mem_cons_of_mem _ hj)
        (fun h => hl.1 (h ▸ hj)))
    have hc' : (l.map f).prod * f a = ((-1 : ℚ) ^ l.length) • (f a * (l.map f).prod) := by
      rw [hc, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [hσmul, hfix a List.mem_cons_self, ih, smul_mul_assoc, hc', smul_smul, ← pow_add,
      tri_succ]

end Signs

/-! ### Linear structure of `Cl.rev`, `Cl.par` and blades -/

variable {m : ℕ} {g : Fin m → ℤ} {d : Fin m → ℚ}

theorem ite_sign (N : ℕ) (c : ℚ) : (if N % 2 = 0 then c else -c) = (-1 : ℚ) ^ N * c := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

variable (g) in
/-- `Cl.rev` as a linear map. -/
def revL : Cl m g →ₗ[ℚ] Cl m g where
  toFun := Cl.rev
  map_add' x y := by
    funext k; simp only [Cl.rev, Cl.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext k; simp only [Cl.rev, Cl.smul_apply, RingHom.id_apply]; split_ifs <;> ring

variable (g) in
/-- `Cl.par` as a linear map. -/
def parL : Cl m g →ₗ[ℚ] Cl m g where
  toFun := Cl.par
  map_add' x y := by
    funext k; simp only [Cl.par, Cl.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext k; simp only [Cl.par, Cl.smul_apply, RingHom.id_apply]; split_ifs <;> ring

theorem rev_blade (k : Fin (2 ^ m)) :
    Cl.rev (Cl.blade k.val : Cl m g) =
      ((-1 : ℚ) ^ (grade m k.val * (grade m k.val - 1) / 2)) • (Cl.blade k.val : Cl m g) := by
  funext j
  simp only [Cl.rev, Cl.smul_apply, ite_sign]
  by_cases hj : j.val = k.val
  · rw [hj]
  · simp [Cl.blade, hj]

theorem par_blade (k : Fin (2 ^ m)) :
    Cl.par (Cl.blade k.val : Cl m g) =
      ((-1 : ℚ) ^ grade m k.val) • (Cl.blade k.val : Cl m g) := by
  funext j
  simp only [Cl.par, Cl.smul_apply, ite_sign]
  by_cases hj : j.val = k.val
  · rw [hj]
  · simp [Cl.blade, hj]

/-! ### The generators `γN d j` -/

/-- The set bits of `k`, in increasing order. -/
def bits (m : ℕ) (k : ℕ) : List ℕ := (List.range m).filter fun j => k.testBit j

theorem grade_eq_length (k : ℕ) : grade m k = (bits m k).length := rfl

theorem bits_nodup (k : ℕ) : (bits m k).Nodup := (List.nodup_range).filter _

theorem lt_of_mem_bits {k j : ℕ} (h : j ∈ bits m k) : j < m := by
  simp only [bits, List.mem_filter, List.mem_range] at h
  exact h.1

theorem γN_anticomm (hd : ∀ j, (g j : ℚ) = -d j) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hij : i ≠ j) : γN d i * γN d j = -(γN d j * γN d i) := by
  have e1 : γN d i = bladeEquiv g d hd (Cl.gen (⟨i, hi⟩ : Fin m).val) := by
    rw [bladeEquiv_gen]; simp only [γN, hi, ↓reduceDIte]
  have e2 : γN d j = bladeEquiv g d hd (Cl.gen (⟨j, hj⟩ : Fin m).val) := by
    rw [bladeEquiv_gen]; simp only [γN, hj, ↓reduceDIte]
  rw [e1, e2, ← map_mul, ← map_mul, ← map_neg,
    Cl.gen_anticomm (⟨i, hi⟩ : Fin m) ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))]

theorem reverse_γN (j : ℕ) : reverse (γN d j) = γN d j := by
  unfold γN; split_ifs
  · exact reverse_ι _
  · exact map_zero _

theorem involute_γN (j : ℕ) : involute (γN d j) = -γN d j := by
  unfold γN; split_ifs
  · exact involute_ι _
  · simp

/-! ### Transport of `Cl.par`, `Cl.rev`, `Cl.conj` -/

theorem bladeEquiv_par_blade (hd : ∀ j, (g j : ℚ) = -d j) (k : Fin (2 ^ m)) :
    bladeEquiv g d hd (Cl.par (Cl.blade k.val)) = involute (bladeEquiv g d hd (Cl.blade k.val)) := by
  rw [par_blade, map_smul, bladeEquiv_blade, grade_eq_length]
  exact (involute_prod involute (γN d) _ (fun j _ => involute_γN j)).symm

theorem bladeEquiv_rev_blade (hd : ∀ j, (g j : ℚ) = -d j) (k : Fin (2 ^ m)) :
    bladeEquiv g d hd (Cl.rev (Cl.blade k.val)) = reverse (bladeEquiv g d hd (Cl.blade k.val)) := by
  rw [rev_blade, map_smul, bladeEquiv_blade, grade_eq_length]
  exact (antihom_prod reverse (fun a b => reverse.map_mul a b) reverse.map_one (γN d) _
    (bits_nodup k.val) (fun j _ => reverse_γN j)
    (fun i hi j hj hij => γN_anticomm hd (lt_of_mem_bits hi) (lt_of_mem_bits hj) hij)).symm

/-- `Cl.par` (the main involution `x ↦ x'`) is the paper's parity involution. -/
theorem bladeEquiv_par (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    bladeEquiv g d hd (Cl.par x) = involute (bladeEquiv g d hd x) := by
  have : (bladeEquiv g d hd).toLinearMap ∘ₗ parL g =
      (involute : Clf (wSumSq d) →ₐ[ℚ] Clf (wSumSq d)).toLinearMap ∘ₗ
        (bladeEquiv g d hd).toLinearMap := by
    refine (bladeBasisCl g).ext fun k => ?_
    simp only [LinearMap.comp_apply, bladeBasisCl_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply]
    exact bladeEquiv_par_blade hd k
  exact LinearMap.congr_fun this x

/-- `Cl.rev` (reversion `x ↦ x*`) is the paper's transpose, Mathlib's `reverse`. -/
theorem bladeEquiv_rev (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    bladeEquiv g d hd (Cl.rev x) = reverse (bladeEquiv g d hd x) := by
  have : (bladeEquiv g d hd).toLinearMap ∘ₗ revL g =
      reverse ∘ₗ (bladeEquiv g d hd).toLinearMap := by
    refine (bladeBasisCl g).ext fun k => ?_
    simp only [LinearMap.comp_apply, bladeBasisCl_apply, AlgEquiv.toLinearMap_apply]
    exact bladeEquiv_rev_blade hd k
  exact LinearMap.congr_fun this x

/-- `Cl.conj` (Clifford conjugation `x ↦ x̄`) is the paper's `bar`. -/
theorem bladeEquiv_conj (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    bladeEquiv g d hd (Cl.conj x) = bar (wSumSq d) (bladeEquiv g d hd x) := by
  rw [Cl.conj, bladeEquiv_rev, bladeEquiv_par, bar_apply, reverse_involute]

/-! ### Paravectors -/

theorem grade_zero : grade m 0 = 0 := by
  simp [grade]

theorem grade_two_pow {j : ℕ} (hj : j < m) : grade m (2 ^ j) = 1 := by
  unfold grade
  simp only [Nat.testBit_two_pow]
  rw [← List.countP_eq_length_filter]
  have : (List.range m).countP (fun t => decide (j = t)) = (List.range m).count j := by
    rw [List.count]; congr 1; funext t
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, eq_comm]
  rw [this, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hj)]

variable (g) in
/-- The paravectors `V = span(1, e₁, …, e_m)` of the blade model, as a submodule. -/
def vecCl : Submodule ℚ (Cl m g) where
  carrier := {x | Cl.IsVec x}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := rfl
  smul_mem' c x hx k hk := by simp [hx k hk]

theorem isVec_one : Cl.IsVec (1 : Cl m g) := by
  intro k hk
  change (if k.val = 0 then (1 : ℚ) else 0) = 0
  split_ifs with h0
  · rw [h0, grade_zero] at hk; omega
  · rfl

theorem isVec_gen (j : Fin m) : Cl.IsVec (Cl.gen j.val : Cl m g) := by
  intro k hk
  change (if k.val = 2 ^ j.val then (1 : ℚ) else 0) = 0
  split_ifs with h0
  · rw [h0, grade_two_pow j.isLt] at hk; omega
  · rfl

theorem γN_mem_Vec (j : ℕ) : γN d j ∈ Vec (wSumSq d) := by
  unfold γN; split_ifs
  · exact clfι_mem_Vec _ _
  · exact zero_mem _

/-- **Paravectors.** `Cl.IsVec x` (`x ∈ span(1, e₁, …, e_m)`) iff `bladeEquiv x` lies in the
paper's `Vec(W, q) = span(1, W)` (`Basic.Vec`, L1056–1058). -/
theorem isVec_iff (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    Cl.IsVec x ↔ bladeEquiv g d hd x ∈ Vec (wSumSq d) := by
  constructor
  · intro hx
    rw [bladeEquiv_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : 1 < grade m k.val
    · rw [show Cl.coords x k = 0 from hx k hk, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [bladeEquiv_blade]
      rw [grade_eq_length] at hk
      change ((bits m k.val).map (γN d)).prod ∈ _
      rcases hb : bits m k.val with _ | ⟨j, _ | ⟨j', l⟩⟩
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · simpa using γN_mem_Vec j
      · rw [hb] at hk; simp at hk
  · intro hx
    have hle : Vec (wSumSq d) ≤ (vecCl g).comap (bladeEquiv g d hd).symm.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ (rfl | ⟨w, rfl⟩)
      · change Cl.IsVec ((bladeEquiv g d hd).symm 1)
        rw [map_one]; exact isVec_one
      · change Cl.IsVec ((bladeEquiv g d hd).symm (clfι (wSumSq d) w))
        rw [bladeEquiv_symm_clfι]
        exact Submodule.sum_mem (vecCl g) fun j _ => Submodule.smul_mem _ _ (isVec_gen j)
    have h2 : x ∈ vecCl g := by simpa using hle hx
    exact h2

/-! ### Orders and their images -/

/-- A blade-model order as a subring of `Cl m g` (carrier `L`). -/
def orderSubring (L : AddSubgroup (Cl m g)) (hL : CliffCases.IsOrder L) : Subring (Cl m g) where
  carrier := L
  mul_mem' {x y} hx hy := hL.mul_mem x y hx hy
  one_mem' := hL.one_mem
  add_mem' := L.add_mem
  zero_mem' := L.zero_mem
  neg_mem' := L.neg_mem

/-- The image of a blade-model order in `Clf (wSumSq d)`. -/
noncomputable def orderImage (hd : ∀ j, (g j : ℚ) = -d j) (L : AddSubgroup (Cl m g))
    (hL : CliffCases.IsOrder L) : Subring (Clf (wSumSq d)) :=
  (orderSubring L hL).map (bladeEquiv g d hd).toAlgHom.toRingHom

theorem mem_orderImage (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) (y : Clf (wSumSq d)) :
    y ∈ orderImage hd L hL ↔ (bladeEquiv g d hd).symm y ∈ L := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ L := hx
    simpa using hx'
  · intro h
    exact ⟨_, h, by simp⟩

theorem apply_mem_orderImage (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) (x : Cl m g) :
    bladeEquiv g d hd x ∈ orderImage hd L hL ↔ x ∈ L := by
  rw [mem_orderImage]; simp

/-! ### Clifford units -/

theorem isUnit_iff (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) {x : Cl m g} (hx : bladeEquiv g d hd x ∈ orderImage hd L hL) :
    IsUnit (⟨_, hx⟩ : orderImage hd L hL) ↔ ∃ y ∈ L, x * y = 1 ∧ y * x = 1 := by
  set e := bladeEquiv g d hd
  constructor
  · rintro ⟨u, hu⟩
    have hv := (u⁻¹ : (orderImage hd L hL)ˣ).val.2
    rw [mem_orderImage] at hv
    refine ⟨_, hv, e.injective ?_, e.injective ?_⟩
    · rw [map_mul, e.apply_symm_apply, map_one]
      have := congrArg Subtype.val u.mul_inv
      rwa [Subring.coe_mul, hu] at this
    · rw [map_mul, e.apply_symm_apply, map_one]
      have := congrArg Subtype.val u.inv_mul
      rwa [Subring.coe_mul, hu] at this
  · rintro ⟨y, hy, hxy, hyx⟩
    have hy' : e y ∈ orderImage hd L hL := (apply_mem_orderImage hd hL y).2 hy
    exact ⟨⟨⟨_, hx⟩, ⟨_, hy'⟩, Subtype.ext (by simp [← map_mul, hxy]),
      Subtype.ext (by simp [← map_mul, hyx])⟩, rfl⟩

theorem isScalar_iff (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    IsScalar (wSumSq d) (nrd (wSumSq d) (bladeEquiv g d hd x)) ↔
      ∃ q : ℚ, x * Cl.conj x = q • (1 : Cl m g) := by
  have h : nrd (wSumSq d) (bladeEquiv g d hd x) = bladeEquiv g d hd (x * Cl.conj x) := by
    rw [nrd, map_mul, bladeEquiv_conj]
  rw [IsScalar, h]
  refine exists_congr fun q => ?_
  rw [← Cl.algebraMap_eq, ← (bladeEquiv g d hd).commutes q]
  exact (bladeEquiv g d hd).injective.eq_iff

theorem vec_iff (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    (∀ v ∈ Vec (wSumSq d), bladeEquiv g d hd x * v * transpose (wSumSq d) (bladeEquiv g d hd x) ∈
        Vec (wSumSq d)) ↔
      ∀ v : Cl m g, Cl.IsVec v → Cl.IsVec (x * v * Cl.rev x) := by
  set e := bladeEquiv g d hd
  have key : ∀ v, e x * e v * transpose (wSumSq d) (e x) = e (x * v * Cl.rev x) := by
    intro v; rw [map_mul, map_mul, bladeEquiv_rev]
  constructor
  · intro h v hv
    rw [isVec_iff hd, ← key]
    exact h _ ((isVec_iff hd v).1 hv)
  · intro h v hv
    have hv' : Cl.IsVec (e.symm v) := (isVec_iff hd _).2 (by rw [e.apply_symm_apply]; exact hv)
    have := (isVec_iff hd _).1 (h _ hv')
    rwa [← key, e.apply_symm_apply] at this

/-- **Item 14, main theorem.** For a blade-model order `L ⊂ Cl m g` (`CliffCases.IsOrder L`)
and `g j = -d j`, `x` is a Clifford unit of `L` in the sense of `Model.lean`
(`CliffCases.cliffordUnits`: unit of `L`, `x x̄ ∈ ℚ`, `x V x* ⊆ V`) iff `bladeEquiv x` is a
Clifford unit of the image subring in the sense of `Orders/Units.lean`
(`U(O) ∩ Clf^×`, `defn:CliffordGroup`).

Divergence: `L` is assumed to be an order (`hL`) so that its image is a `Subring`. -/
theorem mem_cliffordUnits_iff (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) (x : Cl m g) :
    x ∈ CliffCases.cliffordUnits L ↔
      bladeEquiv g d hd x ∈ CliffAuto.Orders.Units.cliffordUnits d (orderImage hd L hL) := by
  set e := bladeEquiv g d hd
  constructor
  · rintro ⟨⟨hxL, y, hy, hxy, hyx⟩, hsc, hvec⟩
    have hx' : e x ∈ orderImage hd L hL := (apply_mem_orderImage hd hL x).2 hxL
    refine ⟨hx', (isUnit_iff hd hL hx').2 ⟨y, hy, hxy, hyx⟩, ?_⟩
    refine Submonoid.mem_inf.2 ⟨⟨(isScalar_iff hd x).2 hsc, (vec_iff hd x).2 hvec⟩, ?_⟩
    exact ⟨⟨e x, e y, by rw [← map_mul, hxy, map_one], by rw [← map_mul, hyx, map_one]⟩, rfl⟩
  · rintro ⟨hx', hu, hg⟩
    obtain ⟨⟨hsc, hvec⟩, -⟩ := Submonoid.mem_inf.1 hg
    obtain ⟨y, hy, hxy, hyx⟩ := (isUnit_iff hd hL hx').1 hu
    exact ⟨⟨(apply_mem_orderImage hd hL x).1 hx', y, hy, hxy, hyx⟩, (isScalar_iff hd x).1 hsc,
      (vec_iff hd x).1 hvec⟩

/-- The image of the blade-model Clifford units is `Units.cliffordUnits` of the image order. -/
theorem image_cliffordUnits (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) :
    bladeEquiv g d hd '' CliffCases.cliffordUnits L =
      CliffAuto.Orders.Units.cliffordUnits d (orderImage hd L hL) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_cliffordUnits_iff hd hL x).1 hx
  · intro hy
    refine ⟨(bladeEquiv g d hd).symm y, (mem_cliffordUnits_iff hd hL _).2 ?_, by simp⟩
    simpa using hy

/-- The two Clifford-unit sets have the same cardinality (`Set.ncard`). -/
theorem ncard_cliffordUnits (hd : ∀ j, (g j : ℚ) = -d j) {L : AddSubgroup (Cl m g)}
    (hL : CliffCases.IsOrder L) :
    (CliffAuto.Orders.Units.cliffordUnits d (orderImage hd L hL)).ncard =
      (CliffCases.cliffordUnits L).ncard := by
  rw [← image_cliffordUnits hd hL, Set.ncard_image_of_injective _ (bladeEquiv g d hd).injective]

end CliffCases.BladeUnitsBridge
