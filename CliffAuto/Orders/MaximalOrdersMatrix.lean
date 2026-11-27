import Mathlib
import CliffAuto.Orders.OrderIsoExtends
import CliffAuto.Orders.ExCliffordOrder

/-!
# `prop:maximal-orders-unique` (1), split case: maximal orders of `M_N(ℚ)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627; part (1) L2617: "If `r` is even, or if `r`
is odd and `δ` is a square in `ℚ`, then all the maximal orders of `C` are conjugate."; proof of
(1) L2670-2673). NIGHT-QUEUE item 56. The row stays PARTIAL: only the split case is covered.

The tex proves (1) through Reiner's ideal theory (`Cl_A(ℤ)` trivial + Eichler). For `C ≅ M_N(ℚ)`
this file gives an elementary, complete proof instead:

* `intMat N = M_N(ℤ)`, `isOrder_intMat`, `isMaximalOrder_intMat` (`IsOrder`/`IsMaximalOrder`
  of `Orders/Basic.lean`, i.e. the manuscript's notion of (maximal) order over `ℚ`).
* `lat Λ = Λ·ℤᴺ` (finitely generated: `lat_fg`; `Λ`-stable: `mulVec_mem_lat`; contains `ℤᴺ`:
  `single_mem_lat`), and `exists_basisQ`: it is free of rank `N` over the PID `ℤ`, with a basis
  that is a `ℚ`-basis of `ℚᴺ`.
* `exists_conj_intMat`: **every maximal order `Λ` of `M_N(ℚ)` is `g M_N(ℤ) g⁻¹` for some
  `g ∈ GL_N(ℚ)`** (`g` = matrix of a `ℤ`-basis of `L`; `Λ ⊆ End(L) = g M_N(ℤ) g⁻¹`, an order, so
  `Λ = End(L)` by maximality). `isMaximalOrder_iff`: the maximal orders are exactly these.
* `maximalOrders_conj_of_algEquiv` (and set form `..._of_algEquiv'`): in any `ℚ`-algebra
  `A ≅ M_N(ℚ)`, any two maximal orders are conjugate by a unit of `A`.
* `maximal_orders_unique_split`: part (1) for `C = Clf q` whenever `C ≃ₐ[ℚ] M_N(ℚ)`.

## Which cases of part (1) this covers

* `r` even and `C` split (`C ≅ M_{2^{r/2}}(ℚ)`): covered, with the isomorphism as hypothesis.
* `r` even, `C` not split (`C ≅ M_k(D)`, `D` a division algebra ≠ `ℚ`): NOT covered.
* `r` odd, `δ` a square (`C ≅ C₊ × C₊`): NOT covered, even when `C₊` is split; that would need
  "maximal orders of a product are products of maximal orders" (Reiner Theorem 10.5, cited at
  L2638), which is not formalized here.

## Divergences

* Hypothesis `e : Clf q ≃ₐ[ℚ] M_N(ℚ)` replaces "`r` even" (and gives only the split subcase).
  No orthogonal basis, nondegeneracy or `r > 3` is assumed; none is needed.
* "Conjugate" means `Λ₂ = u Λ₁ u⁻¹` for a unit `u` of `C` (`innerAut u '' Λ₁ = Λ₂`, as in
  `MaximalOrdersInner`/`OrderIsoExtends`; `Subring.map` form in `maximalOrders_conj_of_algEquiv`).
* Convention `C = Clf q = CliffordAlgebra (-q)` (`v² = -q(v)`). `GL_N(ℚ)` is Mathlib's
  `GL (Fin N) ℚ = (Matrix (Fin N) (Fin N) ℚ)ˣ`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-15, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersMatrix

open CliffAuto.Orders Module Matrix CliffAuto.Clifford
open CliffAuto.Orders.MaximalOrdersInner (innerAut innerAut_apply)
open CliffAuto.Orders.MaximalOrdersUnique (toRatAlgEquiv)
open CliffAuto.Orders.ExCliffordOrder (isOrder_map isMaximalOrder_map)

/-- `M_N(ℚ)`. -/
abbrev MQ (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℚ

/-- `ℚᴺ` (column vectors). -/
abbrev VQ (N : ℕ) : Type := Fin N → ℚ

variable {N : ℕ}

/-! ### Conjugation of subrings -/

theorem mem_map_innerAut {A : Type*} [Ring A] (u : Aˣ) (O : Subring A) (x : A) :
    x ∈ O.map (innerAut u : A →+* A) ↔ ↑u⁻¹ * x * ↑u ∈ O := by
  rw [Subring.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem mem_map_algEquiv {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) (O : Subring A) (x : A) : e x ∈ O.map (e : A →+* B) ↔ x ∈ O := by
  constructor
  · rintro ⟨y, hy, h⟩
    have : y = x := e.injective h
    rwa [this] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-! ### The order `M_N(ℤ)` -/

/-- `M_N(ℤ) ⊆ M_N(ℚ)`: the image of `Matrix.map (Int.cast)`. -/
def intMat (N : ℕ) : Subring (MQ N) := ((Int.castRingHom ℚ).mapMatrix).range

theorem mem_intMat {M : MQ N} : M ∈ intMat N ↔ ∀ i j, ∃ k : ℤ, M i j = k := by
  constructor
  · rintro ⟨X, rfl⟩ i j
    exact ⟨X i j, by simp⟩
  · intro h
    choose k hk using h
    exact ⟨Matrix.of k, by ext i j; simp [hk]⟩

/-- `M_N(ℤ)` is an order of `M_N(ℚ)` (`IsOrder`, manuscript order definition). -/
theorem isOrder_intMat : IsOrder (intMat N) := by
  refine ⟨?_, ?_⟩
  · let f : Matrix (Fin N) (Fin N) ℤ →ₗ[ℤ] MQ N :=
      ((Int.castRingHom ℚ).mapMatrix : Matrix (Fin N) (Fin N) ℤ →+* MQ N).toAddMonoidHom.toIntLinearMap
    have h : (LinearMap.range f).FG := by
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top).map f
    rw [Submodule.fg_iff_addSubgroup_fg] at h
    convert h using 1
    ext x
    exact Iff.rfl
  · refine eq_top_iff.2 fun M _ => ?_
    rw [Matrix.matrix_eq_sum_single M]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
    have h1 : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℚ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin (mem_intMat.2 fun a b => ?_)) _
    refine ⟨if i = a ∧ j = b then 1 else 0, ?_⟩
    simp only [Matrix.single_apply]
    split_ifs <;> simp

/-! ### The lattice `L = Λ ℤᴺ` -/

section Lattice

variable (Λ : Subring (MQ N))

/-- `M ↦ M e_j`, as a `ℤ`-linear map. -/
def colMap (j : Fin N) : MQ N →ₗ[ℤ] VQ N :=
  (AddMonoidHom.mk' (fun M : MQ N => M *ᵥ Pi.single j 1)
    fun M M' => Matrix.add_mulVec M M' _).toIntLinearMap

/-- `L = Λ · ℤᴺ = ∑_j Λ e_j`, the `ℤ`-submodule of `ℚᴺ` generated by the `λ e_j`. -/
def lat : Submodule ℤ (VQ N) := ⨆ j, (Λ.toAddSubgroup.toIntSubmodule).map (colMap j)

theorem mulVec_mem_lat {M : MQ N} (hM : M ∈ Λ) {x : VQ N} (hx : x ∈ lat Λ) :
    M *ᵥ x ∈ lat Λ := by
  refine Submodule.iSup_induction _ (motive := fun x => M *ᵥ x ∈ lat Λ) hx ?_ ?_ ?_
  · rintro j _ ⟨μ, hμ, rfl⟩
    refine Submodule.mem_iSup_of_mem j ⟨M * μ, Λ.mul_mem hM hμ, ?_⟩
    change (M * μ) *ᵥ _ = M *ᵥ (μ *ᵥ _)
    rw [Matrix.mulVec_mulVec]
  · simp
  · intro x y hx hy
    rw [Matrix.mulVec_add]
    exact add_mem hx hy

theorem single_mem_lat (j : Fin N) : (Pi.single j 1 : VQ N) ∈ lat Λ :=
  Submodule.mem_iSup_of_mem j ⟨1, Λ.one_mem, by
    change (1 : MQ N) *ᵥ _ = _
    rw [Matrix.one_mulVec]⟩

theorem lat_fg (hΛ : IsOrder Λ) : (lat Λ).FG :=
  Submodule.fg_iSup _ fun _ =>
    ((Submodule.fg_iff_addSubgroup_fg Λ.toAddSubgroup.toIntSubmodule).2 hΛ.1).map _

/-- `L` is free of rank `N` over `ℤ`: there is a `ℚ`-basis `bQ` of `ℚᴺ` with
`L = ⊕ ℤ bQ_i`, i.e. `x ∈ L` iff all coordinates of `x` in `bQ` are integers. -/
theorem exists_basisQ (hΛ : IsOrder Λ) :
    ∃ bQ : Basis (Fin N) ℚ (VQ N), ∀ x, x ∈ lat Λ ↔ ∀ i, ∃ k : ℤ, bQ.repr x i = k := by
  classical
  set L := lat Λ
  have : Module.Finite ℤ L := Module.Finite.iff_fg.2 (lat_fg Λ hΛ)
  have : Module.IsTorsionFree ℤ L := ⟨fun r hr x y hxy => by
    have hr0 : r ≠ 0 := hr.ne_zero
    apply Subtype.ext
    have h : ((r • x : L) : VQ N) = ((r • y : L) : VQ N) := congrArg Subtype.val hxy
    have h' : (r : ℚ) • (x : VQ N) = (r : ℚ) • (y : VQ N) := by
      simpa [Int.cast_smul_eq_zsmul] using h
    exact smul_right_injective (VQ N) (Int.cast_ne_zero.2 hr0) h'⟩
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b0 := Module.Free.chooseBasis ℤ L
  have hsum : ∀ x : L, (x : VQ N) = ∑ i, ((b0.repr x i : ℤ) : ℚ) • (b0 i : VQ N) := by
    intro x
    calc (x : VQ N) = ((∑ i, b0.repr x i • b0 i : L) : VQ N) := by rw [b0.sum_repr]
      _ = _ := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have hli : LinearIndependent ℚ (fun i => (b0 i : VQ N)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1
      (b0.linearIndependent.map' L.subtype (Submodule.ker_subtype L))
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range fun i => (b0 i : VQ N)) := by
    rw [← (Pi.basisFun ℚ (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := hsum ⟨_, single_mem_lat Λ j⟩
    simp only at this
    rw [Pi.basisFun_apply, SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B := Basis.mk hli hsp
  have hB : ∀ i, B i = (b0 i : VQ N) := fun i => Basis.mk_apply _ _ _
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨B.reindex e, fun x => ?_⟩
  have hrep : ∀ i, (B.reindex e).repr x i = B.repr x (e.symm i) := fun i => by
    simp [Basis.repr_reindex]
  simp only [hrep]
  constructor
  · intro hx i
    refine ⟨b0.repr ⟨x, hx⟩ (e.symm i), ?_⟩
    have h' : x = ∑ j, ((b0.repr ⟨x, hx⟩ j : ℤ) : ℚ) • B j := by
      simpa [hB] using hsum ⟨x, hx⟩
    conv_lhs => rw [h']
    rw [Basis.repr_sum_self]
  · intro h
    choose k hk using h
    rw [← B.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : B.repr x i = (k (e i) : ℚ) := by simpa using hk (e i)
    rw [hi, hB, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (b0 i).2

end Lattice

/-! ### Every maximal order of `M_N(ℚ)` is conjugate to `M_N(ℤ)` -/

/-- **Every maximal `ℤ`-order of `M_N(ℚ)` is `g M_N(ℤ) g⁻¹` for some `g ∈ GL_N(ℚ)`.**
`L = Λℤᴺ` is a full lattice, free of rank `N` with basis the columns of `g`;
`Λ ⊆ End(L) = g M_N(ℤ) g⁻¹`, an order, so maximality gives `Λ = End(L)`. -/
theorem exists_conj_intMat {Λ : Subring (MQ N)} (hΛ : IsMaximalOrder Λ) :
    ∃ g : GL (Fin N) ℚ, Λ = (intMat N).map (innerAut g : MQ N →+* MQ N) := by
  classical
  obtain ⟨bQ, hL⟩ := exists_basisQ Λ hΛ.1
  let P : MQ N := (Pi.basisFun ℚ (Fin N)).toMatrix bQ
  let Q : MQ N := bQ.toMatrix (Pi.basisFun ℚ (Fin N))
  let g : GL (Fin N) ℚ :=
    ⟨P, Q, Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hentry : ∀ (M : MQ N) i j, (Q * M * P) i j = bQ.repr (M *ᵥ bQ j) i := by
    intro M i j
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bQ
      (Pi.basisFun ℚ (Fin N)) bQ (Pi.basisFun ℚ (Fin N)) (Matrix.toLin' M)
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h
    rw [h, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  set E := (intMat N).map (innerAut g : MQ N →+* MQ N)
  have hmem : ∀ M, M ∈ E ↔ ∀ j, M *ᵥ bQ j ∈ lat Λ := by
    intro M
    rw [mem_map_innerAut, mem_intMat]
    change (∀ i j, ∃ k : ℤ, (Q * M * P) i j = k) ↔ _
    simp only [hentry, hL]
    exact forall_comm
  have hle : Λ ≤ E := fun M hM => (hmem M).2 fun j =>
    mulVec_mem_lat Λ hM ((hL _).2 fun i => ⟨if j = i then 1 else 0, by
      rw [Basis.repr_self, Finsupp.single_apply]; split_ifs <;> simp⟩)
  have hE : IsOrder E := by
    have := isOrder_map (toRatAlgEquiv (innerAut g)) (isOrder_intMat (N := N))
    exact this
  exact ⟨g, (hΛ.2 E hE hle).symm⟩

/-- Conversely, `M_N(ℤ)` is a maximal order: if `O ⊇ M_N(ℤ)` is an order and `x ∈ O`, then
`∑_k E_{ki} x E_{jk} = x_{ij} · 1 ∈ O` is integral over `ℤ`, so `x_{ij} ∈ ℤ`. -/
theorem isMaximalOrder_intMat : IsMaximalOrder (intMat N) := by
  refine ⟨isOrder_intMat, fun O hO hle => le_antisymm (fun x hx => mem_intMat.2 fun i j => ?_) hle⟩
  have hE : ∀ a b : Fin N, Matrix.single a b (1 : ℚ) ∈ O := fun a b => hle (mem_intMat.2
    fun c d => ⟨if a = c ∧ b = d then 1 else 0, by simp only [Matrix.single_apply]; split_ifs <;> simp⟩)
  have hsc : (∑ k, Matrix.single k i (1 : ℚ) * x * Matrix.single j k 1) =
      algebraMap ℚ (MQ N) (x i j) := by
    simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
    ext a c
    rw [Matrix.sum_apply, Matrix.algebraMap_matrix_apply]
    simp only [Matrix.single_apply]
    by_cases hac : a = c
    · subst hac; simp
    · simp only [hac, ite_false]
      exact Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right_iff]
        intro h
        exact absurd (h.1.symm.trans h.2) hac
  have hmem : algebraMap ℚ (MQ N) (x i j) ∈ O := by
    rw [← hsc]
    exact Subring.sum_mem _ fun k _ => O.mul_mem (O.mul_mem (hE k i) hx) (hE j k)
  let S : Subalgebra ℤ (MQ N) := { O with algebraMap_mem' := fun r => by simp }
  have h1 : IsIntegral ℤ (algebraMap ℚ (MQ N) (x i j)) :=
    IsIntegral.of_mem_of_fg S ((Submodule.fg_iff_addSubgroup_fg _).2 hO.1) _ hmem
  have hinj : Function.Injective ((Algebra.ofId ℚ (MQ N)).restrictScalars ℤ) := by
    intro a c h
    have := congrFun (congrFun h i) i
    simpa [Matrix.algebraMap_matrix_apply] using this
  have h2 : IsIntegral ℤ (x i j) := (isIntegral_algHom_iff _ hinj).1 h1
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact ⟨k, by rw [← hk]; simp⟩

/-- **Maximal orders of `M_N(ℚ)`** are exactly the conjugates `g M_N(ℤ) g⁻¹`, `g ∈ GL_N(ℚ)`. -/
theorem isMaximalOrder_iff {Λ : Subring (MQ N)} :
    IsMaximalOrder Λ ↔ ∃ g : GL (Fin N) ℚ, Λ = (intMat N).map (innerAut g : MQ N →+* MQ N) := by
  refine ⟨exists_conj_intMat, ?_⟩
  rintro ⟨g, rfl⟩
  exact isMaximalOrder_map (toRatAlgEquiv (innerAut g)) isMaximalOrder_intMat

/-! ### Transport along `A ≅ M_N(ℚ)` -/

/-- **All maximal orders are conjugate in a split algebra**: if `A ≅ M_N(ℚ)` as `ℚ`-algebras,
any two maximal orders `Λ₁, Λ₂` of `A` satisfy `Λ₂ = u Λ₁ u⁻¹` for a unit `u` of `A`. -/
theorem maximalOrders_conj_of_algEquiv {A : Type*} [Ring A] [Algebra ℚ A] (e : A ≃ₐ[ℚ] MQ N)
    {Λ₁ Λ₂ : Subring A} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : Aˣ, Λ₂ = Λ₁.map (innerAut u : A →+* A) := by
  obtain ⟨g₁, hg₁⟩ := exists_conj_intMat (isMaximalOrder_map e h₁)
  obtain ⟨g₂, hg₂⟩ := exists_conj_intMat (isMaximalOrder_map e h₂)
  let v : GL (Fin N) ℚ := g₂ * g₁⁻¹
  let u : Aˣ := Units.map (e.symm : MQ N →* A) v
  refine ⟨u, Subring.ext fun x => ?_⟩
  have hu : e (↑u⁻¹ * x * ↑u) = ↑v⁻¹ * e x * ↑v := by
    simp [u, map_mul]
  rw [mem_map_innerAut, ← mem_map_algEquiv e Λ₁, ← mem_map_algEquiv e Λ₂, hg₁, hg₂,
    mem_map_innerAut, mem_map_innerAut, hu]
  simp [v, mul_assoc]

/-- Set form of `maximalOrders_conj_of_algEquiv`: `innerAut u '' Λ₁ = Λ₂`
(the reading of "conjugate" used in `MaximalOrdersInner` / `OrderIsoExtends`). -/
theorem maximalOrders_conj_of_algEquiv' {A : Type*} [Ring A] [Algebra ℚ A] (e : A ≃ₐ[ℚ] MQ N)
    {Λ₁ Λ₂ : Subring A} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : Aˣ, innerAut u '' (Λ₁ : Set A) = Λ₂ := by
  obtain ⟨u, hu⟩ := maximalOrders_conj_of_algEquiv e h₁ h₂
  exact ⟨u, by rw [hu, Subring.coe_map]; rfl⟩

/-! ### `prop:maximal-orders-unique` (1) for split `C` -/

/-- **`prop:maximal-orders-unique` (1), split case** (tex L2617, proof of (1) L2670-2673): if
the rational Clifford algebra `C = Clf q = CliffordAlgebra (-q)` is isomorphic to `M_N(ℚ)` as a
`ℚ`-algebra, then all maximal orders of `C` are conjugate (by a unit of `C`). This covers part (1)
for `r` even with `C` split (`N = 2^{r/2}`); not the non-split `r` even case, and not the `r` odd,
`δ` square case. -/
theorem maximal_orders_unique_split {W : Type*} [AddCommGroup W] [Module ℚ W]
    (q : QuadraticForm ℚ W) (e : Clf q ≃ₐ[ℚ] MQ N) {Λ₁ Λ₂ : Subring (Clf q)}
    (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ :=
  maximalOrders_conj_of_algEquiv' e h₁ h₂

end CliffAuto.Orders.MaximalOrdersMatrix
