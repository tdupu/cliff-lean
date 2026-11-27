import Mathlib
import CliffAuto.BlackBox.ReinerLocalRamified
import CliffAuto.Orders.AlphaStableOrder

/-!
# The local order at a ramified prime, from textbook black boxes (L2700–2702)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique`, proof of part (3), L2700–2702. NIGHT-QUEUE item 84. This file
proves the bundled black box `ReinerLocalGlobal.LocalMaximalRamified` (theorem
`localMaximalRamified`) from the four textbook black boxes of
`CliffAuto.BlackBox.ReinerLocalRamified`:

* `LocalQuaternionMatrix`: `B_p ≅ M_k(D)`, `D` a quaternion division algebra over `ℚ_p`;
* `QuaternionUnramifiedIntegers`: `D ⊇ 𝓞_W`, `W/ℚ_p` unramified quadratic (Reiner 12.8, 14.3);
* `UnramifiedCompositumIntegers`: `𝓞_W ⊗ 𝓞_{F,p}` is unramified quadratic over `𝓞_{F,p}`;
* `UniqueMaximalOrderUnramified`: exactly one maximal order of `D ⊗ F_p` contains it.

## What is proved here (no black box)

* `isZpOrder_map`, `existsUnique_map`: `ℤ_p`-orders, maximal ones, and "exactly one maximal
  order containing `T`" are transported by `ℚ_p`-algebra isomorphisms.
* **Morita lift** (`morita_existsUnique`): for a `ℚ_p`-algebra `Y`, if exactly one maximal
  `ℤ_p`-order of `Y` contains `U`, then exactly one maximal `ℤ_p`-order of `M_k(Y)` contains the
  matrix units and the scalar matrices of `U`. (Orders `Γ ∋ E_ij` correspond to orders of `Y` by
  `Γ ↦ {y | y·1 ∈ Γ}`, `Δ ↦ M_k(Δ)`, since `∑_l E_li M E_jl = M_ij · 1`.)
* **`A_p ≅ M_k(D ⊗_{ℚ_p} F_p)`** (`thetaEquiv`): from `B_p ≅ M_k(D)` and `F ⊗_ℚ B ≅ A`, the map
  `M ↦ ∑ J(M_ij) e_ij` (`e_ij` the images of the matrix units of `M_k(D)`, `J(d ⊗ f) = d·f`) is a
  surjective `ℚ_p`-algebra map between spaces of the same dimension `8k²`, hence bijective.
* The assembly: `R` = image of the matrix units and of `M_k(𝓞_W)`'s scalars, which lies in
  `ℚ_p ⊗ B`; `𝓞_{F,p}` corresponds to the scalars `1 ⊗ 𝓞_{F,p}`.

## Divergences

* As in `ReinerLocalGlobal`: universes `0`, completions `A_p = ℚ_p ⊗_ℚ A`, `ℤ_p`-orders.
* The manuscript takes `Γ_p = M_{m/2}(Γ₀)` inside `M_{m/2}(D) ⊗ K_p`; here the identification
  `A_p ≅ M_k(D ⊗ F_p)` is constructed, and the uniqueness is transported to `A_p`.
* "Unramified ring of integers" is the encoding `IsUnramifiedQuadraticOver` of the black-box file.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
their fidelity to the manuscript has not been reviewed by a human.
-/

namespace CliffAuto.Orders.LocalMaximalRamified

open NumberField Module IsDedekindDomain TensorProduct CliffAuto.BlackBox.Reiner CliffAuto.Orders
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders.MaximalOrdersGC (IsSplitAt)
open Matrix

/-! ### `ℤ_p`-combinations -/

section Comb

variable (p : HeightOneSpectrum (𝓞 ℚ)) {Y : Type*} [Ring Y] [Algebra (p.adicCompletion ℚ) Y]

/-- The `ℤ_p`-combinations of a finite set `s`. -/
def comb (s : Finset Y) : Set Y :=
  {x | ∃ c : Y → p.adicCompletion ℚ, (∀ y, c y ∈ p.adicCompletionIntegers ℚ) ∧
    x = ∑ y ∈ s, c y • y}

variable {p}

theorem zero_mem_comb (s : Finset Y) : (0 : Y) ∈ comb p s :=
  ⟨0, fun _ => zero_mem _, by simp⟩

theorem add_mem_comb {s : Finset Y} {x y : Y} (hx : x ∈ comb p s) (hy : y ∈ comb p s) :
    x + y ∈ comb p s := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨c + d, fun z => add_mem (hc z) (hd z), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_comb {s : Finset Y} {x : Y} {a : p.adicCompletion ℚ}
    (ha : a ∈ p.adicCompletionIntegers ℚ) (hx : x ∈ comb p s) : a • x ∈ comb p s := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun z => a * c z, fun z => mul_mem ha (hc z), by simp [Finset.smul_sum, mul_smul]⟩

theorem mem_comb_of_mem {s : Finset Y} {y : Y} (hy : y ∈ s) : y ∈ comb p s := by
  classical
  refine ⟨fun z => if z = y then 1 else 0, fun z => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [one_mem _, zero_mem _]
  · simp [ite_smul, Finset.sum_ite_eq', hy]

theorem sum_mem_comb {s : Finset Y} {ι : Type*} (t : Finset ι) (f : ι → Y)
    (h : ∀ i ∈ t, f i ∈ comb p s) : ∑ i ∈ t, f i ∈ comb p s :=
  Finset.sum_induction f (· ∈ comb p s) (fun _ _ => add_mem_comb) (zero_mem_comb s) h

theorem comb_trans {s t : Finset Y} {x : Y} (hx : x ∈ comb p t) (h : ∀ z ∈ t, z ∈ comb p s) :
    x ∈ comb p s := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact sum_mem_comb t _ fun z hz => smul_mem_comb (hc z) (h z hz)

theorem map_mem_comb {Y' : Type*} [Ring Y'] [Algebra (p.adicCompletion ℚ) Y'] [DecidableEq Y']
    (f : Y →ₗ[p.adicCompletion ℚ] Y') {s : Finset Y} {x : Y} (hx : x ∈ comb p s) :
    f x ∈ comb p (s.image f) := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [map_sum]
  refine sum_mem_comb s _ fun y hy => ?_
  rw [map_smul]
  exact smul_mem_comb (hc y) (mem_comb_of_mem (Finset.mem_image_of_mem f hy))

end Comb

/-! ### Transport along `ℚ_p`-algebra isomorphisms -/

section Transport

variable {p : HeightOneSpectrum (𝓞 ℚ)} {Y Y' : Type*} [Ring Y] [Algebra (p.adicCompletion ℚ) Y]
  [Ring Y'] [Algebra (p.adicCompletion ℚ) Y']

theorem isZpOrder_map (f : Y ≃ₐ[p.adicCompletion ℚ] Y') {Γ : Subring Y} (h : IsZpOrder p Γ) :
    IsZpOrder p (Γ.map (f : Y →+* Y')) := by
  classical
  obtain ⟨h1, ⟨s, hs⟩, h3⟩ := h
  refine ⟨?_, ⟨s.image f.toLinearMap, ?_⟩, ?_⟩
  · rintro c hc _ ⟨x, hx, rfl⟩
    exact ⟨c • x, h1 c hc x hx, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_comb f.toLinearMap (hs x hx)
  · have : ((Γ.map (f : Y →+* Y') : Subring Y') : Set Y') = f.toLinearMap '' (Γ : Set Y) := by
      ext y; simp [Subring.coe_map]
    rw [this, Submodule.span_image, h3, Submodule.map_top, LinearMap.range_eq_top]
    exact f.surjective

theorem isMaximalZpOrder_map (f : Y ≃ₐ[p.adicCompletion ℚ] Y') {Γ : Subring Y}
    (h : IsMaximalZpOrder p Γ) : IsMaximalZpOrder p (Γ.map (f : Y →+* Y')) := by
  refine ⟨isZpOrder_map f h.1, fun Γ' hΓ' hle => ?_⟩
  have h1 : Γ ≤ Γ'.map (f.symm : Y' →+* Y) := by
    intro x hx; exact ⟨f x, hle ⟨x, hx, rfl⟩, by simp⟩
  have h2 := h.2 _ (isZpOrder_map f.symm hΓ') h1
  rw [← h2]
  ext y; constructor
  · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz

/-- "Exactly one maximal `ℤ_p`-order contains `T`" is transported by isomorphisms. -/
theorem existsUnique_map (f : Y ≃ₐ[p.adicCompletion ℚ] Y') (T : Set Y)
    (h : ∃! Γ : Subring Y, IsMaximalZpOrder p Γ ∧ T ⊆ Γ) :
    ∃! Γ : Subring Y', IsMaximalZpOrder p Γ ∧ f '' T ⊆ Γ := by
  obtain ⟨Γ, ⟨hΓ, hT⟩, hu⟩ := h
  refine ⟨Γ.map (f : Y →+* Y'), ⟨isMaximalZpOrder_map f hΓ, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hT hx, rfl⟩
  · rintro Γ' ⟨hΓ', hT'⟩
    have := hu (Γ'.map (f.symm : Y' →+* Y))
      ⟨isMaximalZpOrder_map f.symm hΓ', fun x hx => ⟨f x, hT' ⟨x, hx, rfl⟩, by simp⟩⟩
    rw [← this]
    ext y; constructor
    · intro hy; exact ⟨f.symm y, ⟨y, hy, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz

end Transport

/-! ### Matrix identities -/

section MatrixId

variable {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_single_diag (a : R) : ∑ l : n, single l l a = scalar n a := by
  ext x y
  simp only [Matrix.sum_apply, single_apply, scalar_apply, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    exact Finset.sum_eq_zero fun l _ => ite_eq_right_iff.2 fun hl => absurd (hl.1.symm.trans hl.2) h

theorem scalar_mul_single (a : R) (i j : n) : scalar n a * single i j (1 : R) = single i j a := by
  ext x y
  rw [scalar_apply, diagonal_mul, single_apply, single_apply]
  split_ifs <;> simp

theorem corner_entry (M : Matrix n n R) (i j : n) :
    ∑ l : n, single l i (1 : R) * M * single j l 1 = scalar n (M i j) := by
  simp only [single_mul_mul_single, one_mul, mul_one]
  exact sum_single_diag _

theorem eq_sum_scalar_mul_single (M : Matrix n n R) :
    M = ∑ i : n, ∑ j : n, scalar n (M i j) * single i j 1 := by
  simp only [scalar_mul_single]
  exact matrix_eq_sum_single M

end MatrixId

/-! ### Morita: maximal orders of `M_k(Y)` containing the matrix units -/

section Morita

variable {p : HeightOneSpectrum (𝓞 ℚ)} {Y : Type*} [Ring Y] [Algebra (p.adicCompletion ℚ) Y]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- `M_n(Δ)`. -/
def matOf (Δ : Subring Y) : Subring (Matrix n n Y) where
  carrier := {M | ∀ i j, M i j ∈ Δ}
  mul_mem' {M N} hM hN i j := by
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Δ.mul_mem (hM i l) (hN l j)
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs
    exacts [Δ.one_mem, Δ.zero_mem]
  add_mem' hM hN i j := Δ.add_mem (hM i j) (hN i j)
  zero_mem' _ _ := Δ.zero_mem
  neg_mem' hM i j := Δ.neg_mem (hM i j)

/-- `{y | y · 1 ∈ Γ}`. -/
def cornerOf (Γ : Subring (Matrix n n Y)) : Subring Y := Γ.comap (scalar n)

/-- The matrix units `E_ij`. -/
def matUnits : Set (Matrix n n Y) := Set.range fun ij : n × n => single ij.1 ij.2 (1 : Y)

theorem scalar_mem_matOf {Δ : Subring Y} {y : Y} (hy : y ∈ Δ) : scalar n y ∈ matOf (n := n) Δ :=
  fun a b => by
    rw [scalar_apply, diagonal_apply]
    split_ifs
    exacts [hy, Δ.zero_mem]

theorem matUnits_subset_matOf (Δ : Subring Y) :
    (matUnits : Set (Matrix n n Y)) ⊆ (matOf (n := n) Δ : Set (Matrix n n Y)) := by
  rintro _ ⟨⟨i, j⟩, rfl⟩ a b
  show single i j (1 : Y) a b ∈ Δ
  rw [single_apply]
  split_ifs
  exacts [Δ.one_mem, Δ.zero_mem]

theorem scalar_mem_of_mem {Γ : Subring (Matrix n n Y)} (hE : (matUnits : Set (Matrix n n Y)) ⊆ Γ)
    {M : Matrix n n Y} (hM : M ∈ Γ) (i j : n) : scalar n (M i j) ∈ Γ := by
  rw [← corner_entry]
  exact Subring.sum_mem _ fun l _ =>
    Γ.mul_mem (Γ.mul_mem (hE ⟨(l, i), rfl⟩) hM) (hE ⟨(j, l), rfl⟩)

theorem matOf_cornerOf {Γ : Subring (Matrix n n Y)} (hE : (matUnits : Set (Matrix n n Y)) ⊆ Γ) :
    matOf (cornerOf Γ) = Γ := by
  ext M
  constructor
  · intro h
    rw [eq_sum_scalar_mul_single M]
    exact Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ =>
      Γ.mul_mem (h i j) (hE ⟨(i, j), rfl⟩)
  · intro hM i j
    exact scalar_mem_of_mem hE hM i j

theorem cornerOf_matOf (i0 : n) (Δ : Subring Y) : cornerOf (matOf (n := n) Δ) = Δ := by
  ext y
  constructor
  · intro h
    have := (show ∀ i j, (scalar n y) i j ∈ Δ from h) i0 i0
    simpa [scalar_apply] using this
  · intro hy
    exact scalar_mem_matOf hy

theorem isZpOrder_matOf {Δ : Subring Y} (h : IsZpOrder p Δ) : IsZpOrder p (matOf (n := n) Δ) := by
  classical
  obtain ⟨h1, ⟨s, hs⟩, h3⟩ := h
  refine ⟨fun c hc M hM i j => h1 c hc _ (hM i j), ?_, ?_⟩
  · let s' : Finset (Matrix n n Y) := Finset.univ.biUnion fun ij : n × n =>
      s.image (singleLinearMap (R := p.adicCompletion ℚ) ij.1 ij.2)
    refine ⟨s', fun M hM => (?_ : M ∈ comb p s')⟩
    rw [matrix_eq_sum_single M]
    refine sum_mem_comb _ _ fun i _ => sum_mem_comb _ _ fun j _ => ?_
    have := map_mem_comb (singleLinearMap (R := p.adicCompletion ℚ) i j) (hs _ (hM i j))
    exact comb_trans this fun z hz =>
      mem_comb_of_mem (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hz⟩)
  · rw [eq_top_iff]
    rintro M -
    rw [matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have hmem : M i j ∈ Submodule.span (p.adicCompletion ℚ) (Δ : Set Y) := by rw [h3]; trivial
    have := Submodule.mem_map_of_mem (f := singleLinearMap (R := p.adicCompletion ℚ) i j) hmem
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨y, hy, rfl⟩
    exact fun a b => by
      change single i j y a b ∈ Δ
      rw [single_apply]
      split_ifs
      exacts [hy, Δ.zero_mem]

theorem isZpOrder_cornerOf (i0 : n) {Γ : Subring (Matrix n n Y)}
    (hE : (matUnits : Set (Matrix n n Y)) ⊆ Γ) (h : IsZpOrder p Γ) : IsZpOrder p (cornerOf Γ) := by
  classical
  obtain ⟨h1, ⟨s, hs⟩, h3⟩ := h
  have he : ∀ y : Y, entryLinearMap (p.adicCompletion ℚ) Y i0 i0 (scalar n y) = y := by
    intro y; simp [scalar_apply]
  refine ⟨fun c hc y hy => ?_, ⟨s.image (entryLinearMap (p.adicCompletion ℚ) Y i0 i0),
    fun y hy => (?_ : y ∈ comb p _)⟩, ?_⟩
  · change scalar n (c • y) ∈ Γ
    have : scalar n (c • y) = c • scalar n y := by
      ext a b; by_cases h : a = b <;> simp [scalar_apply, h]
    rw [this]; exact h1 c hc _ hy
  · have := map_mem_comb (entryLinearMap (p.adicCompletion ℚ) Y i0 i0) (hs _ hy)
    rwa [he] at this
  · rw [eq_top_iff]
    rintro y -
    have hmem : scalar n y ∈ Submodule.span (p.adicCompletion ℚ) (Γ : Set (Matrix n n Y)) := by
      rw [h3]; trivial
    have := Submodule.mem_map_of_mem (f := entryLinearMap (p.adicCompletion ℚ) Y i0 i0) hmem
    rw [Submodule.map_span, he] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨M, hM, rfl⟩
    exact scalar_mem_of_mem hE hM i0 i0

/-- **Morita lift of uniqueness.** If exactly one maximal `ℤ_p`-order of `Y` contains `U`, then
exactly one maximal `ℤ_p`-order of `M_n(Y)` contains the matrix units and the scalars `u · 1`,
`u ∈ U`. -/
theorem morita_existsUnique (i0 : n) (U : Set Y)
    (h : ∃! Δ : Subring Y, IsMaximalZpOrder p Δ ∧ U ⊆ Δ) :
    ∃! Γ : Subring (Matrix n n Y), IsMaximalZpOrder p Γ ∧
      (matUnits : Set (Matrix n n Y)) ∪ scalar n '' U ⊆ Γ := by
  obtain ⟨Δ, ⟨hΔ, hU⟩, hu⟩ := h
  refine ⟨matOf Δ, ⟨⟨isZpOrder_matOf hΔ.1, fun Γ' hΓ' hle => ?_⟩, ?_⟩, fun Γ' hΓ' => ?_⟩
  · have hE' : (matUnits : Set (Matrix n n Y)) ⊆ Γ' := fun x hx => hle (matUnits_subset_matOf Δ hx)
    have h1 : Δ ≤ cornerOf Γ' := fun y hy => hle (scalar_mem_matOf hy)
    have := hΔ.2 _ (isZpOrder_cornerOf i0 hE' hΓ') h1
    rw [← matOf_cornerOf hE', this]
  · rintro _ (hx | ⟨u, hu', rfl⟩)
    · exact matUnits_subset_matOf Δ hx
    · exact scalar_mem_matOf (hU hu')
  · obtain ⟨hΓ', hT⟩ := hΓ'
    have hE' : (matUnits : Set (Matrix n n Y)) ⊆ Γ' := fun x hx => hT (Or.inl hx)
    have hmax : IsMaximalZpOrder p (cornerOf Γ') := by
      refine ⟨isZpOrder_cornerOf i0 hE' hΓ'.1, fun Δ' hΔ' hle => ?_⟩
      have h1 : Γ' ≤ matOf Δ' := fun M hM i j => hle (scalar_mem_of_mem hE' hM i j)
      have := hΓ'.2 _ (isZpOrder_matOf hΔ') h1
      rw [← cornerOf_matOf i0 Δ', this]
    have hU' : U ⊆ cornerOf Γ' := fun u hu' => hT (Or.inr ⟨u, hu', rfl⟩)
    rw [← matOf_cornerOf hE', hu _ ⟨hmax, hU'⟩]

end Morita

/-! ### `A_p ≅ M_k(D ⊗_{ℚ_p} F_p)` -/

section Iso

variable (p : HeightOneSpectrum (𝓞 ℚ)) (F : Type) [Field F] [NumberField F] (A : Type) [Ring A]
  [Algebra ℚ A] [Algebra F A] [IsScalarTower ℚ F A]

/-- `F_p → A_p`. -/
noncomputable def jF : Loc F p →ₐ[p.adicCompletion ℚ] Loc A p :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom ℚ F A)

theorem jF_tmul (c : p.adicCompletion ℚ) (f : F) :
    jF p F A (c ⊗ₜ f) = c ⊗ₜ algebraMap F A f := by
  simp [jF]

theorem jF_comm (y : Loc F p) (z : Loc A p) : jF p F A y * z = z * jF p F A y := by
  induction y using TensorProduct.inductionOn with
  | tmul c f =>
    induction z using TensorProduct.inductionOn with
    | tmul c' a =>
      rw [jF_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm c c', Algebra.commutes]
    | add z w hz hw => rw [mul_add, add_mul, hz, hw]
  | add y y' hy hy' => rw [map_add, add_mul, mul_add, hy, hy']

variable {A} (B : Subalgebra ℚ A)

/-- `B_p → A_p`. -/
noncomputable def ιB : Loc B p →ₐ[p.adicCompletion ℚ] Loc A p :=
  Algebra.TensorProduct.map (AlgHom.id _ _) B.val

theorem ιB_mem_span (z : Loc B p) : ιB p B z ∈ Submodule.span (p.adicCompletion ℚ)
    ((fun x : B => (1 : p.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) '' Set.univ) := by
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    have : ιB p B (c ⊗ₜ b) = c • ((1 : p.adicCompletion ℚ) ⊗ₜ[ℚ] (b : A)) := by
      simp [ιB, TensorProduct.smul_tmul']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, trivial, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- `A_p` is generated by `B_p` and `F_p` when `F ⊗_ℚ B → A` is onto. -/
theorem mem_of_gen (hbij : Function.Bijective (AlgHom.liftEquiv ℚ F B A B.val))
    (S : Subalgebra (p.adicCompletion ℚ) (Loc A p)) (hB : ∀ z, ιB p B z ∈ S)
    (hF : ∀ y, jF p F A y ∈ S) (x : Loc A p) : x ∈ S := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    obtain ⟨t, rfl⟩ := hbij.2 a
    induction t using TensorProduct.inductionOn with
    | tmul f b =>
      have : c ⊗ₜ[ℚ] (AlgHom.liftEquiv ℚ F B A B.val (f ⊗ₜ b)) =
          jF p F A (c ⊗ₜ f) * ιB p B (1 ⊗ₜ b) := by
        simp [ιB, jF, Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul]
      rw [this]
      exact mul_mem (hF _) (hB _)
    | add t t' ht ht' => rw [map_add, TensorProduct.tmul_add]; exact add_mem ht ht'
  | add x y hx hy => exact add_mem hx hy

variable {D : Type} [DivisionRing D] [Algebra (p.adicCompletion ℚ) D] {k : ℕ}
  (φ : Loc B p ≃ₐ[p.adicCompletion ℚ] Matrix (Fin k) (Fin k) D)

/-- `d ↦ d · 1 ∈ M_k(D)`. -/
noncomputable def scalarAlg : D →ₐ[p.adicCompletion ℚ] Matrix (Fin k) (Fin k) D :=
  (Matrix.diagonalAlgHom (R := p.adicCompletion ℚ)).comp
    (Pi.constAlgHom (R := p.adicCompletion ℚ) (Fin k) D)

theorem scalarAlg_apply (d : D) : scalarAlg p (k := k) d = scalar (Fin k) d := by
  simp [scalarAlg, scalar_apply]

/-- `D → A_p`, `d ↦ ι φ⁻¹ (d · 1)`. -/
noncomputable def jD : D →ₐ[p.adicCompletion ℚ] Loc A p :=
  (ιB p B).comp (φ.symm.toAlgHom.comp (scalarAlg p))

/-- `J : D ⊗_{ℚ_p} F_p → A_p`. -/
noncomputable def bigJ :
    D ⊗[p.adicCompletion ℚ] Loc F p →ₐ[p.adicCompletion ℚ] Loc A p :=
  Algebra.TensorProduct.lift (jD p B φ) (jF p F A) (fun _ y => (jF_comm p F A y _).symm)

/-- The matrix units: `M_k(ℚ_p) → A_p`. -/
noncomputable def eU : Matrix (Fin k) (Fin k) (p.adicCompletion ℚ) →ₐ[p.adicCompletion ℚ] Loc A p :=
  (ιB p B).comp (φ.symm.toAlgHom.comp (Algebra.ofId (p.adicCompletion ℚ) D).mapMatrix)

theorem scalar_commute_map (d : D) (M : Matrix (Fin k) (Fin k) (p.adicCompletion ℚ)) :
    Commute (scalar (Fin k) d) (M.map (algebraMap (p.adicCompletion ℚ) D)) := by
  show scalar (Fin k) d * _ = _ * scalar (Fin k) d
  ext i j
  rw [scalar_apply, diagonal_mul, mul_diagonal, Matrix.map_apply]
  exact (Algebra.commutes _ _).symm

theorem bigJ_comm (y : D ⊗[p.adicCompletion ℚ] Loc F p) (M : Matrix (Fin k) (Fin k) (p.adicCompletion ℚ)) :
    Commute (bigJ p F B φ y) (eU p B φ M) := by
  induction y using TensorProduct.inductionOn with
  | tmul d f =>
    rw [show bigJ p F B φ (d ⊗ₜ f) = jD p B φ d * jF p F A f from
      Algebra.TensorProduct.lift_tmul _ _ _ _ _]
    refine Commute.mul_left ?_ ?_
    · have e1 : jD p B φ d = ιB p B (φ.symm (scalar (Fin k) d)) := by
        simp [jD, scalarAlg_apply]
      have e2 : eU p B φ M = ιB p B (φ.symm (M.map (algebraMap (p.adicCompletion ℚ) D))) := rfl
      rw [e1, e2]
      exact ((scalar_commute_map p d M).map φ.symm).map (ιB p B)
    · exact jF_comm p F A f _
  | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- `Θ : M_k(D ⊗_{ℚ_p} F_p) → A_p`, `M ↦ ∑ J(M_ij) e_ij`. -/
noncomputable def theta :
    Matrix (Fin k) (Fin k) (D ⊗[p.adicCompletion ℚ] Loc F p) →ₐ[p.adicCompletion ℚ] Loc A p :=
  (Algebra.TensorProduct.lift (bigJ p F B φ) (eU p B φ) (bigJ_comm p F B φ)).comp
    (matrixEquivTensor (Fin k) (p.adicCompletion ℚ) (D ⊗[p.adicCompletion ℚ] Loc F p)).toAlgHom

theorem theta_single (i j : Fin k) :
    theta p F B φ (single i j 1) = ιB p B (φ.symm (single i j 1)) := by
  simp [theta, eU, Algebra.TensorProduct.lift_tmul]

theorem theta_scalar (y : D ⊗[p.adicCompletion ℚ] Loc F p) :
    theta p F B φ (scalar (Fin k) y) = bigJ p F B φ y := by
  have h : scalar (Fin k) y =
      (matrixEquivTensor (Fin k) (p.adicCompletion ℚ) (D ⊗[p.adicCompletion ℚ] Loc F p)).symm
        (y ⊗ₜ 1) := by
    rw [matrixEquivTensor_apply_symm]
    ext a b; by_cases h : a = b <;>
      simp [scalar_apply, h, ← Algebra.TensorProduct.one_def]
  have h2 : (matrixEquivTensor (Fin k) (p.adicCompletion ℚ) (D ⊗[p.adicCompletion ℚ] Loc F p))
      (scalar (Fin k) y) = y ⊗ₜ 1 := by rw [h, AlgEquiv.apply_symm_apply]
  show (Algebra.TensorProduct.lift (bigJ p F B φ) (eU p B φ) (bigJ_comm p F B φ))
    ((matrixEquivTensor (Fin k) (p.adicCompletion ℚ) (D ⊗[p.adicCompletion ℚ] Loc F p))
      (scalar (Fin k) y)) = _
  rw [h2, show (Algebra.TensorProduct.lift (bigJ p F B φ) (eU p B φ) (bigJ_comm p F B φ)) (y ⊗ₜ 1) =
    bigJ p F B φ y * eU p B φ 1 from Algebra.TensorProduct.lift_tmul _ _ _ _ _, map_one, mul_one]

theorem bigJ_tmul (d : D) (y : Loc F p) :
    bigJ p F B φ (d ⊗ₜ y) = jD p B φ d * jF p F A y :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem bigJ_tmul_one (d : D) : bigJ p F B φ (d ⊗ₜ 1) = ιB p B (φ.symm (scalar (Fin k) d)) := by
  rw [bigJ_tmul, map_one, mul_one]
  simp [jD, scalarAlg_apply]

theorem bigJ_one_tmul (y : Loc F p) : bigJ p F B φ (1 ⊗ₜ y) = jF p F A y := by
  rw [bigJ_tmul, map_one, one_mul]

theorem theta_surjective (hbij : Function.Bijective (AlgHom.liftEquiv ℚ F B A B.val)) :
    Function.Surjective (theta p F B φ) := by
  intro x
  have : x ∈ (theta p F B φ).range := by
    refine mem_of_gen p F B hbij _ (fun z => ?_) (fun y => ?_) x
    · set N : Matrix (Fin k) (Fin k) D := φ z
      rw [← φ.symm_apply_apply z, eq_sum_scalar_mul_single (φ z)]
      simp only [map_sum, map_mul]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
      refine Subalgebra.mul_mem _ ?_ ?_
      · exact (AlgHom.mem_range _).2 ⟨scalar (Fin k) (N i j ⊗ₜ 1), by rw [theta_scalar, bigJ_tmul_one]⟩
      · exact (AlgHom.mem_range _).2 ⟨single i j 1, theta_single p F B φ i j⟩
    · exact (AlgHom.mem_range _).2 ⟨scalar (Fin k) (1 ⊗ₜ y), by rw [theta_scalar, bigJ_one_tmul]⟩
  obtain ⟨M, hM⟩ := this
  exact ⟨M, hM⟩

end Iso

/-! ### The main theorem -/

section Main

/-- **`LocalMaximalRamified` from textbook black boxes** (auto tex L2700–2702). The bundled
black box `ReinerLocalGlobal.LocalMaximalRamified` follows from `LocalQuaternionMatrix`,
`QuaternionUnramifiedIntegers`, `UnramifiedCompositumIntegers` and
`UniqueMaximalOrderUnramified`; the Morita lift and the identification
`A_p ≅ M_k(D ⊗_{ℚ_p} F_p)` are proved. -/
theorem localMaximalRamified (h1 : LocalQuaternionMatrix) (h2 : QuaternionUnramifiedIntegers)
    (h3 : UnramifiedCompositumIntegers) (h4 : UniqueMaximalOrderUnramified) :
    LocalMaximalRamified := by
  intro F _ _ A _ _ _ _ B _ _ _ hF hop hbij p hram hns
  obtain ⟨D, _, _, _, _, hD4, k, ⟨φ⟩⟩ := h1 B hop p hns
  obtain ⟨S, hS⟩ := h2 p D hD4
  obtain ⟨Δ, ⟨hΔ, hle⟩, hu⟩ := h4 F hF p hram D hD4 _ (h3 F hF p hram D hD4 S hS)
  set Y := D ⊗[p.adicCompletion ℚ] Loc F p
  set incR : Loc F p →ₐ[p.adicCompletion ℚ] Y := Algebra.TensorProduct.includeRight
  set incL : D →+* Y := Algebra.TensorProduct.includeLeftRingHom
  set A1 : Set Y := (S.map incL : Set Y)
  set A2 : Set Y := ((intsLoc p F).map incR.toRingHom : Set Y)
  have hU : ∃! Δ : Subring Y, IsMaximalZpOrder p Δ ∧ A1 ∪ A2 ⊆ Δ :=
    ⟨Δ, ⟨hΔ, Subring.closure_le.1 hle⟩,
      fun Δ' hΔ' => hu Δ' ⟨hΔ'.1, Subring.closure_le.2 hΔ'.2⟩⟩
  -- dimensions and `k ≠ 0`
  have : Module.Finite ℚ A := Module.Finite.of_surjective
    ((AlgHom.liftEquiv ℚ F B A B.val).restrictScalars ℚ).toLinearMap hbij.2
  have hB : finrank ℚ B = k * k * 4 := by
    rw [← Module.finrank_baseChange (R := p.adicCompletion ℚ), φ.toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, hD4]
  have hA : finrank ℚ A = 2 * finrank ℚ B := by
    rw [← (LinearEquiv.ofBijective ((AlgHom.liftEquiv ℚ F B A B.val).restrictScalars ℚ).toLinearMap
      hbij).finrank_eq, Module.finrank_tensorProduct, hF]
  have hk : k ≠ 0 := by
    rintro rfl
    have := Module.finrank_pos (R := ℚ) (M := B)
    omega
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hdim : finrank (p.adicCompletion ℚ) (Matrix (Fin k) (Fin k) Y) =
      finrank (p.adicCompletion ℚ) (Loc A p) := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_tensorProduct,
      Module.finrank_baseChange, Module.finrank_baseChange, hA, hB, hD4, hF]
    ring
  have hsurj := theta_surjective p F B φ hbij
  have hinj : Function.Injective (theta p F B φ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (theta p F B φ).toLinearMap)).2 hsurj
  let Θ := AlgEquiv.ofBijective (theta p F B φ) ⟨hinj, hsurj⟩
  have hX := existsUnique_map Θ _ (morita_existsUnique i0 (A1 ∪ A2) hU)
  -- the set `R`
  refine ⟨Θ '' ((matUnits : Set (Matrix (Fin k) (Fin k) Y)) ∪ scalar (Fin k) '' A1), ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    rcases hM with ⟨⟨i, j⟩, rfl⟩ | ⟨_, ⟨s, -, rfl⟩, rfl⟩
    · change theta p F B φ (single i j 1) ∈ _
      rw [theta_single]; exact ιB_mem_span p B _
    · change theta p F B φ (scalar (Fin k) (incL s)) ∈ _
      rw [theta_scalar]
      change bigJ p F B φ (s ⊗ₜ 1) ∈ _
      rw [bigJ_tmul_one]; exact ιB_mem_span p B _
  · have hA2 : Θ '' (scalar (Fin k) '' A2) = (compRing p (intsIn F A) : Set (Loc A p)) := by
      have hc : (intsLoc p F).map (jF p F A : Loc F p →+* Loc A p) = compRing p (intsIn F A) := by
        unfold intsLoc compRing
        rw [RingHom.map_closure]
        congr 1
        ext y; constructor
        · rintro ⟨_, ⟨c, hc, x, ⟨o, rfl⟩, rfl⟩, rfl⟩
          exact ⟨c, hc, _, ⟨o, rfl⟩, by simp [jF]⟩
        · rintro ⟨c, hc, _, ⟨o, rfl⟩, rfl⟩
          exact ⟨_, ⟨c, hc, _, ⟨o, rfl⟩, rfl⟩, by simp [jF]⟩
      rw [← hc]
      ext x; constructor
      · rintro ⟨_, ⟨_, ⟨o, ho, rfl⟩, rfl⟩, rfl⟩
        refine ⟨o, ho, ?_⟩
        change _ = theta p F B φ (scalar (Fin k) (incR o))
        rw [theta_scalar]
        exact (bigJ_one_tmul p F B φ o).symm
      · rintro ⟨o, ho, rfl⟩
        refine ⟨_, ⟨_, ⟨o, ho, rfl⟩, rfl⟩, ?_⟩
        change theta p F B φ (scalar (Fin k) (incR o)) = _
        rw [theta_scalar]
        exact bigJ_one_tmul p F B φ o
    have hset : Θ '' ((matUnits : Set (Matrix (Fin k) (Fin k) Y)) ∪ scalar (Fin k) '' (A1 ∪ A2)) =
        Θ '' ((matUnits : Set (Matrix (Fin k) (Fin k) Y)) ∪ scalar (Fin k) '' A1) ∪
          (compRing p (intsIn F A) : Set (Loc A p)) := by
      rw [← hA2, ← Set.image_union, Set.image_union (scalar (Fin k)), Set.union_assoc]
    obtain ⟨Γ, ⟨hΓ, hsub⟩, hu'⟩ := hX
    refine ⟨Γ, ⟨hΓ, ?_⟩, fun Γ' hΓ' => hu' Γ' ⟨hΓ'.1, ?_⟩⟩
    · rw [Subring.closure_le, ← hset]; exact hsub
    · rw [hset]; exact Subring.closure_le.1 hΓ'.2

end Main

/-- **The `α`-stable maximal order with the split black boxes** (`prop:maximal-orders-unique`,
proof of (3), auto tex L2696–2704): `AlphaStableOrder.cliffordAlphaStableMaximalOrder` with
`LocalMaximalRamified` replaced by the four textbook black boxes of
`BlackBox.ReinerLocalRamified`. -/
theorem cliffordAlphaStableMaximalOrder (hZ : MaximalOrdersOverCentre.{0, 0})
    (hME : MaximalOrderExists) (hSAE : SplitAlmostEverywhere) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport) :
    CliffAuto.BlackBox.ReinerLocal.CliffordAlphaStableMaximalOrder.{0, 0} :=
  AlphaStableOrder.cliffordAlphaStableMaximalOrder hZ hME hSAE hMLM hLG hA
    (localMaximalRamified h1 h2 h3 h4) hSupp

end CliffAuto.Orders.LocalMaximalRamified
