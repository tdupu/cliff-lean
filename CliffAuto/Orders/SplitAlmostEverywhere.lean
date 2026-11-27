import Mathlib
import CliffAuto.Orders.MaximalOrdersGC
import CliffAuto.Clifford.CSA2
import CliffAuto.Orders.MaximalOrdersFinal

/-!
# `C₊` is split at almost all primes (eliminating the black box `SplitAlmostEverywhere`)

NIGHT-QUEUE item 90. Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique`, proof of part (3), L2696–2704 ("for almost all `p`", L2701).

The black box `ReinerLocalGlobal.SplitAlmostEverywhere` ("a central simple `ℚ`-algebra splits at
almost all `p`") had exactly one use: `B = C₊ = Clf(q)₊` in
`AlphaStableOrder.cliffordAlphaStableMaximalOrder`. This file proves that instance outright, with
no black box, by the route via quaternion algebras:

* `isQuatTensor_even` (`Clifford/CSA2`, the corollary after `lem:decomposition`, L2159–2174):
  for `r = 2k + 1`, `C₊` is a tensor product of `k` quaternion algebras `Clf(U, q_U)` with
  `e₁² = α`, `e₂² = β`, `α, β ∈ ℚˣ`.
* `padic_sum_sq`: for `p` odd and `p ∤ ABN`, `A y² + B z² = N` is solvable in `ℚ_p`
  (Chevalley–Warning over `𝔽_p` via `FiniteField.exists_root_sum_quadratic`, then Hensel's lemma
  `hensels_lemma` in `ℤ_p`); `adic_sum_sq` transports it to `p.adicCompletion ℚ` along Mathlib's
  `Rat.HeightOneSpectrum.adicCompletion.padicEquiv`.
* `splitData_quat`: if `α y² + β z² = 1` in a field `F ⊇ ℚ`, an explicit algebra map
  `Clf(U, q_U) → M₂(F)` (`e₁ ↦ αy·u − z·v`, `e₂ ↦ βz·u + y·v` with `u = diag(1, −1)`,
  `v = [[0, αβ], [1, 0]]`) has image spanning `M₂(F)`, hence `F ⊗ Clf(U, q_U) ≅ M₂(F)`.
* `SplitData.tensor`: Kronecker products glue split data of `C` and `B` into split data of
  `C ⊗ B`; `SplitData.algEquiv`: split data give `F ⊗_ℚ A ≅ M_ι(F)` by a dimension count.
* `splitAlmostEverywhere_of_isQuatTensor`, `even_splitAlmostEverywhere`: the exceptional primes
  divide an explicit nonzero integer (`2 · ∏` numerators and denominators of the `α`'s, `β`'s).

Consumers: `cliffordAlphaStableMaximalOrder'` (a verbatim copy of
`AlphaStableOrder.cliffordAlphaStableMaximalOrder` with the one `hSAE` use replaced by
`even_splitAlmostEverywhere`), `cliffordAlphaStableMaximalOrder''` (the same for
`LocalMaximalRamified.cliffordAlphaStableMaximalOrder`), and `maximal_orders_unique_part3`,
`iso_implies_conj_iff` (the corresponding theorems of `MaximalOrdersFinal` without the hypothesis
`SplitAlmostEverywhere`; all other textbook black boxes are unchanged).

## Divergences

* The general black box (every central simple `ℚ`-algebra) is NOT proved; only its instance for
  the algebras actually used (tensor products of quaternion algebras, in particular `C₊` for an
  orthogonal basis of odd length with nonzero values). No new black box is introduced.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.SplitAlmostEverywhere

open Polynomial

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- Over `𝔽_p` (`p` odd), `A y² + B z² = N` has a solution when `A, B ≠ 0`. -/
theorem zmod_sum_sq (hp2 : p ≠ 2) {A B N : ZMod p} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ y z : ZMod p, A * y ^ 2 + B * z ^ 2 = N := by
  have hf : degree (C A * X ^ 2) = 2 := by rw [degree_C_mul_X_pow 2 hA]; rfl
  have hg : degree (C B * X ^ 2 - C N) = 2 := by
    rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hB]; decide), degree_C_mul_X_pow 2 hB]; rfl
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]; exact Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  obtain ⟨y, z, h⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
  refine ⟨y, z, ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub] at h
  linear_combination h

/-- Hensel step: if `A y₀² + B z₀² ≡ N (p)` with `p ∤ 2 A y₀`, then `A y² + B z₀² = N` in `ℤ_p`. -/
theorem padicInt_lift {A B N Y Z : ℤ} (hdiv : (p : ℤ) ∣ A * Y ^ 2 + B * Z ^ 2 - N)
    (hnd : ¬ (p : ℤ) ∣ 2 * A * Y) :
    ∃ y : ℤ_[p], (A : ℤ_[p]) * y ^ 2 + B * (Z : ℤ_[p]) ^ 2 = N := by
  let F : ℤ[X] := C A * X ^ 2 + C (B * Z ^ 2 - N)
  have h1 : F.aeval (Y : ℤ_[p]) = ((A * Y ^ 2 + B * Z ^ 2 - N : ℤ) : ℤ_[p]) := by
    simp [F]; ring
  have h2 : (derivative F).aeval (Y : ℤ_[p]) = ((2 * A * Y : ℤ) : ℤ_[p]) := by
    rw [derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow]
    simp only [map_mul, map_pow, aeval_X, Nat.cast_ofNat, map_ofNat, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast; ring
  have hn1 : ‖F.aeval (Y : ℤ_[p])‖ < 1 := by
    rw [h1, PadicInt.norm_int_lt_one_iff_dvd]; exact hdiv
  have hn2 : ‖(derivative F).aeval (Y : ℤ_[p])‖ = 1 := by
    rw [h2]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hnd ?_)
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mp h
  obtain ⟨y, hy, -⟩ := hensels_lemma (F := F) (a := (Y : ℤ_[p])) (by rw [hn2]; simpa using hn1)
  refine ⟨y, ?_⟩
  simp [F] at hy
  linear_combination hy

/-- For `p` odd and `p ∤ A B N`, `A y² + B z² = N` has a solution in `ℚ_p`. -/
theorem padic_sum_sq (hp2 : p ≠ 2) {A B N : ℤ} (hA : ¬ (p : ℤ) ∣ A) (hB : ¬ (p : ℤ) ∣ B)
    (hN : ¬ (p : ℤ) ∣ N) : ∃ y z : ℚ_[p], (A : ℚ_[p]) * y ^ 2 + B * z ^ 2 = N := by
  have hA' : (A : ZMod p) ≠ 0 := fun h => hA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h)
  have hB' : (B : ZMod p) ≠ 0 := fun h => hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
  obtain ⟨y0, z0, h0⟩ := zmod_sum_sq hp2 hA' hB' (N := (N : ZMod p))
  have hp2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp h)
    have := hp.out.two_le; omega
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  -- integer representatives
  set Y : ℤ := (y0.val : ℤ)
  set Z : ℤ := (z0.val : ℤ)
  have hdiv : (p : ℤ) ∣ A * Y ^ 2 + B * Z ^ 2 - N := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [Y, Z, ZMod.natCast_val, ZMod.cast_id', id]
    rw [h0, sub_self]
  by_cases hy0 : y0 = 0
  · -- then `B z₀² = N`, so `z₀ ≠ 0`; swap the roles of `y` and `z`
    have hz0 : z0 ≠ 0 := by
      rintro rfl
      apply hN; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [← h0, hy0]; ring
    have hdiv' : (p : ℤ) ∣ B * Z ^ 2 + A * Y ^ 2 - N := by
      have := hdiv; ring_nf at this ⊢; exact this
    have hnd : ¬ (p : ℤ) ∣ 2 * B * Z := by
      intro h
      rcases hprime.dvd_or_dvd h with h | h
      · rcases hprime.dvd_or_dvd h with h | h
        exacts [hp2' h, hB h]
      · apply hz0
        have : ((Z : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Z p).mpr h
        simpa [Z] using this
    obtain ⟨z, hz⟩ := padicInt_lift hdiv' hnd
    refine ⟨(Y : ℚ_[p]), (z : ℚ_[p]), ?_⟩
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
    push_cast at this
    linear_combination this
  · have hnd : ¬ (p : ℤ) ∣ 2 * A * Y := by
      intro h
      rcases hprime.dvd_or_dvd h with h | h
      · rcases hprime.dvd_or_dvd h with h | h
        exacts [hp2' h, hA h]
      · apply hy0
        have : ((Y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y p).mpr h
        simpa [Y] using this
    obtain ⟨y, hy⟩ := padicInt_lift hdiv hnd
    refine ⟨(y : ℚ_[p]), (Z : ℚ_[p]), ?_⟩
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hy
    push_cast at this
    linear_combination this

end Padic

section Adic

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- The rational prime `p_v` of a prime `v` of `𝓞_ℚ`, as an integer. -/
noncomputable abbrev primeOf (v : HeightOneSpectrum (𝓞 ℚ)) : ℤ := ((primesEquiv v : ℕ) : ℤ)

/-- For `M ≠ 0`, only finitely many primes `v` have `p_v ∣ M`. -/
theorem finite_dvd {M : ℤ} (hM : M ≠ 0) :
    {v : HeightOneSpectrum (𝓞 ℚ) | primeOf v ∣ M}.Finite := by
  have h1 : {p : Nat.Primes | (p : ℕ) ∈ Nat.divisors M.natAbs}.Finite :=
    (Nat.divisors M.natAbs).finite_toSet.preimage Nat.Primes.coe_nat_injective.injOn
  refine (h1.preimage (primesEquiv (R := 𝓞 ℚ)).injective.injOn).subset fun v hv => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Nat.mem_divisors] at hv ⊢
  exact ⟨Int.natCast_dvd.mp hv, Int.natAbs_ne_zero.mpr hM⟩

/-- The integer whose prime divisors are excluded for the pair `(α, β)`. -/
def badInt (α β : ℚ) : ℤ := 2 * (α.num * β.den) * (β.num * α.den) * (α.den * β.den)

theorem badInt_ne_zero {α β : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0) : badInt α β ≠ 0 := by
  unfold badInt
  have := Rat.num_ne_zero.mpr hα; have := Rat.num_ne_zero.mpr hβ
  have := α.den_nz; have := β.den_nz
  positivity

/-- **`α y² + β z² = 1` is solvable in `ℚ_v`** for `p_v ∤ 2 · num · den`. -/
theorem adic_sum_sq (v : HeightOneSpectrum (𝓞 ℚ)) {α β : ℚ}
    (hv : ¬ primeOf v ∣ badInt α β) :
    ∃ y z : v.adicCompletion ℚ, (α : v.adicCompletion ℚ) * y ^ 2 + β * z ^ 2 = 1 := by
  set p : ℕ := ((primesEquiv v : Nat.Primes) : ℕ)
  have : Fact p.Prime := ⟨(primesEquiv v).2⟩
  set A : ℤ := α.num * β.den
  set B : ℤ := β.num * α.den
  set N : ℤ := α.den * β.den
  have hb : badInt α β = 2 * A * B * N := rfl
  rw [hb] at hv
  have hp2 : p ≠ 2 := by
    rintro h; apply hv
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by simp only [primeOf, p] at h ⊢; rw [h]; norm_num) _) _) _
  have hA : ¬ (p : ℤ) ∣ A := fun h => hv (((h.mul_left 2).mul_right B).mul_right N)
  have hB : ¬ (p : ℤ) ∣ B := fun h => hv ((h.mul_left (2 * A)).mul_right N)
  have hN : ¬ (p : ℤ) ∣ N := fun h => hv (h.mul_left (2 * A * B))
  obtain ⟨y, z, h⟩ := padic_sum_sq hp2 hA hB hN
  let e := (adicCompletion.padicEquiv v).symm
  have h' := congrArg e h
  simp only [map_add, map_mul, map_pow, map_intCast] at h'
  refine ⟨e y, e z, ?_⟩
  have hαd : (α.den : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr α.den_nz)
  have hβd : (β.den : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr β.den_nz)
  rw [Rat.cast_def, Rat.cast_def]
  simp only [A, B, N, Int.cast_mul, Int.cast_natCast] at h'
  field_simp
  linear_combination h'

end Adic

/-! ### Split algebras: data for `ℚ_v ⊗ A ≅ M_ι(ℚ_v)` -/

section SplitData

open Module TensorProduct Matrix
open scoped Kronecker

variable (F : Type) [Field F] [Algebra ℚ F]

/-- `A` is split by `F` with matrix index `ι`: a `ℚ`-algebra map `A → M_ι(F)` whose image spans
`M_ι(F)` over `F`, with `dim_ℚ A = |ι|²`. -/
def SplitData (A : Type) [Ring A] [Algebra ℚ A] (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  Module.Finite ℚ A ∧ finrank ℚ A = Fintype.card ι ^ 2 ∧
    ∃ f : A →ₐ[ℚ] Matrix ι ι F, Submodule.span F (Set.range f) = ⊤

variable {F}

/-- Split data gives `F ⊗_ℚ A ≅ M_ι(F)`. -/
theorem SplitData.algEquiv {A : Type} [Ring A] [Algebra ℚ A] {ι : Type} [Fintype ι]
    [DecidableEq ι] (h : SplitData F A ι) : Nonempty (F ⊗[ℚ] A ≃ₐ[F] Matrix ι ι F) := by
  obtain ⟨hfin, hdim, f, hf⟩ := h
  let g := AlgHom.liftEquiv ℚ F A (Matrix ι ι F) f
  have hsurj : Function.Surjective g := by
    have : LinearMap.range g.toLinearMap = ⊤ := by
      rw [eq_top_iff, ← hf, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [g]⟩
    exact LinearMap.range_eq_top.mp this
  have hdim' : finrank F (F ⊗[ℚ] A) = finrank F (Matrix ι ι F) := by
    rw [Module.finrank_baseChange, hdim, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  have hinj : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) hdim').mpr hsurj
  exact ⟨AlgEquiv.ofBijective g ⟨hinj, hsurj⟩⟩

theorem SplitData.of_algEquiv {A A' : Type} [Ring A] [Algebra ℚ A] [Ring A'] [Algebra ℚ A']
    {ι : Type} [Fintype ι] [DecidableEq ι] (h : SplitData F A ι) (e : A ≃ₐ[ℚ] A') :
    SplitData F A' ι := by
  obtain ⟨hfin, hdim, f, hf⟩ := h
  refine ⟨Module.Finite.equiv e.toLinearEquiv, by rw [← e.toLinearEquiv.finrank_eq, hdim],
    f.comp e.symm.toAlgHom, ?_⟩
  rw [← hf]; congr 1
  ext x; exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, ha⟩, fun ⟨a, ha⟩ => ⟨e a, by simp [← ha]⟩⟩

theorem splitData_base {A : Type} [Ring A] [Algebra ℚ A] (e : A ≃ₐ[ℚ] ℚ) :
    SplitData F A Unit := by
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]; rfl,
    (Algebra.ofId ℚ (Matrix Unit Unit F)).comp e.toAlgHom, ?_⟩
  rw [eq_top_iff]
  intro M _
  have h1 : (1 : Matrix Unit Unit F) ∈ Submodule.span F (Set.range
      ((Algebra.ofId ℚ (Matrix Unit Unit F)).comp e.toAlgHom)) :=
    Submodule.subset_span ⟨1, by simp⟩
  have : M = M () () • (1 : Matrix Unit Unit F) := by
    ext i j; cases i; cases j; simp
  rw [this]; exact Submodule.smul_mem _ _ h1

section Kron

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `X ↦ X ⊗ₖ 1`. -/
noncomputable def kronLeft : Matrix ι ι F →ₐ[F] Matrix (ι × κ) (ι × κ) F where
  toFun X := X ⊗ₖ (1 : Matrix κ κ F)
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := zero_kronecker _
  map_add' X Y := add_kronecker _ _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]

/-- `Y ↦ 1 ⊗ₖ Y`. -/
noncomputable def kronRight : Matrix κ κ F →ₐ[F] Matrix (ι × κ) (ι × κ) F where
  toFun Y := (1 : Matrix ι ι F) ⊗ₖ Y
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := kronecker_zero _
  map_add' X Y := kronecker_add _ _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]

theorem SplitData.tensor {C B : Type} [Ring C] [Algebra ℚ C] [Ring B] [Algebra ℚ B]
    (hC : SplitData F C ι) (hB : SplitData F B κ) : SplitData F (C ⊗[ℚ] B) (ι × κ) := by
  obtain ⟨hfC, hdC, f, hf⟩ := hC
  obtain ⟨hfB, hdB, g, hg⟩ := hB
  let f' : C →ₐ[ℚ] Matrix (ι × κ) (ι × κ) F := ((kronLeft (κ := κ)).restrictScalars ℚ).comp f
  let g' : B →ₐ[ℚ] Matrix (ι × κ) (ι × κ) F := ((kronRight (ι := ι)).restrictScalars ℚ).comp g
  have hcomm : ∀ x y, Commute (f' x) (g' y) := fun x y => by
    change (f x ⊗ₖ (1 : Matrix κ κ F)) * ((1 : Matrix ι ι F) ⊗ₖ g y) =
      ((1 : Matrix ι ι F) ⊗ₖ g y) * (f x ⊗ₖ (1 : Matrix κ κ F))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  let h := Algebra.TensorProduct.lift f' g' hcomm
  have htmul : ∀ x y, h (x ⊗ₜ y) = f x ⊗ₖ g y := fun x y => by
    change f' x * g' y = _
    change (f x ⊗ₖ (1 : Matrix κ κ F)) * ((1 : Matrix ι ι F) ⊗ₖ g y) = _
    rw [← mul_kronecker_mul, mul_one, one_mul]
  refine ⟨inferInstance, ?_, h, ?_⟩
  · rw [Module.finrank_tensorProduct, hdC, hdB, Fintype.card_prod, mul_pow]
  set S := Submodule.span F (Set.range h)
  have step1 : ∀ X : Matrix ι ι F, ∀ y : B, X ⊗ₖ g y ∈ S := by
    intro X y
    have hX : X ∈ Submodule.span F (Set.range f) := hf ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact Submodule.subset_span ⟨c ⊗ₜ y, htmul c y⟩
    | zero => rw [zero_kronecker]; exact S.zero_mem
    | add x z _ _ hx hz => rw [add_kronecker]; exact S.add_mem hx hz
    | smul c x _ hx => rw [smul_kronecker]; exact S.smul_mem c hx
  have step2 : ∀ X : Matrix ι ι F, ∀ Y : Matrix κ κ F, X ⊗ₖ Y ∈ S := by
    intro X Y
    have hY : Y ∈ Submodule.span F (Set.range g) := hg ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact step1 X c
    | zero => rw [kronecker_zero]; exact S.zero_mem
    | add x z _ _ hx hz => rw [kronecker_add]; exact S.add_mem hx hz
    | smul c x _ hx => rw [kronecker_smul]; exact S.smul_mem c hx
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : single i j (M i j) = single i.1 j.1 (M i j) ⊗ₖ single i.2 j.2 (1 : F) := by
    rw [single_kronecker_single, mul_one]
  rw [this]; exact step2 _ _

end Kron

end SplitData

/-! ### Quaternion algebras split where `α y² + β z² = 1` is solvable -/

section Quat

open CliffAuto.Clifford CliffAuto.Clifford.CSA2 Module Matrix

variable {F : Type} [Field F] [Algebra ℚ F]

/-- Image of the first generator (`α = -A0`, `β = -A1`). -/
def matX0 (α β y z : F) : Matrix (Fin 2) (Fin 2) F := !![α * y, -(z * (α * β)); -z, -(α * y)]

/-- Image of the second generator. -/
def matX1 (α β y z : F) : Matrix (Fin 2) (Fin 2) F := !![β * z, y * (α * β); y, -(β * z)]

omit [Algebra ℚ F] in
theorem quat_decomp (α β y z : F) (C0 C1 : F) :
    (C0 • matX0 α β y z + C1 • matX1 α β y z) * (C0 • matX0 α β y z + C1 • matX1 α β y z) =
      ((C0 ^ 2 * α + C1 ^ 2 * β) * (α * y ^ 2 + β * z ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matX0, matX1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [Algebra ℚ F] in
theorem quat_U (α β y z : F) :
    y • matX0 α β y z + z • matX1 α β y z = (α * y ^ 2 + β * z ^ 2) • !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX0, matX1] <;> ring

omit [Algebra ℚ F] in
theorem quat_V (α β y z : F) :
    (-(β * z)) • matX0 α β y z + (α * y) • matX1 α β y z =
      (α * y ^ 2 + β * z ^ 2) • !![0, α * β; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX0, matX1] <;> ring

omit [Algebra ℚ F] in
theorem quat_W (α β y z : F) :
    matX0 α β y z * matX1 α β y z = (α * y ^ 2 + β * z ^ 2) • !![0, α * β; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matX0, matX1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [Algebra ℚ F] in
theorem quat_span (α β : F) (hα : α ≠ 0) (hβ : β ≠ 0) (h2 : (2 : F) ≠ 0) (M : Matrix (Fin 2) (Fin 2) F) :
    M = ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) F) +
      ((M 0 0 - M 1 1) / 2) • !![1, 0; 0, -1] +
      ((M 0 1 / (α * β) + M 1 0) / 2) • !![0, α * β; 1, 0] +
      ((M 0 1 / (α * β) - M 1 0) / 2) • !![0, α * β; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **A quaternion algebra `Clf(U, q_U)` is split by `F` when `α y² + β z² = 1` has a solution
in `F`**, where `α = -q_U(e₁)`, `β = -q_U(e₂)` (so `e₁² = α`, `e₂² = β`). -/
theorem splitData_quat {U : Type} [AddCommGroup U] [Module ℚ U] (qU : QuadraticForm ℚ U)
    (bU : Basis (Fin 2) ℚ U) (hbU : IsOrthoBasis qU bU) (hnd : ∀ i, qU (bU i) ≠ 0) {y z : F}
    (h : algebraMap ℚ F (-qU (bU 0)) * y ^ 2 + algebraMap ℚ F (-qU (bU 1)) * z ^ 2 = 1) :
    SplitData F (Clf qU) (Fin 2) := by
  set α : F := algebraMap ℚ F (-qU (bU 0)) with hα
  set β : F := algebraMap ℚ F (-qU (bU 1)) with hβ
  have hα0 : α ≠ 0 := (_root_.map_ne_zero _).mpr (neg_ne_zero.mpr (hnd 0))
  have hβ0 : β ≠ 0 := (_root_.map_ne_zero _).mpr (neg_ne_zero.mpr (hnd 1))
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  let f0 : U →ₗ[ℚ] Matrix (Fin 2) (Fin 2) F := bU.constr ℚ ![matX0 α β y z, matX1 α β y z]
  have hf0 : ∀ u, f0 u = algebraMap ℚ F (bU.repr u 0) • matX0 α β y z +
      algebraMap ℚ F (bU.repr u 1) • matX1 α β y z := by
    intro u
    simp only [f0, Basis.constr_apply_fintype, Basis.equivFun_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_smul]
  have hq : ∀ u, qU u = bU.repr u 0 ^ 2 * qU (bU 0) + bU.repr u 1 ^ 2 * qU (bU 1) := by
    intro u
    conv_lhs => rw [← bU.sum_repr u, Fin.sum_univ_two]
    have hpol : QuadraticMap.polar qU (bU 0) (bU 1) = 0 := hbU 0 1 (by decide)
    rw [show ∀ x x' : U, qU (x + x') = qU x + qU x' + QuadraticMap.polar qU x x' from
      fun x x' => by simp [QuadraticMap.polar], QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hpol, QuadraticMap.map_smul, QuadraticMap.map_smul]
    simp only [smul_eq_mul, mul_zero, add_zero]; ring
  have hsq : ∀ u, f0 u * f0 u = algebraMap ℚ (Matrix (Fin 2) (Fin 2) F) ((-qU) u) := by
    intro u
    have hx : algebraMap ℚ F ((-qU) u) = algebraMap ℚ F (bU.repr u 0) ^ 2 * α +
        algebraMap ℚ F (bU.repr u 1) ^ 2 * β := by
      rw [_root_.neg_apply, hq u]; simp only [hα, hβ, map_neg, map_add, map_mul, map_pow]; ring
    rw [hf0, quat_decomp, h, mul_one, ← hx, algebraMap_smul,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) F)]
  let F0 : Clf qU →ₐ[ℚ] Matrix (Fin 2) (Fin 2) F := CliffordAlgebra.lift (-qU) ⟨f0, hsq⟩
  have hF0 : ∀ i, F0 (clfι qU (bU i)) = f0 (bU i) := fun i => CliffordAlgebra.lift_ι_apply _ _ _
  have hX0 : F0 (clfι qU (bU 0)) = matX0 α β y z := by
    rw [hF0]; simp [f0]
  have hX1 : F0 (clfι qU (bU 1)) = matX1 α β y z := by
    rw [hF0]; simp [f0]
  refine ⟨Module.Finite.of_basis (clfBasis qU bU), by rw [finrank_clf qU bU]; simp, F0, ?_⟩
  set S := Submodule.span F (Set.range F0)
  have mX0 : matX0 α β y z ∈ S := Submodule.subset_span ⟨_, hX0⟩
  have mX1 : matX1 α β y z ∈ S := Submodule.subset_span ⟨_, hX1⟩
  have m1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ S := Submodule.subset_span ⟨1, map_one F0⟩
  have mU : !![1, 0; 0, -1] ∈ S := by
    have := S.add_mem (S.smul_mem y mX0) (S.smul_mem z mX1)
    rwa [quat_U, h, one_smul] at this
  have mV : !![0, α * β; 1, 0] ∈ S := by
    have := S.add_mem (S.smul_mem (-(β * z)) mX0) (S.smul_mem (α * y) mX1)
    rwa [quat_V, h, one_smul] at this
  have mW : !![0, α * β; -1, 0] ∈ S := by
    have : matX0 α β y z * matX1 α β y z ∈ S :=
      Submodule.subset_span ⟨clfι qU (bU 0) * clfι qU (bU 1), by rw [map_mul, hX0, hX1]⟩
    rwa [quat_W, h, one_smul] at this
  rw [eq_top_iff]
  intro M _
  rw [quat_span α β hα0 hβ0 h2 M]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ m1) (S.smul_mem _ mU)) (S.smul_mem _ mV))
    (S.smul_mem _ mW)

end Quat

/-! ### Tensor products of quaternion algebras, and `C₊`, split almost everywhere -/

section Global

open IsDedekindDomain NumberField CliffAuto.Clifford CliffAuto.Clifford.CSA2 Module
open CliffAuto.Orders.MaximalOrdersGC (IsSplitAt)

theorem isSplitAt_of_splitData {A : Type} [Ring A] [Algebra ℚ A] {v : HeightOneSpectrum (𝓞 ℚ)}
    {ι : Type} [Fintype ι] [DecidableEq ι] (h : SplitData (v.adicCompletion ℚ) A ι) :
    IsSplitAt A v :=
  ⟨Fintype.card ι, ⟨h.algEquiv.some.trans
    (Matrix.reindexAlgEquiv _ _ (Fintype.equivFin ι))⟩⟩

/-- A tensor product of quaternion algebras over `ℚ` has split data at every prime not dividing
an explicit nonzero integer `M`. -/
theorem splitData_of_isQuatTensor {k : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (hA : IsQuatTensor ℚ k A) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ primeOf v ∣ M →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), SplitData (v.adicCompletion ℚ) A ι := by
  induction hA with
  | zero e => exact ⟨1, one_ne_zero, fun v _ => ⟨Unit, inferInstance, inferInstance,
      splitData_base e.some⟩⟩
  | succ qU bU hbU hnd hB e ih =>
    obtain ⟨M, hM, hsplit⟩ := ih
    refine ⟨M * badInt (-qU (bU 0)) (-qU (bU 1)), mul_ne_zero hM
      (badInt_ne_zero (neg_ne_zero.2 (hnd 0)) (neg_ne_zero.2 (hnd 1))), fun v hv => ?_⟩
    obtain ⟨ι, _, _, hB'⟩ := hsplit v (fun h => hv (h.mul_right _))
    obtain ⟨y, z, hyz⟩ := adic_sum_sq v (α := -qU (bU 0)) (β := -qU (bU 1))
      (fun h => hv (h.mul_left _))
    have hQ := splitData_quat (F := v.adicCompletion ℚ) qU bU hbU hnd (y := y) (z := z)
      (by rw [eq_ratCast, eq_ratCast]; exact hyz)
    exact ⟨Fin 2 × ι, inferInstance, inferInstance, (hQ.tensor hB').of_algEquiv e.some.symm⟩

/-- **A tensor product of quaternion algebras over `ℚ` is split at almost all primes.** -/
theorem splitAlmostEverywhere_of_isQuatTensor {k : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (hA : IsQuatTensor ℚ k A) : {v : HeightOneSpectrum (𝓞 ℚ) | ¬ IsSplitAt A v}.Finite := by
  obtain ⟨M, hM, h⟩ := splitData_of_isQuatTensor hA
  refine (finite_dvd hM).subset fun v hv => ?_
  by_contra hnot
  obtain ⟨ι, _, _, hs⟩ := h v hnot
  exact hv (isSplitAt_of_splitData hs)

/-- **`C₊` is split at almost all primes** (the instance of the former black box
`SplitAlmostEverywhere` used at L2701): for a rational quadratic form with an orthogonal basis
of odd length `r` and nonzero values, `C₊ ⊗ ℚ_p ≅ M_k(ℚ_p)` for all but finitely many `p`. -/
theorem even_splitAlmostEverywhere {W : Type} [AddCommGroup W] [Module ℚ W]
    {q : QuadraticForm ℚ W} {r : ℕ} {b : Basis (Fin r) ℚ W} (hb : IsOrthoBasis q b)
    (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) :
    {v : HeightOneSpectrum (𝓞 ℚ) | ¬ IsSplitAt (CliffordAlgebra.even (-q)) v}.Finite := by
  obtain ⟨k, rfl⟩ := hr
  exact splitAlmostEverywhere_of_isQuatTensor (isQuatTensor_even two_ne_zero hb hnd)

end Global

/-! ### The consumer: the `α`-stable maximal order and `prop:maximal-orders-unique` (3) -/

section Consumer

open NumberField Module IsDedekindDomain TensorProduct CliffAuto.BlackBox.Reiner CliffAuto.Orders
open CliffAuto.BlackBox.ReinerLocal CliffAuto.BlackBox.ReinerLocalGlobal
open CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2 CliffordAlgebra
open CliffAuto.Orders.MaximalOrdersInner (alpha alpha_apply finiteDimensional_clf innerAut)
open CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.AlphaStableOrder

/-- **The `α`-stable maximal order without `SplitAlmostEverywhere`** (`prop:maximal-orders-unique`,
proof of (3), auto tex L2696–2704). Same as `AlphaStableOrder.cliffordAlphaStableMaximalOrder`
(the proof is copied verbatim), except that the single use of the black box
`SplitAlmostEverywhere` (for `B = C₊`, "for almost all `p`", L2701) is replaced by the theorem
`even_splitAlmostEverywhere`. -/
theorem cliffordAlphaStableMaximalOrder' (hZ : MaximalOrdersOverCentre.{0, 0})
    (hME : MaximalOrderExists) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (hB : LocalMaximalRamified)
    (hSupp : NrdLocalSupport) :
    CliffAuto.BlackBox.ReinerLocal.CliffordAlphaStableMaximalOrder.{0, 0} := by
  intro W _ _ q r b hb hnd hr _ hδ K _ _ _ _ n nrd hn hnrd
  obtain ⟨k, rfl⟩ := hr
  let _ := isScalarTower_clf (q := q) (K := K)
  have := finiteDimensional_clf (q := q) b
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  have := isCentral_even_of_odd two_ne_zero hb hnd (odd_two_mul_add_one k)
  have := isSimpleRing_even_of_odd two_ne_zero hb hnd (even_two_mul k)
  have := isSimpleRing_of_odd two_ne_zero hb hnd (odd_two_mul_add_one k) hδ
  have := finiteDimensional_K_clf (q := q) (K := K) b
  have hK := finrank_rat_eq_two (K := K) hb hnd (odd_two_mul_add_one k)
  have hbij := tensorMap_bijective (K := K) hb hnd
  obtain ⟨σ, -, hσ⟩ := exists_sigma (K := K) hb (odd_two_mul_add_one k) hδ
  set B := CliffordAlgebra.even (-q) with hBdef
  obtain ⟨Λ_B, hΛB⟩ := hME B
  obtain ⟨Λ₁, hΛ₁⟩ := hME (Clf q)
  set Λ₀ : Subring (Clf q) := Λ_B.map B.val.toRingHom ⊔ intsIn K (Clf q) with hΛ₀def
  have hΛ₀ : IsOrder Λ₀ := isOrder_tensorOrder K B hbij hΛB.1
  have hΛ₀α := tensorOrder_map_alpha hσ Λ_B
  -- the local maximal orders `Γ_p`
  have hloc : ∀ p, ∃ Γp : Subring (Loc (Clf q) p), IsMaximalLocalOrder p Γp ∧
      ((RatSplitsIn K p ∨ IsSplitAt B p) → Γp = compRing p Λ₀) ∧
      ((RatSplitsIn K p ∨ IsSplitAt B p ∨ RatRamifiedIn K p) →
        Γp.map (alphaLoc (q := q) p : Loc (Clf q) p →+* Loc (Clf q) p) = Γp) := by
    intro p
    by_cases h1 : RatSplitsIn K p ∨ IsSplitAt B p
    · refine ⟨compRing p Λ₀, hA K (Clf q) B hbij Λ_B hΛB p h1, fun _ => rfl, fun _ => ?_⟩
      exact (compRing_map p _ Λ₀).trans (congrArg (compRing p) hΛ₀α)
    · by_cases h2 : RatRamifiedIn K p
      · obtain ⟨R, hR, Γ, ⟨hΓ, hle⟩, huniq⟩ :=
          hB K (Clf q) B hK ⟨evenOpEquiv q⟩ hbij p h2 (fun h => h1 (Or.inr h))
        set X := Subring.closure (R ∪ compRing p (intsIn K (Clf q)))
        have hX : X.map (alphaLoc (q := q) p : Loc (Clf q) p →+* Loc (Clf q) p) ≤ X := by
          rw [RingHom.map_closure, Subring.closure_le]
          rintro _ ⟨y, hy, rfl⟩
          rcases hy with hy | hy
          · change alphaLoc p y ∈ X
            rw [alphaLoc_fix_even p (hR hy)]
            exact Subring.subset_closure (Or.inl hy)
          · have h3 : alphaLoc p y ∈ (compRing p (intsIn K (Clf q))).map
                (alphaLoc (q := q) p : Loc (Clf q) p →+* Loc (Clf q) p) := ⟨y, hy, rfl⟩
            rw [compRing_map] at h3
            exact Subring.subset_closure (Or.inr (compRing_mono p (intsIn_map_le hσ) h3))
        refine ⟨Γ, hΓ, fun h => absurd h h1, fun _ =>
          huniq _ ⟨isMaximalLocalOrder_map p _ hΓ, fun x hx => ?_⟩⟩
        exact ⟨alphaLoc p x, hle (hX ⟨x, hx, rfl⟩), alphaLoc_alphaLoc p x⟩
      · refine ⟨compRing p Λ₁, hMLM _ Λ₁ hΛ₁ p, fun h => absurd h h1, fun h => ?_⟩
        exfalso
        rcases h with h | h | h
        exacts [h1 (Or.inl h), h1 (Or.inr h), h2 h]
  choose Γ hΓ using hloc
  -- the global maximal order `Λ` with completions `Γ_p`
  have hfin : {p | Γ p ≠ compRing p Λ₀}.Finite :=
    (even_splitAlmostEverywhere hb hnd (odd_two_mul_add_one k)).subset
      fun p hp hs => hp ((hΓ p).2.1 (Or.inr hs))
  obtain ⟨Λ, hΛ, hΛc⟩ := hLG (Clf q) Λ₀ hΛ₀ Γ (fun p => (hΓ p).1) hfin
  set Λ' := Λ.map ((alpha (q := q) : Clf q ≃+* Clf q) : Clf q →+* Clf q)
  have hΛ' : IsMaximalOrder Λ' := isMaximalOrder_alpha hΛ
  -- `Λ` and `αΛ` agree outside the inert primes where `C₊` does not split
  set T := {p : HeightOneSpectrum (𝓞 ℚ) |
    ¬ (RatSplitsIn K p ∨ IsSplitAt B p ∨ RatRamifiedIn K p)}
  have hagree : ∀ p ∉ T, compRing p Λ = compRing p Λ' := by
    intro p hp
    have hp' : RatSplitsIn K p ∨ IsSplitAt B p ∨ RatRamifiedIn K p := not_not.mp hp
    have h4 : compRing p Λ' = (compRing p Λ).map (alphaLoc (q := q) p : Loc (Clf q) p →+* Loc (Clf q) p) :=
      (compRing_map p (involuteEquiv : Clf q ≃ₐ[ℚ] Clf q) Λ).symm
    rw [h4, hΛc p, (hΓ p).2.2 hp']
  obtain ⟨M, hM, I, hI, hImem⟩ := hSupp K (Clf q) n nrd hn hnrd Λ Λ' ((hZ K _ Λ).1 hΛ)
    ((hZ K _ Λ').1 hΛ') T hagree
  refine ⟨Λ, (hZ K _ Λ).1 hΛ, M, hM, I, hI, ?_⟩
  -- `Nrd(M)` is generated by a positive rational number
  have hIray : I ∈ rayPrincipal K (ramifiedRealPlaces K (Clf q)) := by
    refine (Subgroup.closure_le _).2 ?_ hImem
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    have h𝔭' : ¬ (RatSplitsIn K (ratPrimeBelow K 𝔭) ∨ IsSplitAt B (ratPrimeBelow K 𝔭) ∨
        RatRamifiedIn K (ratPrimeBelow K 𝔭)) := h𝔭
    simp only [not_or] at h𝔭'
    exact primeUnit_mem_rayPrincipal hK h𝔭'.1 h𝔭'.2.2 rfl _
  change QuotientGroup.mk' _ (QuotientGroup.mk' _ I) = 1
  rw [show QuotientGroup.mk' (rayPrincipal K (ramifiedRealPlaces K (Clf q))) I = 1 from
    (QuotientGroup.eq_one_iff I).2 hIray, map_one]


/-- `LocalMaximalRamified.cliffordAlphaStableMaximalOrder` without `SplitAlmostEverywhere`. -/
theorem cliffordAlphaStableMaximalOrder'' (hZ : MaximalOrdersOverCentre.{0, 0})
    (hME : MaximalOrderExists) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport) :
    CliffordAlphaStableMaximalOrder.{0, 0} :=
  cliffordAlphaStableMaximalOrder' hZ hME hMLM hLG hA
    (LocalMaximalRamified.localMaximalRamified h1 h2 h3 h4) hSupp

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **`prop:maximal-orders-unique` (3)** (tex L2625–2626), as
`MaximalOrdersFinal.maximal_orders_unique_part3` but WITHOUT the black box
`SplitAlmostEverywhere` (now the theorem `even_splitAlmostEverywhere`). -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hME : MaximalOrderExists) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  MaximalOrdersOverCentre.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD hLB hR hSL
    (cliffordAlphaStableMaximalOrder'' MaximalOrdersOverCentre.maximalOrdersOverCentre hME hMLM
      hLG hA h1 h2 h3 h4 hSupp)
    hb hnd hr hr3 hδ

/-- **`prop:maximal-orders-unique` (3), "In particular"** (tex L2626), as
`MaximalOrdersFinal.iso_implies_conj_iff` but WITHOUT `SplitAlmostEverywhere`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hME : MaximalOrderExists) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  MaximalOrdersOverCentre.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB hR hSL
    (cliffordAlphaStableMaximalOrder'' MaximalOrdersOverCentre.maximalOrdersOverCentre hME hMLM
      hLG hA h1 h2 h3 h4 hSupp)
    hb hnd hr hr3 hδ

end Consumer

end CliffAuto.Orders.SplitAlmostEverywhere
