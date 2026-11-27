import Mathlib
import CliffAuto.Clifford.CSA
import CliffAuto.Clifford.SameNorms

/-!
# The central-simple-algebra corollary after the Decomposition Lemma (`L2159-corollary`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
corollary at L2159-2168 (after `lem:decomposition`, L2098-2106) and its proof (L2169-2174).
This file completes the partial formalization in `CliffAuto.Clifford.CSA` (which proved the
facts about `J`), using the monomial basis `clfBasis = γ_S` (`CharPolyVec.lean`,
`SameNorms.lean`).

Sign convention: the paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`,
written `Clf q`; `C_+` is `CliffordAlgebra.even (-q)`.

## Main results (status: PROVED, no `sorry`)

* `corollary_L2159_odd` (`n = 2k+1`): `Z(C) = K[J]`; `K[t]/(t^2 + Disc q) ≅ Z(C)`;
  `C ≅ C_+ ⊗_K Z(C)`; `C_+` is a tensor product of `k` quaternion algebras, central and simple;
  if `-Disc q` is not a square, `Z(C)` is a field and `C` is simple; otherwise `C ≅ C_+ × C_+`.
* `corollary_L2159_even` (`n = 2k`): `C` is a tensor product of `k` quaternion algebras, central
  and simple; `Z(C_+) = K[J]`; for `k ≥ 1`, `K[t]/(t^2 - Disc q) ≅ Z(C_+)`, and if `Disc q` is not
  a square then `Z(C_+)` is a field and `C_+` is simple, otherwise `C_+ ≅ D × D` with `D` central
  simple over `K`.

Ingredients: the automorphisms `tau i = (x ↦ γ_i x γ_i⁻¹)` act diagonally on the basis `γ_S`
(`tau_gammaS`, `comm_tau`), which gives the centres (`center_eq_adjoin_Jelt`,
`isCentral_of_even`, `center_even_eq_adjoin_Jelt`, `isCentral_even_of_odd`) and simplicity via
joint-eigenspace projections (`isSimpleRing_of_isUnit`); `toEvenEquiv` is the isomorphism
`Clf(q(γ_n) q|_{⟨γ_1,…,γ_{n-1}⟩}) ≅ C_+`, `γ_i ↦ γ_i γ_n` of the proof (L2171), proved by
surjectivity and a dimension count (`finrank_even`); `tensorEquiv` is `C_+ ⊗ Z(C) ≅ C`;
`isQuatTensor_clf` iterates `decomposition_lemma` (proof, L2170).

## Divergences

* "Orthogonal basis `γ_1,…,γ_n`" is `b : Basis (Fin n) K W` with `IsOrthoBasis q b`; `n` is
  written `2k+1` or `2k`. "Characteristic `≠ 2`" is `(2 : K) ≠ 0`. "Nondegenerate" is
  `LinearMap.BilinForm.Nondegenerate (polarBilin q)`, equivalent here to `∀ i, q (b i) ≠ 0`
  (`nondegenerate_iff`), which is the hypothesis of the auxiliary lemmas.
* `Disc q` is represented in the basis `b` by `discRep q b` (`n` even) and `discRepOdd q b`
  (`n` odd, `(-1)^{n(n-1)/2} det φ / 2`, see `CSA.lean`); it is well defined modulo squares,
  which is all the statement uses.
* A "quaternion algebra" is `Clf(U, q_U)` for a two-dimensional `U` with an orthogonal basis
  `e₁, e₂`, `q_U(e_i) ≠ 0` (i.e. `(-q_U(e₁), -q_U(e₂))_K`); "tensor product of `k` quaternion
  algebras" is the inductive predicate `IsQuatTensor K k`.
* "Central simple over `K`" is `Algebra.IsCentral K A ∧ IsSimpleRing A` (Mathlib's convention);
  "central simple over the field `Z(A)`" is `IsField Z(A) ∧ IsSimpleRing A` (any ring is central
  over its own centre). "Hence central simple" is proved directly (sign automorphisms), not by
  a tensor-product theorem: Mathlib has no theorem that tensor products of central simple
  algebras are central simple.
* "A product of two central simple `K`-algebras" is proved in the stronger form `C_+ ≅ D × D`.
* Added hypothesis (`n` even): the claims `Z(C_+) ≅ K[t]/(t^2 - Disc q)` and the dichotomy for
  `C_+` assume `n ≥ 2`. For `n = 0` they are false as printed: `C_+ = K`, `Disc q = 1` is a
  square, and `K` is neither isomorphic to `K[t]/(t^2 - 1) ≅ K × K` nor a product of two
  algebras. (`Z(C_+) = K[J]` itself holds for `n = 0`, with `J = 1`.)
* The universe of `K` and `W` is the same (`Type u`), as `IsQuatTensor` quantifies over algebras
  in one universe.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated. The proofs are checked by the Lean kernel; the fidelity of the statements to
the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Clifford.CSA2

open CliffordAlgebra QuadraticMap Module CliffAuto.Clifford CliffAuto.Clifford.CSA

section Tau

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

/-- The automorphism `x ↦ γ_i x γ_i⁻¹`, written as `parity ∘ σ_i`. -/
noncomputable def tau (hb : IsOrthoBasis q b) (i : Fin n) : Clf q →ₐ[K] Clf q :=
  (parity q).comp (sigma hb i)

variable (K) in
/-- The sign by which `tau i` acts on `γ_S`. -/
def sgn (i : Fin n) (S : Finset (Fin n)) : K := (-1) ^ S.card * (if i ∈ S then -1 else 1)

theorem parity_list : ∀ l : List (Fin n),
    parity q ((l.map fun j => clfι q (b j)).prod) =
      ((-1 : K) ^ l.length) • (l.map fun j => clfι q (b j)).prod
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.prod_cons, map_mul, parity_list l, parity_ι, map_neg,
      List.length_cons, pow_succ, neg_mul, mul_smul_comm, mul_neg_one, neg_smul]

theorem parity_gammaS (S : Finset (Fin n)) :
    parity q (gammaS q b S) = ((-1 : K) ^ S.card) • gammaS q b S := by
  rw [gammaS, parity_list, Finset.length_sort]

theorem tau_gammaS (hb : IsOrthoBasis q b) (i : Fin n) (S : Finset (Fin n)) :
    tau hb i (gammaS q b S) = sgn K i S • gammaS q b S := by
  rw [tau, AlgHom.comp_apply, sigma_gammaS, map_smul, parity_gammaS, smul_smul, sgn, mul_comm]

theorem tau_ι_basis (hb : IsOrthoBasis q b) (i j : Fin n) :
    tau hb i (clfι q (b j)) = (if j = i then 1 else -1 : K) • clfι q (b j) := by
  rw [tau, AlgHom.comp_apply, sigma_ι_basis, map_smul, parity_ι, map_neg]
  split_ifs <;> simp

theorem isOrtho_neg (hb : IsOrthoBasis q b) {i j : Fin n} (h : i ≠ j) :
    (-q).IsOrtho (b i) (b j) := by
  rw [isOrtho_def]
  have := hb i j h
  simp only [polar] at this
  simp only [neg_apply]
  linear_combination (-1 : K) * this

theorem anticomm (hb : IsOrthoBasis q b) {i j : Fin n} (h : i ≠ j) :
    clfι q (b i) * clfι q (b j) = -(clfι q (b j) * clfι q (b i)) :=
  ι_mul_ι_comm_of_isOrtho (isOrtho_neg hb h)

theorem comm_tau_ι (hb : IsOrthoBasis q b) (i : Fin n) (w : W) :
    clfι q (b i) * clfι q w = tau hb i (clfι q w) * clfι q (b i) := by
  have : (LinearMap.mulLeft K (clfι q (b i))) ∘ₗ clfι q =
      (LinearMap.mulRight K (clfι q (b i))) ∘ₗ (tau hb i).toLinearMap ∘ₗ clfι q := by
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, tau_ι_basis]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), anticomm hb (Ne.symm h)]; simp
  exact congr($this w)

/-- `γ_i y = τ_i(y) γ_i`. -/
theorem comm_tau (hb : IsOrthoBasis q b) (i : Fin n) (y : Clf q) :
    clfι q (b i) * y = tau hb i y * clfι q (b i) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | ι w => exact comm_tau_ι hb i w
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]

end Tau


/-! ### Coefficients in the basis `γ_S` -/

section Coeff

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

theorem clfι_basis_sq (i : Fin n) :
    clfι q (b i) * clfι q (b i) = algebraMap K (Clf q) (-q (b i)) := by
  rw [clfι_sq, map_neg]

theorem cancel_right {x y u : Clf q} {r : K} (hr : r ≠ 0) (hu : u * u = algebraMap K _ r)
    (h : x * u = y * u) : x = y := by
  have h' := congrArg (· * u) h
  simp only [mul_assoc, hu] at h'
  rw [← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def] at h'
  exact smul_right_injective _ hr h'

theorem tau_eq_of_commute (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) {i : Fin n}
    {x : Clf q} (h : clfι q (b i) * x = x * clfι q (b i)) : tau hb i x = x :=
  cancel_right (neg_ne_zero.mpr (hnd i)) (clfι_basis_sq i) (by rw [← comm_tau, h])

theorem gammaS_univ : gammaS q b Finset.univ = Jelt q b := by
  rw [gammaS, Jelt, Fin.sort_univ, List.ofFn_eq_map]

theorem repr_tau (hb : IsOrthoBasis q b) (i : Fin n) (x : Clf q) (S : Finset (Fin n)) :
    (clfBasis q b).repr (tau hb i x) S = sgn K i S * (clfBasis q b).repr x S := by
  have : (clfBasis q b).coord S ∘ₗ (tau hb i).toLinearMap = sgn K i S • (clfBasis q b).coord S := by
    refine (clfBasis q b).ext fun T => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
      Basis.coord_apply]
    rw [clfBasis_eq_gammaS hb, tau_gammaS, ← clfBasis_eq_gammaS hb, map_smul, Basis.repr_self,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; rfl
    · simp
  simpa using congr($this x)

theorem sgn_mul_self (i : Fin n) (S : Finset (Fin n)) : sgn K i S * sgn K i S = 1 := by
  unfold sgn
  split_ifs <;> ring_nf <;> simp [pow_mul']

theorem exists_not_mem_of_ne_univ {S : Finset (Fin n)} (h : S ≠ Finset.univ) : ∃ k, k ∉ S := by
  by_contra hc; push Not at hc; exact h (Finset.eq_univ_iff_forall.mpr hc)

theorem exists_sgn_neg {S : Finset (Fin n)} (hne : S.Nonempty) (h : S ≠ Finset.univ ∨ Even n) :
    ∃ i, sgn K i S = -1 := by
  obtain ⟨j, hj⟩ := hne
  by_cases hS : S = Finset.univ
  · have he : Even S.card := by
      rw [hS, Finset.card_univ, Fintype.card_fin]; exact h.resolve_left (not_not.mpr hS)
    exact ⟨j, by simp [sgn, hj, he.neg_one_pow]⟩
  · obtain ⟨k, hk⟩ := exists_not_mem_of_ne_univ hS
    rcases Nat.even_or_odd S.card with he | ho
    · exact ⟨j, by simp [sgn, hj, he.neg_one_pow]⟩
    · exact ⟨k, by simp [sgn, hk, ho.neg_one_pow]⟩

theorem exists_sgn_pair_neg {S : Finset (Fin n)} (hne : S.Nonempty) (h : S ≠ Finset.univ) :
    ∃ i j, i ≠ j ∧ sgn K i S * sgn K j S = -1 := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨k, hk⟩ := exists_not_mem_of_ne_univ h
  refine ⟨j, k, fun e => hk (e ▸ hj), ?_⟩
  simp only [sgn, hj, hk, ite_true, ite_false]
  ring_nf; simp [pow_mul']

end Coeff


/-! ### The centre: `Z(C) = K[J]` and `Z(C_+) = K[J]` -/

section Center

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

theorem repr_eq_zero_of_fixed (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) {x : Clf q}
    (hfix : ∀ i, tau hb i x = x) {S : Finset (Fin n)} (hne : S.Nonempty)
    (h : S ≠ Finset.univ ∨ Even n) : (clfBasis q b).repr x S = 0 := by
  obtain ⟨i, hi⟩ := exists_sgn_neg (K := K) hne h
  have e := repr_tau hb i x S
  rw [hfix, hi] at e
  have : (2 : K) * (clfBasis q b).repr x S = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left h2

theorem repr_eq_zero_of_fixed2 (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) {x : Clf q}
    (hfix : ∀ i j, i ≠ j → tau hb i (tau hb j x) = x) {S : Finset (Fin n)} (hne : S.Nonempty)
    (h : S ≠ Finset.univ) : (clfBasis q b).repr x S = 0 := by
  obtain ⟨i, j, hij, hs⟩ := exists_sgn_pair_neg (K := K) hne h
  have e := repr_tau hb i (tau hb j x) S
  rw [repr_tau hb j, hfix i j hij, ← mul_assoc, hs] at e
  have : (2 : K) * (clfBasis q b).repr x S = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left h2

theorem mem_center_of_commute_basis {x : Clf q}
    (h : ∀ i, clfι q (b i) * x = x * clfι q (b i)) : x ∈ Subalgebra.center K (Clf q) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r x
  | ι w =>
    have : (LinearMap.mulRight K x) ∘ₗ clfι q = (LinearMap.mulLeft K x) ∘ₗ clfι q :=
      b.ext fun j => by simpa using h j
    exact congr($this w)
  | mul y z hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
  | add y z hy hz => rw [add_mul, hy, hz, mul_add]

theorem mem_center_iff_fixed (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) (x : Clf q) :
    x ∈ Subalgebra.center K (Clf q) ↔ ∀ i, tau hb i x = x := by
  constructor
  · intro hx i
    exact tau_eq_of_commute hb hnd ((Subalgebra.mem_center_iff.mp hx) _)
  · intro hfix
    exact mem_center_of_commute_basis fun i => by rw [comm_tau hb, hfix]

/-- An element whose only nonzero coordinates are at `∅` and `univ` is `a + c J`. -/
theorem eq_add_smul_Jelt (hb : IsOrthoBasis q b) (hn : 0 < n) {x : Clf q}
    (h : ∀ S, S ≠ ∅ → S ≠ Finset.univ → (clfBasis q b).repr x S = 0) :
    x = algebraMap K (Clf q) ((clfBasis q b).repr x ∅) +
      (clfBasis q b).repr x Finset.univ • Jelt q b := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty.symm
  conv_lhs => rw [← (clfBasis q b).sum_repr x]
  rw [Fintype.sum_eq_add ∅ Finset.univ hne (fun S hS => by rw [h S hS.1 hS.2, zero_smul]),
    clfBasis_empty, clfBasis_eq_gammaS hb, gammaS_univ, Algebra.algebraMap_eq_smul_one]

theorem eq_algebraMap_of_repr {x : Clf q} (h : ∀ S, S ≠ ∅ → (clfBasis q b).repr x S = 0) :
    x = algebraMap K (Clf q) ((clfBasis q b).repr x ∅) := by
  conv_lhs => rw [← (clfBasis q b).sum_repr x]
  rw [Fintype.sum_eq_single ∅ (fun S hS => by rw [h S hS, zero_smul]), clfBasis_empty,
    Algebra.algebraMap_eq_smul_one]

end Center


section CenterMain

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

/-- **`Z(C) = K[J]` for `n` odd** (corollary L2159, item 1). -/
theorem center_eq_adjoin_Jelt (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) :
    Subalgebra.center K (Clf q) = Algebra.adjoin K {Jelt q b} := by
  apply le_antisymm
  · intro x hx
    have hfix := (mem_center_iff_fixed hb hnd x).mp hx
    rw [eq_add_smul_Jelt hb hn.pos (fun S h1 h2' =>
      repr_eq_zero_of_fixed h2 hb hfix (Finset.nonempty_iff_ne_empty.mpr h1) (Or.inl h2'))]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Jelt_mem_center hb b.span_eq hn))

/-- **`Z(C) = K` for `n` even**, i.e. `C` is central over `K` (corollary L2159, item 2). -/
theorem isCentral_of_even (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Even n) : Algebra.IsCentral K (Clf q) := by
  refine ⟨fun x hx => ?_⟩
  have hfix := (mem_center_iff_fixed hb hnd x).mp hx
  rw [eq_algebraMap_of_repr (b := b) (fun S hS =>
    repr_eq_zero_of_fixed h2 hb hfix (Finset.nonempty_iff_ne_empty.mpr hS) (Or.inr hn))]
  exact Subalgebra.algebraMap_mem _ _

theorem mul_pair_sq (hb : IsOrthoBasis q b) {i j : Fin n} (hij : i ≠ j) :
    clfι q (b i) * clfι q (b j) * (clfι q (b i) * clfι q (b j)) =
      algebraMap K (Clf q) (-(q (b i) * q (b j))) := by
  calc clfι q (b i) * clfι q (b j) * (clfι q (b i) * clfι q (b j))
      = clfι q (b i) * (clfι q (b j) * clfι q (b i)) * clfι q (b j) := by noncomm_ring
    _ = -((clfι q (b i) * clfι q (b i)) * (clfι q (b j) * clfι q (b j))) := by
        rw [anticomm hb (Ne.symm hij)]; noncomm_ring
    _ = _ := by rw [clfι_basis_sq, clfι_basis_sq, ← map_mul, ← map_neg]; ring_nf

theorem pair_mul_eq_tau (hb : IsOrthoBasis q b) (i j : Fin n) (y : Clf q) :
    clfι q (b i) * clfι q (b j) * y =
      tau hb i (tau hb j y) * (clfι q (b i) * clfι q (b j)) := by
  rw [mul_assoc, comm_tau hb j, ← mul_assoc, comm_tau hb i, mul_assoc]

theorem fixed2_of_mem_center_even (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
    {y : CliffordAlgebra.even (-q)} (hy : y ∈ Subalgebra.center K (CliffordAlgebra.even (-q))) :
    ∀ i j, i ≠ j → tau hb i (tau hb j (y : Clf q)) = y := by
  intro i j hij
  have hc := Subalgebra.mem_center_iff.mp hy
    ⟨clfι q (b i) * clfι q (b j), ι_mul_ι_mem_evenOdd_zero _ _ _⟩
  have hc' : clfι q (b i) * clfι q (b j) * (y : Clf q) =
      (y : Clf q) * (clfι q (b i) * clfι q (b j)) := congrArg Subtype.val hc
  refine cancel_right (neg_ne_zero.mpr (mul_ne_zero (hnd i) (hnd j))) (mul_pair_sq hb hij) ?_
  rw [← pair_mul_eq_tau, hc']

theorem odd_card_ne (hn : Odd n) : ((Finset.univ : Finset (Fin n)).card : ZMod 2) ≠ 0 := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact fun h => (Nat.not_even_iff_odd.mpr hn) ((ZMod.natCast_eq_zero_iff_even).mp h)

/-- **`Z(C_+) = K[J]` for `n` even** (corollary L2159, item 2). -/
theorem center_even_eq_adjoin_Jelt (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Even n) :
    Subalgebra.center K (CliffordAlgebra.even (-q)) =
      Algebra.adjoin K {(⟨Jelt q b, Jelt_mem_even hn⟩ : CliffordAlgebra.even (-q))} := by
  apply le_antisymm
  · intro y hy
    have hfix := fixed2_of_mem_center_even hb hnd hy
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : (y : Clf q) = algebraMap K _ ((clfBasis q b).repr y ∅) :=
        eq_algebraMap_of_repr (b := b) (fun S hS => absurd (Subsingleton.elim S ∅) hS)
      have : y = algebraMap K _ ((clfBasis q b).repr y ∅) := Subtype.ext this
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    · have e := eq_add_smul_Jelt (x := (y : Clf q)) hb hpos (fun S h1 h2' =>
        repr_eq_zero_of_fixed2 h2 hb hfix (Finset.nonempty_iff_ne_empty.mpr h1) h2')
      have : y = algebraMap K _ ((clfBasis q b).repr y ∅) +
          (clfBasis q b).repr y Finset.univ • ⟨Jelt q b, Jelt_mem_even hn⟩ := Subtype.ext e
      rw [this]
      exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (Jelt_mem_center_even hb b.span_eq hn))

/-- **`Z(C_+) = K` for `n` odd** (corollary L2159, item 1: `C_+` is central over `K`). -/
theorem isCentral_even_of_odd (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) : Algebra.IsCentral K (CliffordAlgebra.even (-q)) := by
  refine ⟨fun y hy => ?_⟩
  have hfix := fixed2_of_mem_center_even hb hnd hy
  have hy0 : (y : Clf q) ∈ evenOdd (-q) 0 := y.2
  have e : (y : Clf q) = algebraMap K _ ((clfBasis q b).repr y ∅) :=
    eq_algebraMap_of_repr (b := b) (fun S hS => by
      by_cases hU : S = Finset.univ
      · subst hU; exact clfBasis_repr_of_mem_evenOdd q b hy0 (odd_card_ne hn)
      · exact repr_eq_zero_of_fixed2 h2 hb hfix (Finset.nonempty_iff_ne_empty.mpr hS) hU)
  have : y = algebraMap K _ ((clfBasis q b).repr y ∅) := Subtype.ext e
  rw [this]; exact Subalgebra.algebraMap_mem _ _

end CenterMain


/-! ### Simplicity -/

section Simple

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

theorem sgn_cases (i : Fin n) (S : Finset (Fin n)) : sgn K i S = 1 ∨ sgn K i S = -1 := by
  unfold sgn
  rcases neg_one_pow_eq_or K S.card with h | h <;> split_ifs <;> simp [h]

theorem smul_mem_ideal (I : TwoSidedIdeal (Clf q)) (c : K) {x : Clf q} (hx : x ∈ I) :
    c • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hx

theorem tau_mem (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) (I : TwoSidedIdeal (Clf q))
    {x : Clf q} (hx : x ∈ I) (i : Fin n) : tau hb i x ∈ I := by
  have hc : -q (b i) ≠ 0 := neg_ne_zero.mpr (hnd i)
  have h1 : tau hb i x * algebraMap K _ (-q (b i)) ∈ I := by
    rw [← clfι_basis_sq, ← mul_assoc, ← comm_tau]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)
  have : tau hb i x = tau hb i x * algebraMap K _ (-q (b i)) * algebraMap K _ (-q (b i))⁻¹ := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  rw [this]; exact I.mul_mem_right _ _ h1

open Classical in
/-- The joint-eigenspace projections `∏_{i ∈ F} (1 + sgn_i(S) τ_i)/2` preserve every ideal. -/
theorem exists_proj (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
    (I : TwoSidedIdeal (Clf q)) (S : Finset (Fin n)) (F : Finset (Fin n)) :
    ∃ P : Clf q →ₗ[K] Clf q, (∀ x ∈ I, P x ∈ I) ∧ ∀ x T, (clfBasis q b).repr (P x) T =
      if (∀ i ∈ F, sgn K i T = sgn K i S) then (clfBasis q b).repr x T else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun x hx => hx, by simp⟩
  | insert i F hi ih =>
    obtain ⟨P, hPI, hP⟩ := ih
    refine ⟨(2⁻¹ : K) • (LinearMap.id + sgn K i S • (tau hb i).toLinearMap) ∘ₗ P, ?_, ?_⟩
    · intro x hx
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, AlgHom.toLinearMap_apply]
      exact smul_mem_ideal I _ (I.add_mem (hPI x hx)
        (smul_mem_ideal I _ (tau_mem hb hnd I (hPI x hx) i)))
    · intro x T
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, map_smul, map_add, Finsupp.smul_apply,
        Finsupp.add_apply, smul_eq_mul, repr_tau, Finset.forall_mem_insert]
      rw [hP]
      by_cases hc : sgn K i T = sgn K i S
      · rw [hc, ← mul_assoc, sgn_mul_self]
        simp only [true_and]
        field_simp
        ring
      · have hm : sgn K i S * sgn K i T = -1 := by
          rcases sgn_cases (K := K) i S with h | h <;> rcases sgn_cases (K := K) i T with h' | h' <;>
            rw [h, h'] at hc ⊢ <;> simp_all
        rw [← mul_assoc, hm]
        simp only [hc, false_and, ite_false]
        ring

theorem exists_ne_zero_of_ne_bot (I : TwoSidedIdeal (Clf q)) (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 := by
  by_contra h
  push Not at h
  exact hI (eq_bot_iff.mpr fun x hx => by rw [TwoSidedIdeal.mem_bot]; exact h x hx)

open Classical in
/-- **Simplicity criterion.** If every nonzero central element of `Clf(W,q)` is a unit, then
`Clf(W,q)` is a simple ring. -/
theorem isSimpleRing_of_isUnit (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0)
    (hunit : ∀ z ∈ Subalgebra.center K (Clf q), z ≠ 0 → IsUnit z) : IsSimpleRing (Clf q) := by
  have : Nontrivial (Clf q) := (algebraMap_injective_of_basis q b).nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_of_ne_bot I hI
  obtain ⟨S, hS⟩ : ∃ S, (clfBasis q b).repr x S ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 ((clfBasis q b).ext_elem_iff.mpr (by simpa using h))
  obtain ⟨P, hPI, hP⟩ := exists_proj h2 hb hnd I S Finset.univ
  set z := P x with hz
  have hzI : z ∈ I := hPI x hxI
  have hzS : (clfBasis q b).repr z S ≠ 0 := by rw [hz, hP]; simpa using hS
  have hz0 : z ≠ 0 := fun h => hzS (by rw [h, map_zero, Finsupp.zero_apply])
  have htz : ∀ i, tau hb i z = sgn K i S • z := by
    intro i
    refine (clfBasis q b).ext_elem fun T => ?_
    rw [repr_tau, map_smul, Finsupp.smul_apply, smul_eq_mul, hz, hP]
    split_ifs with hc
    · rw [hc i (Finset.mem_univ _)]
    · simp
  set w := z * gammaS q b S
  have hwI : w ∈ I := I.mul_mem_right _ _ hzI
  have hw0 : w ≠ 0 := by
    intro h
    have e : w * bar q (gammaS q b S) = z * algebraMap K _ (∏ i ∈ S, q (b i)) := by
      simp only [w, mul_assoc, gammaS_mul_bar_self]
    rw [h, zero_mul, ← Algebra.commutes, ← Algebra.smul_def] at e
    exact hz0 ((smul_eq_zero.mp e.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hnd i))
  have hwc : w ∈ Subalgebra.center K (Clf q) := by
    rw [mem_center_iff_fixed hb hnd]
    intro i
    simp only [w, map_mul, htz, tau_gammaS hb, smul_mul_smul_comm, sgn_mul_self, one_smul]
  obtain ⟨u, hu⟩ := hunit w hwc hw0
  have : (1 : Clf q) ∈ I := by
    have := I.mul_mem_right _ (↑u⁻¹ : Clf q) hwI
    rwa [← hu, Units.mul_inv] at this
  exact (TwoSidedIdeal.one_mem_iff I).mp this

/-- **`C` is central simple over `K` for `n` even** (corollary L2159, item 2). -/
theorem isSimpleRing_of_even (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Even n) : IsSimpleRing (Clf q) := by
  refine isSimpleRing_of_isUnit h2 hb hnd fun z hz hz0 => ?_
  have := isCentral_of_even h2 hb hnd hn
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff K).mp hz
  have ha : a ≠ 0 := by rintro rfl; exact hz0 (map_zero _)
  exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap K (Clf q))

end Simple


/-! ### `n` odd: `C` is simple when `J^2` is not a square, and `Z(C) ≅ K[t]/(t^2 - J^2)` -/

section Odd

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

open Polynomial

theorem mul_conj (hb : IsOrthoBasis q b) (a c : K) :
    (algebraMap K (Clf q) a + c • Jelt q b) * (algebraMap K (Clf q) a - c • Jelt q b) =
      algebraMap K (Clf q) (a ^ 2 - c ^ 2 * Jscalar q b) ∧
    (algebraMap K (Clf q) a - c • Jelt q b) * (algebraMap K (Clf q) a + c • Jelt q b) =
      algebraMap K (Clf q) (a ^ 2 - c ^ 2 * Jscalar q b) := by
  have e1 : algebraMap K (Clf q) a + c • Jelt q b = aeval (Jelt q b) (C a + C c * X) := by
    simp [Algebra.smul_def]
  have e2 : algebraMap K (Clf q) a - c • Jelt q b = aeval (Jelt q b) (C a - C c * X) := by
    simp [Algebra.smul_def]
  have key : ∀ u v : K[X], u * v = (C a + C c * X) * (C a - C c * X) →
      aeval (Jelt q b) (u * v) = algebraMap K (Clf q) (a ^ 2 - c ^ 2 * Jscalar q b) := by
    intro u v huv
    have : (C a + C c * X) * (C a - C c * X) =
        C (a ^ 2 - c ^ 2 * Jscalar q b) - C (c ^ 2) * (X ^ 2 - C (Jscalar q b)) := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [huv, this, map_sub, map_mul, aeval_Jelt hb, mul_zero, sub_zero, aeval_C]
  rw [e1, e2, ← map_mul, ← map_mul]
  exact ⟨key _ _ rfl, key _ _ (mul_comm _ _)⟩

theorem isUnit_of_mul_eq {z z' : Clf q} {r : K} (hr : r ≠ 0)
    (h1 : z * z' = algebraMap K _ r) (h2 : z' * z = algebraMap K _ r) : IsUnit z := by
  have hinv : r⁻¹ • algebraMap K (Clf q) r = 1 := by
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr, map_one]
  exact ⟨⟨z, r⁻¹ • z', by rw [mul_smul_comm, h1, hinv], by rw [smul_mul_assoc, h2, hinv]⟩, rfl⟩

theorem isUnit_of_mem_center_odd (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b)
    {z : Clf q} (hz : z ∈ Subalgebra.center K (Clf q)) (hz0 : z ≠ 0) : IsUnit z := by
  have hfix := (mem_center_iff_fixed hb hnd z).mp hz
  have e := eq_add_smul_Jelt hb hn.pos (x := z) (fun S h1 h2' =>
    repr_eq_zero_of_fixed h2 hb hfix (Finset.nonempty_iff_ne_empty.mpr h1) (Or.inl h2'))
  set a := (clfBasis q b).repr z ∅
  set c := (clfBasis q b).repr z Finset.univ
  have hr : a ^ 2 - c ^ 2 * Jscalar q b ≠ 0 := by
    intro h0
    by_cases hc : c = 0
    · apply hz0
      rw [e, hc, zero_smul, add_zero]
      have : a = 0 := by rw [hc] at h0; simpa using h0
      rw [this, map_zero]
    · exact hns (a / c) (by field_simp; linear_combination h0)
  obtain ⟨m1, m2⟩ := mul_conj hb a c
  rw [e]
  exact isUnit_of_mul_eq hr m1 m2

/-- **`C` is a simple ring for `n` odd when `-Disc q` (equivalently `J^2`) is not a square**
(corollary L2159, item 1). Together with `isField_center_of_odd`, `C` is central simple over
the field `Z(C)`. -/
theorem isSimpleRing_of_odd (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b) :
    IsSimpleRing (Clf q) :=
  isSimpleRing_of_isUnit h2 hb hnd fun _ hz hz0 =>
    isUnit_of_mem_center_odd h2 hb hnd hn hns hz hz0

theorem isField_center_of_isUnit (_hb : IsOrthoBasis q b)
    (hunit : ∀ z ∈ Subalgebra.center K (Clf q), z ≠ 0 → IsUnit z) :
    IsField (Subalgebra.center K (Clf q)) := by
  have : Nontrivial (Clf q) := (algebraMap_injective_of_basis q b).nontrivial
  refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩,
    fun x y => Subtype.ext (Subalgebra.mem_center_iff.mp y.2 x), fun {x} hx => ?_⟩
  have hx0 : (x : Clf q) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨u, hu⟩ := hunit x x.2 hx0
  have hmem : (↑u⁻¹ : Clf q) ∈ Subalgebra.center K (Clf q) := by
    rw [Subalgebra.mem_center_iff]
    intro g
    have hc := Subalgebra.mem_center_iff.mp x.2 g
    rw [← hu] at hc
    calc g * ↑u⁻¹ = ↑u⁻¹ * (↑u * g) * ↑u⁻¹ := by simp [← mul_assoc]
      _ = ↑u⁻¹ * (g * ↑u) * ↑u⁻¹ := by rw [hc]
      _ = ↑u⁻¹ * g := by simp [mul_assoc]
  exact ⟨⟨_, hmem⟩, Subtype.ext (by simp [← hu])⟩

/-- **`Z(C)` is a field for `n` odd when `J^2` is not a square** (corollary L2159, item 1). -/
theorem isField_center_of_odd (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b) :
    IsField (Subalgebra.center K (Clf q)) :=
  isField_center_of_isUnit hb fun _ hz hz0 => isUnit_of_mem_center_odd h2 hb hnd hn hns hz hz0

theorem repr_add_smul_Jelt (hb : IsOrthoBasis q b) (hn : 0 < n) (a c : K) :
    (clfBasis q b).repr (algebraMap K (Clf q) a + c • Jelt q b) ∅ = a ∧
    (clfBasis q b).repr (algebraMap K (Clf q) a + c • Jelt q b) Finset.univ = c := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty.symm
  rw [Algebra.algebraMap_eq_smul_one, ← clfBasis_empty (q := q) (b := b), ← gammaS_univ,
    ← clfBasis_eq_gammaS hb]
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, hne, hne.symm, ite_true, ite_false, mul_one, mul_zero]
  simp

/-- `adjoinRootToCenter` (from `CSA.lean`) for an orthogonal basis. -/
noncomputable def rootMap (hb : IsOrthoBasis q b) :
    AdjoinRoot (X ^ 2 - C (Jscalar q b)) →ₐ[K] Clf q :=
  adjoinRootToCenter (q := q) (γ := ⇑b) (fun i j h => hb i j h)

theorem rootMap_mk (hb : IsOrthoBasis q b) (p : K[X]) :
    rootMap hb (AdjoinRoot.mk _ p) = aeval (Jelt q b) p := rfl

theorem rootMap_root (hb : IsOrthoBasis q b) :
    rootMap hb (AdjoinRoot.root _) = Jelt q b := adjoinRootToCenter_root _

theorem monic_g (c : K) : (X ^ 2 - C c).Monic := monic_X_pow_sub_C _ two_ne_zero

theorem natDegree_g (c : K) : (X ^ 2 - C c).natDegree = 2 := natDegree_X_pow_sub_C

/-- Every element of `K[t]/(t^2 - c)` is `a + c' t`. -/
theorem adjoinRoot_eq_linear (c : K) (y : AdjoinRoot (X ^ 2 - C c)) :
    ∃ a c' : K, y = AdjoinRoot.mk _ (C c' * X + C a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have hg1 : (X ^ 2 - C c : K[X]) ≠ 1 := fun h => by
    have := natDegree_g c; rw [h, natDegree_one] at this; exact absurd this (by norm_num)
  have hmk : AdjoinRoot.mk (X ^ 2 - C c) p = AdjoinRoot.mk _ (p %ₘ (X ^ 2 - C c)) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨p /ₘ (X ^ 2 - C c), by rw [modByMonic_eq_sub_mul_div]; ring⟩
  have hr : (p %ₘ (X ^ 2 - C c)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (monic_g c) hg1; rw [natDegree_g] at this; omega
  exact ⟨_, _, by rw [hmk, ← eq_X_add_C_of_natDegree_le_one hr]⟩

/-- The map `K[t]/(t^2 - J^2) → C`, `t ↦ J`, is injective (`n ≥ 1`). -/
theorem rootMap_injective (hb : IsOrthoBasis q b) (hn : 0 < n) :
    Function.Injective (rootMap hb) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, c, rfl⟩ := adjoinRoot_eq_linear _ y
  rw [rootMap_mk] at hy
  simp only [map_add, map_mul, aeval_C, aeval_X] at hy
  have hy' : algebraMap K (Clf q) a + c • Jelt q b = 0 := by
    rw [← hy, Algebra.smul_def, add_comm]
  obtain ⟨h0, h1⟩ := repr_add_smul_Jelt hb hn a c
  rw [hy'] at h0 h1
  simp only [map_zero, Finsupp.zero_apply] at h0 h1
  rw [← h0, ← h1]
  simp

theorem range_rootMap (hb : IsOrthoBasis q b) :
    (rootMap hb).range = Algebra.adjoin K {Jelt q b} := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    change rootMap hb (AdjoinRoot.mk _ p) ∈ _
    rw [rootMap_mk, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨AdjoinRoot.root _, rootMap_root hb⟩)

/-- **`Z(C) ≅ K[t]/(t^2 - J^2)` for `n` odd** (corollary L2159, item 1; `J^2 = -Disc q`
modulo squares, `neg_discRepOdd_eq_sq_mul_Jscalar`). -/
noncomputable def centerEquivAdjoinRoot (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) :
    AdjoinRoot (X ^ 2 - C (Jscalar q b)) ≃ₐ[K] Subalgebra.center K (Clf q) :=
  (AlgEquiv.ofInjective _ (rootMap_injective hb hn.pos)).trans
    (Subalgebra.equivOfEq _ _ (by rw [range_rootMap, center_eq_adjoin_Jelt h2 hb hnd hn]))

theorem centerEquivAdjoinRoot_root (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Odd n) :
    (centerEquivAdjoinRoot h2 hb hnd hn (AdjoinRoot.root _) : Clf q) = Jelt q b :=
  rootMap_root hb

end Odd


/-! ### The isomorphism `Clf(q(γ_n) q|_{⟨γ_1,…,γ_{n-1}⟩}) ≅ C_+` -/

section ToEven

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {m : ℕ} {b : Basis (Fin (m + 1)) K W}

variable (b) in
/-- `V = ⟨γ_1, …, γ_{n-1}⟩` (here `n = m + 1`, `γ_n = b (Fin.last m)`). -/
noncomputable abbrev Vsub : Submodule K W := Submodule.span K (Set.range (b ∘ Fin.castSucc))

theorem polar_Vsub (hb : IsOrthoBasis q b) : ∀ v ∈ Vsub b, polar q v (b (Fin.last m)) = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb _ _ (Fin.castSucc_ne_last i)
  | zero => exact polar_zero_left (Q := q) _
  | add x y _ _ hx hy => rw [polar_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [polar_smul_left, hx, smul_zero]

variable (b) in
/-- The basis `γ_1, …, γ_{n-1}` of `V`. -/
noncomputable def bV : Basis (Fin m) K (Vsub b) :=
  Basis.span (b.linearIndependent.comp _ (Fin.castSucc_injective m))

theorem bV_apply (i : Fin m) : (bV b i : W) = b (Fin.castSucc i) := by
  rw [bV, Basis.span_apply]; rfl

variable (q b) in
/-- The form `q(γ_n) q|_V` on `V`. -/
noncomputable abbrev qV : QuadraticForm K (Vsub b) := q (b (Fin.last m)) • q.comp (Vsub b).subtype

theorem qV_bV (i : Fin m) : qV q b (bV b i) = q (b (Fin.last m)) * q (b (Fin.castSucc i)) := by
  simp [bV_apply]

theorem isOrthoBasis_bV (hb : IsOrthoBasis q b) : IsOrthoBasis (qV q b) (bV b) := by
  intro i j hij
  simp only [polar, smul_apply, QuadraticMap.comp_apply, Submodule.subtype_apply,
    Submodule.coe_add, bV_apply, smul_eq_mul]
  have := hb (Fin.castSucc i) (Fin.castSucc j) (fun h => hij (Fin.castSucc_injective m h))
  simp only [polar] at this
  linear_combination q (b (Fin.last m)) * this

theorem qV_bV_ne_zero (hnd : ∀ i, q (b i) ≠ 0) (i : Fin m) : qV q b (bV b i) ≠ 0 := by
  rw [qV_bV]; exact mul_ne_zero (hnd _) (hnd _)

variable (hb : IsOrthoBasis q b)

/-- The algebra map `Clf(q(γ_n) q|_V) → C_+`, `v ↦ v γ_n` (proof of the corollary, L2171). -/
noncomputable def toEvenB : Clf (qV q b) →ₐ[K] CliffordAlgebra.even (-q) :=
  toEven (Vsub b) (b (Fin.last m)) (polar_Vsub hb)

theorem toEvenB_ι (v : Vsub b) :
    (toEvenB hb (clfι _ v) : Clf q) = clfι q v * clfι q (b (Fin.last m)) :=
  toEven_ι _ _ _ v

theorem mem_range_of {z : Clf q} (hz : z ∈ CliffordAlgebra.even (-q))
    (h : ∃ x, (toEvenB hb x : Clf q) = z) : (⟨z, hz⟩ : CliffordAlgebra.even (-q)) ∈ (toEvenB hb).range := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Subtype.ext hx⟩

theorem toEvenB_surjective (hnd : ∀ i, q (b i) ≠ 0) : Function.Surjective (toEvenB hb) := by
  have hl : q (b (Fin.last m)) ≠ 0 := hnd _
  have base : ∀ i j, (CliffordAlgebra.even.ι (-q)).bilin (b i) (b j) ∈ (toEvenB hb).range := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        refine mem_range_of hb _ ⟨algebraMap K _ (-q (b (Fin.last m))), ?_⟩
        rw [AlgHom.commutes]
        exact (clfι_basis_sq (q := q) (b := b) _).symm
      | cast j =>
        refine mem_range_of hb _ ⟨-clfι _ (bV b j), ?_⟩
        rw [map_neg, Subalgebra.coe_neg, toEvenB_ι, bV_apply,
          anticomm hb (Fin.castSucc_ne_last j), neg_neg]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        refine mem_range_of hb _ ⟨clfι _ (bV b i), ?_⟩
        rw [toEvenB_ι, bV_apply]
      | cast j =>
        refine mem_range_of hb _ ⟨(q (b (Fin.last m)))⁻¹ • (clfι _ (bV b i) * clfι _ (bV b j)), ?_⟩
        rw [map_smul, map_mul, Subalgebra.coe_smul, Subalgebra.coe_mul, toEvenB_ι, toEvenB_ι,
          bV_apply, bV_apply]
        change _ = clfι q (b (Fin.castSucc i)) * clfι q (b (Fin.castSucc j))
        have e : clfι q (b (Fin.castSucc i)) * clfι q (b (Fin.last m)) *
            (clfι q (b (Fin.castSucc j)) * clfι q (b (Fin.last m))) =
            q (b (Fin.last m)) • (clfι q (b (Fin.castSucc i)) * clfι q (b (Fin.castSucc j))) := by
          calc _ = clfι q (b (Fin.castSucc i)) * (clfι q (b (Fin.last m)) *
                clfι q (b (Fin.castSucc j))) * clfι q (b (Fin.last m)) := by noncomm_ring
            _ = -(clfι q (b (Fin.castSucc i)) * clfι q (b (Fin.castSucc j)) *
                (clfι q (b (Fin.last m)) * clfι q (b (Fin.last m)))) := by
                rw [anticomm hb (Fin.castSucc_ne_last j).symm]; noncomm_ring
            _ = _ := by
                rw [clfι_basis_sq, map_neg, mul_neg, neg_neg, ← Algebra.commutes,
                  ← Algebra.smul_def]
        rw [e, smul_smul, inv_mul_cancel₀ hl, one_smul]
  have all : ∀ m₁ m₂, (CliffordAlgebra.even.ι (-q)).bilin m₁ m₂ ∈ (toEvenB hb).range := by
    intro m₁ m₂
    rw [← b.sum_repr m₁, ← b.sum_repr m₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (base j i) _) _
  rintro ⟨x, hx⟩
  have hx' : x ∈ evenOdd (-q) 0 := hx
  have key : ∀ x (hx : x ∈ evenOdd (-q) 0),
      (⟨x, hx⟩ : CliffordAlgebra.even (-q)) ∈ (toEvenB hb).range := by
    intro x hx
    induction x, hx using even_induction with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | ι_mul_ι_mul m₁ m₂ x hx ih => exact Subalgebra.mul_mem _ (all m₁ m₂) ih
  exact key x hx'

end ToEven


section Dim

variable {K : Type*} [Field K]

theorem finrank_clf {W' : Type*} [AddCommGroup W'] [Module K W'] (q' : QuadraticForm K W')
    {I : Type*} [Fintype I] [LinearOrder I] (b' : Basis I K W') :
    finrank K (Clf q') = 2 ^ Fintype.card I := by
  rw [Module.finrank_eq_card_basis (clfBasis q' b'), Fintype.card_finset]

variable {W : Type*} [AddCommGroup W] [Module K W] {q : QuadraticForm K W} {m : ℕ}
  {b : Basis (Fin (m + 1)) K W}

instance instFiniteEven [FiniteDimensional K W] :
    FiniteDimensional K (CliffordAlgebra.even (-q)) :=
  Module.Finite.of_injective (CliffordAlgebra.even (-q)).val.toLinearMap Subtype.val_injective

theorem le_finrank_even (b : Basis (Fin (m + 1)) K W) : 2 ^ m ≤ finrank K (CliffordAlgebra.even (-q)) := by
  have : FiniteDimensional K W := Module.Finite.of_basis b
  let f : {S : Finset (Fin (m + 1)) // (S.card : ZMod 2) = 0} → CliffordAlgebra.even (-q) :=
    fun S => ⟨clfBasis q b S, by have := clfBasis_mem_evenOdd q b S.1; rw [S.2] at this; exact this⟩
  have hli : LinearIndependent K f := by
    apply LinearIndependent.of_comp (CliffordAlgebra.even (-q)).val.toLinearMap
    exact (clfBasis q b).linearIndependent.comp _ Subtype.val_injective
  have := hli.fintype_card_le_finrank
  rwa [card_even_finset 0, Fintype.card_fin, Nat.add_sub_cancel] at this

variable (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)

include hb hnd in
theorem toEvenB_bijective : Function.Bijective (toEvenB hb) := by
  have : FiniteDimensional K W := Module.Finite.of_basis b
  have hs := toEvenB_surjective hb hnd
  have h1 : finrank K (Clf (qV q b)) = 2 ^ m := by rw [finrank_clf _ (bV b), Fintype.card_fin]
  have h2 : finrank K (CliffordAlgebra.even (-q)) ≤ finrank K (Clf (qV q b)) := by
    have := LinearMap.finrank_range_le (toEvenB hb).toLinearMap
    rwa [LinearMap.range_eq_top.mpr hs, finrank_top] at this
  have heq : finrank K (Clf (qV q b)) = finrank K (CliffordAlgebra.even (-q)) := by
    have := le_finrank_even (q := q) b; omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq (f := (toEvenB hb).toLinearMap)).mpr hs, hs⟩

/-- **The isomorphism `Clf(q(γ_n) q|_{⟨γ_1,…,γ_{n-1}⟩}) ≅ C_+`, `γ_i ↦ γ_i γ_n`** (proof of the
corollary, L2171). -/
noncomputable def toEvenEquiv : Clf (qV q b) ≃ₐ[K] CliffordAlgebra.even (-q) :=
  AlgEquiv.ofBijective (toEvenB hb) (toEvenB_bijective hb hnd)

include hb hnd in
theorem finrank_even : finrank K (CliffordAlgebra.even (-q)) = 2 ^ m := by
  rw [← (toEvenEquiv hb hnd).toLinearEquiv.finrank_eq, finrank_clf _ (bV b), Fintype.card_fin]

end Dim


/-! ### `C_+` via `toEvenEquiv` -/

section EvenPart

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {m : ℕ} {b : Basis (Fin (m + 1)) K W}

theorem Jscalar_ne_zero {n : ℕ} {b : Basis (Fin n) K W} (hnd : ∀ i, q (b i) ≠ 0) :
    Jscalar q b ≠ 0 := by
  unfold Jscalar
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hnd i)

/-- For `n = m + 1` even, `J_V^2 = (q(γ_n)^{(m-1)/2})^2 J^2`, so `J_V^2` and `J^2` agree modulo
squares. -/
theorem Jscalar_qV (hm : Odd m) :
    Jscalar (qV q b) (bV b) = (q (b (Fin.last m)) ^ (m / 2)) ^ 2 * Jscalar q b := by
  obtain ⟨k, rfl⟩ := hm
  unfold Jscalar
  simp_rw [qV_bV]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_castSucc (fun i => q (b i))]
  have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have h2 : (2 * k + 1 + 1) * (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1) * (k + 1) + 2 * (k + 1) := by
    rw [show (2 * k + 1 + 1) * (2 * k + 1 + 1 + 1) = 2 * ((2 * k + 1) * (k + 1) + 2 * (k + 1)) by
      ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have h3 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, h3, pow_add (-1 : K) _ (2 * (k + 1)), pow_mul (-1 : K) 2, neg_one_sq, one_pow,
    mul_one]
  ring

theorem not_square_qV (hm : Odd m) (hnd : ∀ i, q (b i) ≠ 0)
    (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b) : ∀ s : K, s ^ 2 ≠ Jscalar (qV q b) (bV b) := by
  intro s hs
  rw [Jscalar_qV hm] at hs
  have ht : q (b (Fin.last m)) ^ (m / 2) ≠ 0 := pow_ne_zero _ (hnd _)
  exact hns (s / q (b (Fin.last m)) ^ (m / 2)) (by rw [div_pow, hs]; field_simp)

theorem square_qV (hm : Odd m) {s : K} (hs : Jscalar q b = s ^ 2) :
    Jscalar (qV q b) (bV b) = (q (b (Fin.last m)) ^ (m / 2) * s) ^ 2 := by
  rw [Jscalar_qV hm, hs]; ring

variable (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
include h2 hb hnd

/-- **`C_+` is a simple ring for `n = m + 1` odd** (corollary L2159, item 1; with
`isCentral_even_of_odd`, `C_+` is central simple over `K`). -/
theorem isSimpleRing_even_of_odd (hm : Even m) : IsSimpleRing (CliffordAlgebra.even (-q)) :=
  IsSimpleRing.of_ringEquiv (toEvenEquiv hb hnd).toRingEquiv
    (isSimpleRing_of_even h2 (isOrthoBasis_bV hb) (qV_bV_ne_zero hnd) hm)

/-- **`C_+` is a simple ring for `n = m + 1` even when `Disc q` (equivalently `J^2`) is not a
square** (corollary L2159, item 2). -/
theorem isSimpleRing_even_of_even (hm : Odd m) (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b) :
    IsSimpleRing (CliffordAlgebra.even (-q)) :=
  IsSimpleRing.of_ringEquiv (toEvenEquiv hb hnd).toRingEquiv
    (isSimpleRing_of_odd h2 (isOrthoBasis_bV hb) (qV_bV_ne_zero hnd) hm
      (not_square_qV hm hnd hns))

end EvenPart


/-! ### `Z(C_+) ≅ K[t]/(t^2 - J^2)` for `n` even -/

section CenterEven

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

open Polynomial

theorem rootMap_mem_even (hb : IsOrthoBasis q b) (hn : Even n) (y) :
    rootMap hb y ∈ CliffordAlgebra.even (-q) := by
  have : rootMap hb y ∈ (rootMap hb).range := ⟨y, rfl⟩
  rw [range_rootMap] at this
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Jelt_mem_even hn)) this

/-- The map `K[t]/(t^2 - J^2) → C_+`, `t ↦ J` (`n` even). -/
noncomputable def rootMapE (hb : IsOrthoBasis q b) (hn : Even n) :
    AdjoinRoot (X ^ 2 - C (Jscalar q b)) →ₐ[K] CliffordAlgebra.even (-q) :=
  (rootMap hb).codRestrict _ (rootMap_mem_even hb hn)

theorem range_rootMapE (hb : IsOrthoBasis q b) (hn : Even n) :
    (rootMapE hb hn).range =
      Algebra.adjoin K {(⟨Jelt q b, Jelt_mem_even hn⟩ : CliffordAlgebra.even (-q))} := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    have : rootMapE hb hn (AdjoinRoot.mk _ p) =
        aeval (⟨Jelt q b, Jelt_mem_even hn⟩ : CliffordAlgebra.even (-q)) p :=
      Subtype.ext (by rw [aeval_subalgebra_coe]; rfl)
    change rootMapE hb hn (AdjoinRoot.mk _ p) ∈ _
    rw [this, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ⟨AdjoinRoot.root _, Subtype.ext (rootMap_root hb)⟩)

/-- **`Z(C_+) ≅ K[t]/(t^2 - J^2)` for `n ≥ 1` even** (corollary L2159, item 2; `J^2 = Disc q`
modulo squares, `discRep_eq_sq_mul_Jscalar`). -/
noncomputable def centerEvenEquivAdjoinRoot (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Even n) (hpos : 0 < n) :
    AdjoinRoot (X ^ 2 - C (Jscalar q b)) ≃ₐ[K] Subalgebra.center K (CliffordAlgebra.even (-q)) :=
  (AlgEquiv.ofInjective (rootMapE hb hn)
    ((AlgHom.injective_codRestrict _ _ _).mpr (rootMap_injective hb hpos))).trans
    (Subalgebra.equivOfEq _ _ (by rw [range_rootMapE, center_even_eq_adjoin_Jelt h2 hb hnd hn]))

theorem isField_adjoinRoot {c : K} (hns : ∀ s : K, s ^ 2 ≠ c) :
    IsField (AdjoinRoot (X ^ 2 - C c)) := by
  have : Fact (Irreducible (X ^ 2 - C c)) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two hns⟩
  exact Field.toIsField _

/-- **`Z(C_+)` is a field for `n ≥ 1` even when `J^2` is not a square** (corollary L2159,
item 2; with `isSimpleRing_even_of_even`, `C_+` is central simple over the field `Z(C_+)`). -/
theorem isField_center_even (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hn : Even n) (hpos : 0 < n)
    (hns : ∀ s : K, s ^ 2 ≠ Jscalar q b) :
    IsField (Subalgebra.center K (CliffordAlgebra.even (-q))) :=
  MulEquiv.isField (isField_adjoinRoot hns)
    (centerEvenEquivAdjoinRoot h2 hb hnd hn hpos).symm.toMulEquiv

end CenterEven


/-! ### `C ≅ C_+ ⊗_K Z(C)` for `n` odd, and the split cases -/

section Tensor

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {m : ℕ} {b : Basis (Fin (m + 1)) K W}

open Polynomial TensorProduct

theorem finrank_adjoinRoot (c : K) : finrank K (AdjoinRoot (X ^ 2 - C c)) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_g c)).finrank]
  exact natDegree_g c

theorem Jelt_mem_evenOdd {n : ℕ} (b : Basis (Fin n) K W) :
    Jelt q b ∈ evenOdd (-q) (n : ZMod 2) := by
  have := lprod_mem_evenOdd (Q := -q) (List.ofFn b)
  rwa [List.length_ofFn, ← Jelt_eq_lprod] at this

/-- The multiplication map `C_+ ⊗_K Z(C) → C`. -/
noncomputable def tensorMap : CliffordAlgebra.even (-q) ⊗[K] Subalgebra.center K (Clf q) →ₐ[K]
    Clf q :=
  Algebra.TensorProduct.lift (CliffordAlgebra.even (-q)).val (Subalgebra.center K (Clf q)).val
    (fun x y => show Commute ((CliffordAlgebra.even (-q)).val x)
      ((Subalgebra.center K (Clf q)).val y) from Subalgebra.mem_center_iff.mp y.2 x)

theorem tensorMap_tmul (x : CliffordAlgebra.even (-q)) (y : Subalgebra.center K (Clf q)) :
    tensorMap (x ⊗ₜ y) = (x : Clf q) * y :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
include h2 hb hnd

omit h2 in
theorem tensorMap_surjective (hm : Even m) : Function.Surjective (tensorMap (q := q)) := by
  have hn : Odd (m + 1) := hm.add_one
  have hJ := Jelt_mem_center (q := q) (γ := b) hb b.span_eq hn
  have hJs := Jscalar_ne_zero (q := q) (b := b) hnd
  have hbase : ∀ i, clfι q (b i) ∈ (tensorMap (q := q)).range := by
    intro i
    have hiJ : clfι q (b i) * Jelt q b ∈ CliffordAlgebra.even (-q) := by
      have := SetLike.mul_mem_graded (ι_mem_evenOdd_one (-q) (b i)) (Jelt_mem_evenOdd (q := q) b)
      have h0 : (1 + ((m + 1 : ℕ) : ZMod 2)) = 0 := by
        rw [show (1 + ((m + 1 : ℕ) : ZMod 2)) = ((m + 2 : ℕ) : ZMod 2) by push_cast; ring]
        exact (ZMod.natCast_eq_zero_iff_even).mpr (by simpa using hm.add (even_two))
      rw [h0] at this; exact this
    refine ⟨((Jscalar q b)⁻¹ • (⟨_, hiJ⟩ : CliffordAlgebra.even (-q))) ⊗ₜ ⟨_, hJ⟩, ?_⟩
    change tensorMap _ = _
    rw [tensorMap_tmul, Subalgebra.coe_smul]
    rw [smul_mul_assoc, mul_assoc, Jelt_mul_Jelt hb, ← Algebra.commutes, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ hJs, one_smul]
  suffices key : ∀ x, x ∈ (tensorMap (q := q)).range from
    fun x => (AlgHom.mem_range _).mp (key x)
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι w =>
    rw [← b.sum_repr w]
    simp only [map_sum, map_smul]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hbase i) _
  | mul x y hx hy => exact Subalgebra.mul_mem _ hx hy
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

/-- **`C ≅ C_+ ⊗_K Z(C)` for `n = m + 1` odd** (corollary L2159, item 1). -/
noncomputable def tensorEquiv (hm : Even m) :
    CliffordAlgebra.even (-q) ⊗[K] Subalgebra.center K (Clf q) ≃ₐ[K] Clf q :=
  AlgEquiv.ofBijective (tensorMap (q := q)) (by
    have : FiniteDimensional K W := Module.Finite.of_basis b
    have : FiniteDimensional K (Subalgebra.center K (Clf q)) :=
      Module.Finite.of_injective (Subalgebra.center K (Clf q)).val.toLinearMap
        Subtype.val_injective
    have hs := tensorMap_surjective hb hnd hm
    have hZ : finrank K (Subalgebra.center K (Clf q)) = 2 := by
      rw [← (centerEquivAdjoinRoot h2 hb hnd hm.add_one).toLinearEquiv.finrank_eq,
        finrank_adjoinRoot]
    have heq : finrank K (CliffordAlgebra.even (-q) ⊗[K] Subalgebra.center K (Clf q)) =
        finrank K (Clf q) := by
      rw [Module.finrank_tensorProduct, finrank_even hb hnd, hZ, finrank_clf _ b,
        Fintype.card_fin, pow_succ]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := (tensorMap (q := q)).toLinearMap)).mpr hs, hs⟩)

end Tensor

section Split

variable {K : Type*} [Field K]

open Polynomial TensorProduct

/-- `K[t]/(t^2 - s^2) ≅ K × K`, `t ↦ (s, -s)`, for `s ≠ 0` and `2 ≠ 0`. -/
noncomputable def adjoinRootSplit (h2 : (2 : K) ≠ 0) {c s : K} (hs : s ≠ 0) (hc : c = s ^ 2) :
    AdjoinRoot (X ^ 2 - C c) ≃ₐ[K] K × K := by
  have h0 : aeval ((s, -s) : K × K) (X ^ 2 - C c) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hc]
    ext <;> simp
  let f : AdjoinRoot (X ^ 2 - C c) →ₐ[K] K × K :=
    Ideal.Quotient.liftₐ _ (aeval ((s, -s) : K × K)) (by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, h0, mul_zero])
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, c', rfl⟩ := adjoinRoot_eq_linear c y
    have e : aeval ((s, -s) : K × K) (C c' * X + C a) = 0 := hy
    simp only [map_add, map_mul, aeval_C, aeval_X] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp at e1 e2
    have ha : a = 0 := by
      have : (2 : K) * a = 0 := by linear_combination e1 + e2
      exact (mul_eq_zero.mp this).resolve_left h2
    have hc' : c' = 0 := by
      rw [ha, add_zero] at e1
      exact (mul_eq_zero.mp e1).resolve_right hs
    rw [ha, hc']; simp
  have : Module.Finite K (AdjoinRoot (X ^ 2 - C c)) := (AdjoinRoot.powerBasis' (monic_g c)).finite
  have heq : finrank K (AdjoinRoot (X ^ 2 - C c)) = finrank K (K × K) := by
    rw [finrank_adjoinRoot, Module.finrank_prod, Module.finrank_self]
  exact AlgEquiv.ofBijective f ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
    (f := f.toLinearMap)).mp hf⟩

variable {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {m : ℕ} {b : Basis (Fin (m + 1)) K W}

/-- **`C ≅ C_+ × C_+` for `n = m + 1` odd when `-Disc q` (equivalently `J^2`) is a square**
(corollary L2159, item 1). -/
theorem nonempty_equiv_prod (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
    (hm : Even m) {s : K} (hs : Jscalar q b = s ^ 2) :
    Nonempty (Clf q ≃ₐ[K] CliffordAlgebra.even (-q) × CliffordAlgebra.even (-q)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl; exact Jscalar_ne_zero hnd (by rw [hs]; ring)
  exact ⟨(tensorEquiv h2 hb hnd hm).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl
      ((centerEquivAdjoinRoot h2 hb hnd hm.add_one).symm.trans (adjoinRootSplit h2 hs0 hs))).trans <|
    (Algebra.TensorProduct.prodRight K K _ K K).trans <|
    AlgEquiv.prodCongr (Algebra.TensorProduct.rid K K _) (Algebra.TensorProduct.rid K K _)⟩

/-- **`C_+` is a product of two central simple `K`-algebras for `n = m + 1 ≥ 2` even when
`Disc q` (equivalently `J^2`) is a square** (corollary L2159, item 2). The factor is
`D = Clf(q(γ_n) q|_V)_+`, with `V = ⟨γ_1,…,γ_{n-1}⟩`. -/
theorem nonempty_even_equiv_prod (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b)
    (hnd : ∀ i, q (b i) ≠ 0) (hm : Odd m) {s : K} (hs : Jscalar q b = s ^ 2) :
    Algebra.IsCentral K (CliffordAlgebra.even (-(qV q b))) ∧
      IsSimpleRing (CliffordAlgebra.even (-(qV q b))) ∧
      Nonempty (CliffordAlgebra.even (-q) ≃ₐ[K]
        CliffordAlgebra.even (-(qV q b)) × CliffordAlgebra.even (-(qV q b))) := by
  obtain ⟨k, rfl⟩ := hm
  have hbV := isOrthoBasis_bV hb
  have hndV := qV_bV_ne_zero hnd
  refine ⟨isCentral_even_of_odd h2 hbV hndV ⟨k, rfl⟩,
    isSimpleRing_even_of_odd h2 hbV hndV ⟨k, by ring⟩, ?_⟩
  obtain ⟨e⟩ := nonempty_equiv_prod h2 hbV hndV ⟨k, by ring⟩ (square_qV ⟨k, rfl⟩ hs)
  exact ⟨(toEvenEquiv hb hnd).symm.trans e⟩

end Split


/-! ### Nondegeneracy -/

section Nondeg

open CliffAuto.Clifford.Decomposition

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {b : Basis (Fin n) K W}

/-- For an orthogonal basis over a field with `2 ≠ 0`, `q` is nondegenerate iff every `q(γ_i)`
is nonzero. -/
theorem nondegenerate_iff (h2 : (2 : K) ≠ 0) (hb : IsOrthoBasis q b) :
    LinearMap.BilinForm.Nondegenerate (QuadraticMap.polarBilin q) ↔ ∀ i, q (b i) ≠ 0 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b]
  change (polarMatrix q b).det ≠ 0 ↔ _
  rw [det_polarMatrix_orthogonal b hb]
  simp [Finset.prod_ne_zero_iff, h2]

end Nondeg


/-! ### Tensor products of quaternion algebras -/

section Quat

universe u

open TensorProduct CliffAuto.Clifford.Decomposition

/-- `IsQuatTensor K k A`: the `K`-algebra `A` is isomorphic to a tensor product of `k`
quaternion algebras over `K`. A quaternion algebra is taken to be `Clf(U, q_U)` for a
two-dimensional `U` with an orthogonal basis `e₁, e₂` with `q_U(e_i) ≠ 0`, i.e. the algebra
generated by `e₁, e₂` with `e₁² = -q_U(e₁)`, `e₂² = -q_U(e₂)`, `e₁e₂ = -e₂e₁`. -/
inductive IsQuatTensor (K : Type u) [Field K] : ℕ → (A : Type u) → [Ring A] → [Algebra K A] → Prop
  | zero {A : Type u} [Ring A] [Algebra K A] (e : Nonempty (A ≃ₐ[K] K)) : IsQuatTensor K 0 A
  | succ {k : ℕ} {A B U : Type u} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
      [AddCommGroup U] [Module K U] (qU : QuadraticForm K U) (bU : Basis (Fin 2) K U)
      (hbU : IsOrthoBasis qU bU) (hnd : ∀ i, qU (bU i) ≠ 0) (hB : IsQuatTensor K k B)
      (e : Nonempty (A ≃ₐ[K] Clf qU ⊗[K] B)) : IsQuatTensor K (k + 1) A

variable {K : Type u} [Field K]

theorem IsQuatTensor.of_equiv {k : ℕ} {A A' : Type u} [Ring A] [Algebra K A] [Ring A']
    [Algebra K A'] (h : IsQuatTensor K k A) (f : A ≃ₐ[K] A') : IsQuatTensor K k A' := by
  cases h with
  | zero e => exact .zero ⟨f.symm.trans e.some⟩
  | succ qU bU hbU hnd hB e => exact .succ qU bU hbU hnd hB ⟨f.symm.trans e.some⟩

variable {W : Type u} [AddCommGroup W] [Module K W]

/-- `Clf(W, q) ≅ K` when `W = 0`. -/
theorem isQuatTensor_zero (q : QuadraticForm K W) (b : Basis (Fin 0) K W) :
    IsQuatTensor K 0 (Clf q) := by
  have hinj := algebraMap_injective_of_basis q b
  have hsurj : Function.Surjective (Algebra.ofId K (Clf q)) := fun x =>
    ⟨_, (eq_algebraMap_of_repr (b := b) (x := x) (fun S hS =>
      absurd (Subsingleton.elim S ∅) hS)).symm⟩
  exact .zero ⟨(AlgEquiv.ofBijective (Algebra.ofId K (Clf q)) ⟨hinj, hsurj⟩).symm⟩

theorem addNat_two_injective (k : ℕ) : Function.Injective (fun i : Fin k => i.addNat 2) :=
  fun i j h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem two_vals_injective (k : ℕ) : Function.Injective (![0, 1] : Fin 2 → Fin (k + 2)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem polar_span_eq_zero {q : QuadraticForm K W} {S T : Set W}
    (h : ∀ x ∈ S, ∀ y ∈ T, polar q x y = 0) :
    ∀ u ∈ Submodule.span K S, ∀ v ∈ Submodule.span K T, polar q u v = 0 := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact polar_zero_right (Q := q) _
    | add y z _ _ hy hz => rw [polar_add_right, hy, hz, add_zero]
    | smul r y _ hy => rw [polar_smul_right, hy, smul_zero]
  | zero => exact polar_zero_left (Q := q) _
  | add x y _ _ hx hy => rw [polar_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [polar_smul_left, hx, smul_zero]

theorem isOrthoBasis_span {q : QuadraticForm K W} {I J : Type*} {b : Basis I K W}
    (hb : IsOrthoBasis q b) {f : J → I} (hf : Function.Injective f) (c : K) :
    IsOrthoBasis (c • q.comp (Submodule.span K (Set.range (b ∘ f))).subtype)
      (Basis.span (b.linearIndependent.comp f hf)) := by
  intro i j hij
  have e : ∀ x, (Basis.span (b.linearIndependent.comp f hf) x : W) = b (f x) := fun x => by
    rw [Basis.span_apply]; rfl
  have := hb (f i) (f j) (fun h => hij (hf h))
  simp only [polar] at this ⊢
  simp only [smul_apply, QuadraticMap.comp_apply, Submodule.subtype_apply, Submodule.coe_add, e,
    smul_eq_mul]
  linear_combination c * this

/-- One step of `lem:decomposition` for an orthogonal basis `γ_1, …, γ_{k+2}`:
`Clf(q) ≅ Clf(q|_{⟨γ_1,γ_2⟩}) ⊗ Clf(δ q|_{⟨γ_3,…⟩})`, `δ = -4 q(γ_1) q(γ_2)`. -/
theorem quat_step (h2 : (2 : K) ≠ 0) {k : ℕ} (q : QuadraticForm K W) (b : Basis (Fin (k + 2)) K W)
    (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0)
    (ih : ∀ (V : Type u) [AddCommGroup V] [Module K V] (qV : QuadraticForm K V)
      (bV : Basis (Fin k) K V), IsOrthoBasis qV bV → (∀ i, qV (bV i) ≠ 0) →
      IsQuatTensor K (k / 2) (Clf qV)) :
    IsQuatTensor K (k / 2 + 1) (Clf q) := by
  set f0 : Fin 2 → Fin (k + 2) := ![0, 1]
  set f1 : Fin k → Fin (k + 2) := fun i => i.addNat 2
  have hf0 := two_vals_injective k
  have hf1 := addNat_two_injective k
  set U := Submodule.span K (Set.range (b ∘ f0))
  set V := Submodule.span K (Set.range (b ∘ f1))
  set bU : Basis (Fin 2) K U := Basis.span (b.linearIndependent.comp f0 hf0)
  set bV : Basis (Fin k) K V := Basis.span (b.linearIndependent.comp f1 hf1)
  have hbU_apply : ∀ i, (bU i : W) = b (f0 i) := fun i => by rw [Basis.span_apply]; rfl
  have hbV_apply : ∀ i, (bV i : W) = b (f1 i) := fun i => by rw [Basis.span_apply]; rfl
  have hdisj : Disjoint (Set.range f0) (Set.range f1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have := congrArg Fin.val hj
    fin_cases i <;> simp [f0, f1] at this
  have hcover : Set.range f0 ∪ Set.range f1 = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hi : i.val < 2
    · left
      by_cases h0 : i.val = 0
      · exact ⟨0, Fin.ext (by simp [f0, h0])⟩
      · exact ⟨1, Fin.ext (by simp [f0]; omega)⟩
    · right
      exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp [f1]; omega)⟩
  have hUV : IsCompl U V := by
    constructor
    · have := b.linearIndependent.disjoint_span_image hdisj
      simpa [U, V, Set.range_comp] using this
    · rw [codisjoint_iff, ← Submodule.span_union, Set.range_comp, Set.range_comp,
        ← Set.image_union, hcover, Set.image_univ, b.span_eq]
  have horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v := by
    intro u hu v hv
    have := polar_span_eq_zero (q := q) (S := Set.range (b ∘ f0)) (T := Set.range (b ∘ f1))
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        refine hb _ _ fun h => ?_
        exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, h.symm⟩) u hu v hv
    simp only [polar] at this
    linear_combination this
  have hδ : discRep (q.comp U.subtype) bU = -4 * q (b 0) * q (b 1) := by
    rw [discRep_orthogonal_pair]
    · simp [hbU_apply, f0]
    · simp only [QuadraticMap.polar, QuadraticMap.comp_apply, Submodule.subtype_apply,
        Submodule.coe_add, hbU_apply]
      have := hb (f0 0) (f0 1) (fun h => by simpa [f0] using hf0 h)
      simpa [QuadraticMap.polar] using this
  have hδ0 : discRep (q.comp U.subtype) bU ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (mul_ne_zero (by
      rw [show (-4 : K) = -(2 * 2) by norm_num]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2))
      (hnd _)) (hnd _)
  have : FiniteDimensional K W := Module.Finite.of_basis b
  obtain ⟨e⟩ := decomposition_lemma q U V hUV bU inferInstance horth (isUnit_iff_ne_zero.mpr hδ0)
  refine .succ (q.comp U.subtype) bU ?_ ?_ (ih V _ bV ?_ ?_) ⟨e⟩
  · have := isOrthoBasis_span hb hf0 (1 : K)
    simpa using this
  · intro i; rw [QuadraticMap.comp_apply, Submodule.subtype_apply, hbU_apply]; exact hnd _
  · exact isOrthoBasis_span hb hf1 _
  · intro i
    rw [smul_apply, QuadraticMap.comp_apply, Submodule.subtype_apply, hbV_apply, smul_eq_mul]
    exact mul_ne_zero hδ0 (hnd _)

/-- **`Clf(W, q)` is a tensor product of `k` quaternion algebras when `dim W = 2k`** (corollary
L2159, item 2, "C is a tensor product of n/2 quaternion algebras"). -/
theorem isQuatTensor_clf (h2 : (2 : K) ≠ 0) : ∀ (k : ℕ) {W : Type u} [AddCommGroup W]
    [Module K W] (q : QuadraticForm K W) (b : Basis (Fin (2 * k)) K W),
    IsOrthoBasis q b → (∀ i, q (b i) ≠ 0) → IsQuatTensor K k (Clf q)
  | 0, W, _, _, q, b, _, _ => isQuatTensor_zero q b
  | k + 1, W, _, _, q, b, hb, hnd => by
    have := quat_step h2 (k := 2 * k) q b hb hnd (fun V _ _ qV bV hbV hndV => by
      rw [Nat.mul_div_cancel_left _ two_pos]; exact isQuatTensor_clf h2 k qV bV hbV hndV)
    rwa [Nat.mul_div_cancel_left _ two_pos] at this

/-- **`C_+` is a tensor product of `k` quaternion algebras when `n = 2k + 1`** (corollary L2159,
item 1), via `toEvenEquiv`. -/
theorem isQuatTensor_even (h2 : (2 : K) ≠ 0) {q : QuadraticForm K W} {k : ℕ}
    {b : Basis (Fin (2 * k + 1)) K W} (hb : IsOrthoBasis q b) (hnd : ∀ i, q (b i) ≠ 0) :
    IsQuatTensor K k (CliffordAlgebra.even (-q)) :=
  (isQuatTensor_clf h2 k (qV q b) (bV b) (isOrthoBasis_bV hb) (qV_bV_ne_zero hnd)).of_equiv
    (toEvenEquiv hb hnd)

end Quat

/-! ### Changing `J^2` by a square, and the discriminant -/

section Rescale

variable {K : Type*} [Field K]

open Polynomial

/-- The map `K[t]/(t^2 - d) → B`, `t ↦ x`, for `x^2 = d`. -/
noncomputable def liftSq {d : K} {B : Type*} [CommRing B] [Algebra K B] (x : B)
    (hx : x ^ 2 = algebraMap K B d) : AdjoinRoot (X ^ 2 - C d) →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, hx, sub_self, mul_zero])

theorem liftSq_root {d : K} {B : Type*} [CommRing B] [Algebra K B] (x : B)
    (hx : x ^ 2 = algebraMap K B d) : liftSq x hx (AdjoinRoot.root _) = x := aeval_X x

theorem root_sq (d : K) : AdjoinRoot.root (X ^ 2 - C d) ^ 2 = algebraMap K _ d := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C d)
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
  rw [AdjoinRoot.algebraMap_eq]; exact sub_eq_zero.mp this

/-- `K[t]/(t^2 - c) ≅ K[t]/(t^2 - u^2 c)` for `u ≠ 0`. -/
noncomputable def adjoinRootScale {c c' u : K} (hu : u ≠ 0) (h : c' = u ^ 2 * c)
    {p : K[X]} (hp : p = X ^ 2 - C c') : AdjoinRoot (X ^ 2 - C c) ≃ₐ[K] AdjoinRoot p := by
  subst hp
  exact AlgEquiv.ofAlgHom
    (liftSq (d := c) (u⁻¹ • AdjoinRoot.root (X ^ 2 - C c')) (by
      rw [_root_.smul_pow, root_sq, h, Algebra.smul_def, ← map_mul]
      congr 1; field_simp))
    (liftSq (d := c') (u • AdjoinRoot.root (X ^ 2 - C c)) (by
      rw [_root_.smul_pow, root_sq, h, Algebra.smul_def, ← map_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, liftSq_root, map_smul, smul_smul,
        mul_inv_cancel₀ hu, one_smul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, liftSq_root, map_smul, smul_smul,
        inv_mul_cancel₀ hu, one_smul]))

theorem not_square_iff_of_eq {c d u : K} (hu : u ≠ 0) (h : d = u ^ 2 * c) :
    (∀ s : K, s ^ 2 ≠ d) ↔ (∀ s : K, s ^ 2 ≠ c) := by
  constructor
  · intro H s hs; exact H (u * s) (by rw [h, ← hs]; ring)
  · intro H s hs; exact H (s / u) (by rw [div_pow, hs, h]; field_simp)

theorem square_iff_of_eq {c d u : K} (hu : u ≠ 0) (h : d = u ^ 2 * c) :
    (∃ s : K, d = s ^ 2) ↔ (∃ s : K, c = s ^ 2) := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s / u, by rw [div_pow, ← hs, h]; field_simp⟩
  · rintro ⟨s, hs⟩; exact ⟨u * s, by rw [h, hs]; ring⟩

end Rescale


/-! ### The corollary, bundled -/

section Main

universe u

open Polynomial TensorProduct CliffAuto.Clifford.Decomposition

variable {K : Type u} [Field K] {W : Type u} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-- **Corollary after the Decomposition Lemma, item 1 (`n = 2k + 1` odd)** (unlabelled, auto tex
L2159-2168; proof L2169-2174).

"If `n` is odd, then `Z(C) = K[J] ≅ K[t]/(t^2+Disc q)`, `C ≅ C_+ ⊗_K Z(C)`, and `C_+` is a tensor
product of `(n-1)/2` quaternion algebras over `K`, hence central simple over `K`. Thus `C` is
central simple over the field `Z(C)` if `-Disc q` is not a square in `K`, and `C ≅ C_+ × C_+`
otherwise."

Here `Disc q` is represented by `d = discRepOdd q b` (see `CSA.lean`), `C = Clf q`,
`C_+ = CliffordAlgebra.even (-q)`, `Z(·) = Subalgebra.center K ·`. "`C` is central simple over
the field `Z(C)`" is formalized as `IsField Z(C) ∧ IsSimpleRing C` (a ring is always central
over its own centre). -/
theorem corollary_L2159_odd (h2 : (2 : K) ≠ 0) {k : ℕ} (b : Basis (Fin (2 * k + 1)) K W)
    (hb : IsOrthoBasis q b) (hq : LinearMap.BilinForm.Nondegenerate (QuadraticMap.polarBilin q)) :
    Subalgebra.center K (Clf q) = Algebra.adjoin K {Jelt q b} ∧
    Nonempty (AdjoinRoot (X ^ 2 + C (discRepOdd q b)) ≃ₐ[K] Subalgebra.center K (Clf q)) ∧
    Nonempty (Clf q ≃ₐ[K] CliffordAlgebra.even (-q) ⊗[K] Subalgebra.center K (Clf q)) ∧
    (IsQuatTensor K k (CliffordAlgebra.even (-q)) ∧
      Algebra.IsCentral K (CliffordAlgebra.even (-q)) ∧
      IsSimpleRing (CliffordAlgebra.even (-q))) ∧
    ((∀ s : K, s ^ 2 ≠ -discRepOdd q b) →
      IsField (Subalgebra.center K (Clf q)) ∧ IsSimpleRing (Clf q)) ∧
    ((∃ s : K, -discRepOdd q b = s ^ 2) →
      Nonempty (Clf q ≃ₐ[K] CliffordAlgebra.even (-q) × CliffordAlgebra.even (-q))) := by
  have : NeZero (2 : K) := ⟨h2⟩
  have hnd := (nondegenerate_iff h2 hb).mp hq
  have hn : Odd (2 * k + 1) := odd_two_mul_add_one k
  have hm : Even (2 * k) := even_two_mul k
  have hd := neg_discRepOdd_eq_sq_mul_Jscalar b hb hn
  have hu : (2 : K) ^ ((2 * k + 1) / 2) ≠ 0 := pow_ne_zero _ h2
  refine ⟨center_eq_adjoin_Jelt h2 hb hnd hn, ⟨?_⟩, ⟨(tensorEquiv h2 hb hnd hm).symm⟩,
    ⟨isQuatTensor_even h2 hb hnd, isCentral_even_of_odd h2 hb hnd hn,
      isSimpleRing_even_of_odd h2 hb hnd hm⟩, fun hns => ?_, fun hsq => ?_⟩
  · exact (adjoinRootScale hu hd (by rw [map_neg, sub_neg_eq_add])).symm.trans
      (centerEquivAdjoinRoot h2 hb hnd hn)
  · have hns' := (not_square_iff_of_eq hu hd).mp hns
    exact ⟨isField_center_of_odd h2 hb hnd hn hns', isSimpleRing_of_odd h2 hb hnd hn hns'⟩
  · obtain ⟨s, hs⟩ := (square_iff_of_eq hu hd).mp hsq
    exact nonempty_equiv_prod h2 hb hnd hm hs

/-- **Corollary after the Decomposition Lemma, item 2 (`n = 2k` even)** (unlabelled, auto tex
L2159-2168; proof L2169-2174).

"If `n` is even, then `C` is a tensor product of `n/2` quaternion algebras over `K`, hence
central simple over `K`, and `Z(C_+)=K[J] ≅ K[t]/(t^2-Disc q)`; `C_+` is central simple over the
field `Z(C_+)` if `Disc q` is not a square in `K`, and a product of two central simple
`K`-algebras otherwise."

Here `Disc q` is represented by `discRep q b`. The statements about `K[t]/(t^2 - Disc q)` and
the dichotomy for `C_+` need `n ≥ 2` (`0 < k`): for `n = 0`, `C_+ = C = K`, `Disc q = 1` is a
square, and `K` is neither `≅ K[t]/(t^2-1)` nor a product of two algebras. -/
theorem corollary_L2159_even (h2 : (2 : K) ≠ 0) {k : ℕ} (b : Basis (Fin (2 * k)) K W)
    (hb : IsOrthoBasis q b) (hq : LinearMap.BilinForm.Nondegenerate (QuadraticMap.polarBilin q)) :
    (IsQuatTensor K k (Clf q) ∧ Algebra.IsCentral K (Clf q) ∧ IsSimpleRing (Clf q)) ∧
    Subalgebra.center K (CliffordAlgebra.even (-q)) =
      Algebra.adjoin K {(⟨Jelt q b, Jelt_mem_even (even_two_mul k)⟩ :
        CliffordAlgebra.even (-q))} ∧
    (0 < k → Nonempty (AdjoinRoot (X ^ 2 - C (discRep q b)) ≃ₐ[K]
      Subalgebra.center K (CliffordAlgebra.even (-q)))) ∧
    (0 < k → (∀ s : K, s ^ 2 ≠ discRep q b) →
      IsField (Subalgebra.center K (CliffordAlgebra.even (-q))) ∧
        IsSimpleRing (CliffordAlgebra.even (-q))) ∧
    (0 < k → (∃ s : K, discRep q b = s ^ 2) →
      ∃ (D : Type u) (_ : Ring D) (_ : Algebra K D), Algebra.IsCentral K D ∧ IsSimpleRing D ∧
        Nonempty (CliffordAlgebra.even (-q) ≃ₐ[K] D × D)) := by
  have hnd := (nondegenerate_iff h2 hb).mp hq
  have hn : Even (2 * k) := even_two_mul k
  have hd := discRep_eq_sq_mul_Jscalar b hb hn
  have hu : (2 : K) ^ (2 * k / 2) ≠ 0 := pow_ne_zero _ h2
  refine ⟨⟨isQuatTensor_clf h2 k q b hb hnd, isCentral_of_even h2 hb hnd hn,
    isSimpleRing_of_even h2 hb hnd hn⟩, center_even_eq_adjoin_Jelt h2 hb hnd hn,
    fun hk => ⟨?_⟩, fun hk hns => ?_, fun hk hsq => ?_⟩
  · exact (adjoinRootScale hu hd rfl).symm.trans
      (centerEvenEquivAdjoinRoot h2 hb hnd hn (by omega))
  · have hns' := (not_square_iff_of_eq hu hd).mp hns
    refine ⟨isField_center_even h2 hb hnd hn (by omega) hns', ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact isSimpleRing_even_of_even (m := 2 * j + 1) (b := b) h2 hb hnd (odd_two_mul_add_one j)
      hns'
  · obtain ⟨s, hs⟩ := (square_iff_of_eq hu hd).mp hsq
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨h1, h3, ⟨e⟩⟩ := nonempty_even_equiv_prod (m := 2 * j + 1) (b := b) h2 hb hnd
      (odd_two_mul_add_one j) hs
    exact ⟨_, _, _, h1, h3, ⟨e⟩⟩

end Main

end CliffAuto.Clifford.CSA2

