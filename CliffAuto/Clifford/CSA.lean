import Mathlib
import CliffAuto.Clifford.Basic
import CliffAuto.Clifford.Decomposition

/-!
# The central-simple-algebra corollary after the Decomposition Lemma (`L2159-corollary`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
corollary at L2159-2168 (after `lem:decomposition`, L2098-2106) and its proof (L2169-2174).

Sign convention: the paper's `Clf(W,q)` (with `v^2 = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`, written `Clf q` (see `CliffAuto.Clifford.Basic`).

## What is formalized (status: PARTIAL)

The corollary reads (L2159-2168):

> Let `(W,q)` be a nondegenerate quadratic space of dimension `n` over a field `K` of
> characteristic `≠ 2`, let `C = Clf(W,q)`, and let `J = γ_1⋯γ_n` for an orthogonal basis
> `γ_1,…,γ_n` of `W`.
> 1. If `n` is odd, then `Z(C) = K[J] ≅ K[t]/(t^2+Disc q)`, `C ≅ C_+ ⊗_K Z(C)`, and `C_+` is a
>    tensor product of `(n-1)/2` quaternion algebras over `K`, hence central simple over `K`.
>    Thus `C` is central simple over the field `Z(C)` if `-Disc q` is not a square in `K`, and
>    `C ≅ C_+ × C_+` otherwise.
> 2. If `n` is even, then `C` is a tensor product of `n/2` quaternion algebras over `K`, hence
>    central simple over `K`, and `Z(C_+) = K[J] ≅ K[t]/(t^2-Disc q)`; `C_+` is central simple
>    over the field `Z(C_+)` if `Disc q` is not a square in `K`, and a product of two central
>    simple `K`-algebras otherwise.

Proved here (no `sorry`); bundled as `corollary_L2159_partial`:

* `Jelt_mul_Jelt` — the last sentence of the proof: `J^2 = (-1)^{n(n+1)/2} q(γ_1)⋯q(γ_n)`
  (over any commutative ring, for any pairwise-orthogonal family).
* `clfι_mul_Jelt` — `γ_k J = (-1)^{n-1} J γ_k`.
* `Jelt_mem_center` — `J` is central in `C` if `n` is odd ("`J` is central in `C` (if `n` is
  odd)").
* `Jelt_mem_even`, `Jelt_mem_center_even` — if `n` is even, `J ∈ C_+` and `J` is central in
  `C_+`.
* `discRep_orthogonal`, `discRep_eq_sq_mul_Jscalar` (`n` even), `neg_discRepOdd_eq_sq_mul_Jscalar`
  (`n` odd) — `J^2` is `Disc q` (resp. `-Disc q`) modulo `(K^×)^2`.
* `discRep_orthogonal_pair` — `Disc(⟨γ_i,γ_j⟩, q) = -4 q(γ_i) q(γ_j)` (first sentence of the
  proof), which is a unit when `2` and the `q(γ_i)` are units, so `lem:decomposition` applies.
* `adjoinRootToCenter` — the `K`-algebra map `K[t]/(t^2 + Disc q) → Z(C)` (resp.
  `K[t]/(t^2 - Disc q) → Z(C_+)`) sending `t ↦ J`, in the form `K[t]/(t^2 - J^2) → C`.
* `splitIdempotent_*` — in the split case (`J^2 = s^2`, `s ≠ 0`), `e = (1 + s⁻¹J)/2` is an
  idempotent with `e (1 - e) = 0`, central when `J` is; this is the first step of
  `C ≅ C_+ × C_+` / "a product of two".
* `toEven` — the algebra map `Clf(q(γ) q|_V) → C_+`, `v ↦ v γ`, of the proof (L2171), for a
  submodule `V` orthogonal to `γ`.

## Not formalized (remaining gaps; no `sorry` is used — they are simply not stated)

* `Z(C) = K[J]` (equality, i.e. injectivity of `adjoinRootToCenter` onto the centre) and
  `Z(C_+) = K[J]`: needs the standard basis `γ_S` of `C` (`2^n` monomials) and a dimension
  count; Mathlib has no basis/finrank theorem for `CliffordAlgebra` of a diagonal form.
* `toEven` is an isomorphism ("maps a basis to a basis"): same missing basis infrastructure.
* `C ≅ C_+ ⊗_K Z(C)` and the iterated quaternion decompositions: would follow from repeated
  `decomposition_lemma` (available in `CliffAuto.Clifford.Decomposition`) by induction on
  orthogonal bases; not carried out.
* Central simplicity: Mathlib (at this pin) has `Algebra.IsCentral` and `IsSimpleRing`, but
  no theorem that a quaternion algebra `(a,b)_K` with `a b ≠ 0` is central simple, and no
  theorem that a tensor product of central simple algebras is central simple (only
  `Algebra.IsCentral.left_of_tensor`/`right_of_tensor`). These are the infrastructure gaps.
* `C ≅ C_+ × C_+` in the split case: needs `Ce ≅ C_+`, again via the basis.

## Divergences

* `Disc q` for odd `n` is defined in the paper (L2051-2058) as `(-1)^{n(n-1)/2}` times the
  value of the integer polynomial `½ det φ(e_i,e_j)`. Over a field with `2 ≠ 0` this equals
  `(-1)^{n(n-1)/2} det φ(e_i,e_j) / 2`, which is how `discRepOdd` is defined here.
* "Orthogonal basis" is formalized as a family `γ : Fin n → W` with
  `polar q (γ i) (γ j) = 0` for `i ≠ j` (for the `J^2` and commutation results), plus
  `Submodule.span (range γ) = ⊤` or a `Basis` where spanning is needed. Several results hold
  over any commutative ring and do not need nondegeneracy; this is a generalization only.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated. The proofs are checked by the Lean kernel; the fidelity of the statements to
the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Clifford.CSA

open CliffordAlgebra QuadraticMap Module

/-! ### Products of pairwise-orthogonal vectors in a Clifford algebra (Mathlib convention) -/

section Lists

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M)

/-- The product `ι l₁ ⋯ ι lₖ` of a list of vectors. -/
noncomputable def lprod (l : List M) : CliffordAlgebra Q := (l.map (ι Q)).prod

variable {Q}

@[simp] theorem lprod_nil : lprod Q [] = 1 := rfl

@[simp] theorem lprod_cons (w : M) (l : List M) : lprod Q (w :: l) = ι Q w * lprod Q l := rfl

theorem lprod_append (l₁ l₂ : List M) : lprod Q (l₁ ++ l₂) = lprod Q l₁ * lprod Q l₂ := by
  simp [lprod]

theorem ι_mul_lprod_of_forall_isOrtho (v : M) :
    ∀ l : List M, (∀ w ∈ l, Q.IsOrtho v w) →
      ι Q v * lprod Q l = ((-1 : ℤ) ^ l.length) • (lprod Q l * ι Q v)
  | [], _ => by simp
  | w :: l, h => by
    have ih := ι_mul_lprod_of_forall_isOrtho v l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hvw : ι Q v * ι Q w = -(ι Q w * ι Q v) :=
      ι_mul_ι_comm_of_isOrtho (h w List.mem_cons_self)
    rw [lprod_cons, ← mul_assoc, hvw, neg_mul, mul_assoc, ih, mul_smul_comm, List.length_cons,
      pow_succ, mul_neg_one, neg_smul, mul_assoc]

theorem lprod_mul_ι_of_forall_isOrtho (v : M) (l : List M) (h : ∀ w ∈ l, Q.IsOrtho v w) :
    lprod Q l * ι Q v = ((-1 : ℤ) ^ l.length) • (ι Q v * lprod Q l) := by
  rw [ι_mul_lprod_of_forall_isOrtho v l h, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

theorem lprod_mem_evenOdd : ∀ l : List M, lprod Q l ∈ evenOdd Q (l.length : ZMod 2)
  | [] => by simpa using SetLike.one_mem_graded (evenOdd Q)
  | w :: l => by
    rw [lprod_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q w) (lprod_mem_evenOdd l)

/-- `v (l₁ v l₂) = (-1)^{|l₁|+|l₂|} (l₁ v l₂) v` when `v` is orthogonal to everything in `l₁`
and `l₂`. -/
theorem ι_mul_lprod_split (l₁ l₂ : List M) (v : M) (h₁ : ∀ w ∈ l₁, Q.IsOrtho v w)
    (h₂ : ∀ w ∈ l₂, Q.IsOrtho v w) :
    ι Q v * lprod Q (l₁ ++ v :: l₂) =
      ((-1 : ℤ) ^ (l₁.length + l₂.length)) • (lprod Q (l₁ ++ v :: l₂) * ι Q v) := by
  have e1 := ι_mul_lprod_of_forall_isOrtho v l₁ h₁
  have e2 := ι_mul_lprod_of_forall_isOrtho v l₂ h₂
  rw [lprod_append, lprod_cons]
  calc ι Q v * (lprod Q l₁ * (ι Q v * lprod Q l₂))
      = (ι Q v * lprod Q l₁) * (ι Q v * lprod Q l₂) := by rw [mul_assoc]
    _ = ((-1 : ℤ) ^ l₁.length) • ((-1 : ℤ) ^ l₂.length) •
          (lprod Q l₁ * ι Q v * (lprod Q l₂ * ι Q v)) := by
        rw [e1, e2, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [smul_smul, ← pow_add]; simp only [mul_assoc]

theorem ι_mul_lprod_getElem (l : List M) (hl : l.Pairwise Q.IsOrtho) (k : ℕ)
    (hk : k < l.length) :
    ι Q l[k] * lprod Q l = ((-1 : ℤ) ^ (l.length - 1)) • (lprod Q l * ι Q l[k]) := by
  have hsplit : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  have hp := hl
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨-, ⟨h2, -⟩, h3⟩ := hp
  have h₁ : ∀ w ∈ l.take k, Q.IsOrtho l[k] w :=
    fun w hw => (h3 w hw l[k] List.mem_cons_self).symm
  have h₂ : ∀ w ∈ l.drop (k + 1), Q.IsOrtho l[k] w := h2
  have e := ι_mul_lprod_split (l.take k) (l.drop (k + 1)) l[k] h₁ h₂
  rw [← hsplit] at e
  rw [e]
  congr 2
  simp only [List.length_take, List.length_drop]
  omega

/-- `(γ_1 ⋯ γ_n)^2 = (-1)^{n(n-1)/2} Q(γ_1) ⋯ Q(γ_n)` (Mathlib convention `ι v ^ 2 = Q v`),
with the exponent written as `∑_{i<n} i`. -/
theorem lprod_mul_self : ∀ l : List M, l.Pairwise Q.IsOrtho →
    lprod Q l * lprod Q l =
      ((-1 : ℤ) ^ (∑ i ∈ Finset.range l.length, i)) • algebraMap R _ (l.map Q).prod
  | [], _ => by simp
  | w :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := lprod_mul_self l h.2
    have e := lprod_mul_ι_of_forall_isOrtho w l h.1
    rw [lprod_cons, List.length_cons, Finset.sum_range_succ, List.map_cons, List.prod_cons]
    calc ι Q w * lprod Q l * (ι Q w * lprod Q l)
        = ι Q w * (lprod Q l * ι Q w) * lprod Q l := by simp only [mul_assoc]
      _ = ((-1 : ℤ) ^ l.length) • ((ι Q w * ι Q w) * (lprod Q l * lprod Q l)) := by
          rw [e, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by
          rw [ih, ι_sq_scalar, mul_smul_comm, smul_smul, ← pow_add, add_comm l.length, map_mul]

end Lists

/-! ### The element `J = γ_1 ⋯ γ_n` in the paper's convention -/

section J

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  (q : QuadraticForm R W) {n : ℕ} (γ : Fin n → W)

/-- `J = γ_1 ⋯ γ_n ∈ Clf(W,q)` (corollary at L2159). -/
noncomputable def Jelt : Clf q := (List.ofFn fun i => clfι q (γ i)).prod

/-- The scalar `(-1)^{n(n+1)/2} q(γ_1)⋯q(γ_n)` (proof of the corollary, L2173). -/
def Jscalar : R := (-1) ^ (n * (n + 1) / 2) * ∏ i, q (γ i)

variable {q γ}

theorem Jelt_eq_lprod : Jelt q γ = lprod (-q) (List.ofFn γ) := by
  simp [Jelt, lprod, List.map_ofFn, Function.comp_def]

theorem pairwise_isOrtho (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) :
    (List.ofFn γ).Pairwise (-q).IsOrtho := by
  rw [List.pairwise_ofFn]
  intro i j hij
  rw [isOrtho_def]
  have := horth i j hij.ne
  simp only [polar] at this
  simp only [neg_apply]
  linear_combination (-1 : R) * this

theorem sum_range_id_add (n : ℕ) : (∑ i ∈ Finset.range n, i) + n = n * (n + 1) / 2 := by
  rw [← Finset.sum_range_succ, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- **`J^2 = (-1)^{n(n+1)/2} q(γ_1)⋯q(γ_n)`** (proof of the corollary, L2173), in the paper
convention `γ_i^2 = -q(γ_i)`, for any pairwise-orthogonal family over any commutative ring. -/
theorem Jelt_mul_Jelt (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) :
    Jelt q γ * Jelt q γ = algebraMap R (Clf q) (Jscalar q γ) := by
  rw [Jelt_eq_lprod, lprod_mul_self _ (pairwise_isOrtho horth), List.length_ofFn,
    List.map_ofFn, List.prod_ofFn, ← map_zsmul, Jscalar, ← sum_range_id_add]
  congr 1
  simp only [Function.comp_apply, neg_apply, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, zsmul_eq_mul, pow_add]
  push_cast
  ring

/-- `γ_k J = (-1)^{n-1} J γ_k` for an orthogonal family. -/
theorem clfι_mul_Jelt (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) (k : Fin n) :
    clfι q (γ k) * Jelt q γ = ((-1 : ℤ) ^ (n - 1)) • (Jelt q γ * clfι q (γ k)) := by
  have := ι_mul_lprod_getElem (List.ofFn γ) (pairwise_isOrtho horth) k (by simp)
  simpa [Jelt_eq_lprod] using this

/-- If `γ` spans `W`, then `w J = (-1)^{n-1} J w` for every `w ∈ W`. -/
theorem clfι_mul_Jelt_of_span (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    (hspan : Submodule.span R (Set.range γ) = ⊤) (w : W) :
    clfι q w * Jelt q γ = ((-1 : ℤ) ^ (n - 1)) • (Jelt q γ * clfι q w) := by
  have hw : w ∈ Submodule.span R (Set.range γ) := hspan ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact clfι_mul_Jelt horth k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul, hx, hy, mul_add, smul_add]
  | smul r x _ hx =>
    rw [map_smul, smul_mul_assoc, hx, mul_smul_comm, smul_comm]

/-- **`J` is central in `C` if `n` is odd** (proof of the corollary, L2173). -/
theorem Jelt_mem_center (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    (hspan : Submodule.span R (Set.range γ) = ⊤) (hn : Odd n) :
    Jelt q γ ∈ Subalgebra.center R (Clf q) := by
  rw [Subalgebra.mem_center_iff]
  have hsign : ((-1 : ℤ) ^ (n - 1)) = 1 := by
    obtain ⟨k, rfl⟩ := hn; simp [pow_mul]
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι w => rw [clfι_mul_Jelt_of_span horth hspan w, hsign, one_smul]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, ha, hb, mul_add]

/-- If `n` is even, `J ∈ C_+`. -/
theorem Jelt_mem_even (hn : Even n) : Jelt q γ ∈ CliffordAlgebra.even (-q) := by
  have := lprod_mem_evenOdd (Q := -q) (List.ofFn γ)
  rw [List.length_ofFn, (ZMod.natCast_eq_zero_iff_even).2 hn] at this
  rw [Jelt_eq_lprod]; exact this

/-- **`J` is central in `C_+` if `n` is even** (proof of the corollary, L2173). -/
theorem Jelt_commute_even (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    (hspan : Submodule.span R (Set.range γ) = ⊤) (hn : Even n) (x : Clf q)
    (hx : x ∈ CliffordAlgebra.even (-q)) : x * Jelt q γ = Jelt q γ * x := by
  have hanti : ∀ w, clfι q w * Jelt q γ = -(Jelt q γ * clfι q w) := by
    intro w
    rw [clfι_mul_Jelt_of_span horth hspan w]
    rcases n with _ | n
    · have hw : w ∈ Submodule.span R (Set.range γ) := hspan ▸ Submodule.mem_top
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hw
      simp [hw]
    · have : Odd (n + 1 - 1) := by simpa using (Nat.even_add_one.mp hn)
      rw [this.neg_one_pow, neg_one_smul]
  have hx' : x ∈ evenOdd (-q) 0 := hx
  clear hx
  induction x, hx' using even_induction with
  | algebraMap r => exact Algebra.commutes r _
  | add x y _ _ ihx ihy => rw [add_mul, ihx, ihy, mul_add]
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    change ι (-q) m₁ * ι (-q) m₂ * x * Jelt q γ = Jelt q γ * (ι (-q) m₁ * ι (-q) m₂ * x)
    rw [mul_assoc, hx, ← mul_assoc, mul_assoc (ι (-q) m₁), hanti m₂, mul_neg, neg_mul,
      ← mul_assoc, hanti m₁]
    simp only [neg_mul, neg_neg, mul_assoc]

theorem Jelt_mem_center_even (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    (hspan : Submodule.span R (Set.range γ) = ⊤) (hn : Even n) :
    (⟨Jelt q γ, Jelt_mem_even hn⟩ : CliffordAlgebra.even (-q)) ∈
      Subalgebra.center R (CliffordAlgebra.even (-q)) := by
  rw [Subalgebra.mem_center_iff]
  rintro ⟨x, hx⟩
  exact Subtype.ext (Jelt_commute_even horth hspan hn x hx)

end J

/-! ### `J^2` versus the discriminant -/

section Disc

open CliffAuto.Clifford.Decomposition

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {q : QuadraticForm R W} {n : ℕ}

/-- For an orthogonal basis, `det φ(e_i,e_j) = 2^n ∏ q(e_i)`, so the representative of
`Disc q` (even-rank formula) is `(-1)^{n(n-1)/2} 2^n ∏ q(e_i)`. -/
theorem det_polarMatrix_orthogonal (b : Basis (Fin n) R W)
    (horth : ∀ i j, i ≠ j → polar q (b i) (b j) = 0) :
    (polarMatrix q b).det = 2 ^ n * ∏ i, q (b i) := by
  have : polarMatrix q b = Matrix.diagonal fun i => 2 * q (b i) := by
    ext i j
    rw [polarMatrix_apply]
    by_cases h : i = j
    · subst h; simp [polar_self, two_smul, two_mul]
    · simp [Matrix.diagonal_apply_ne _ h, horth i j h]
  rw [this, Matrix.det_diagonal, Finset.prod_mul_distrib]
  simp

theorem discRep_orthogonal (b : Basis (Fin n) R W)
    (horth : ∀ i j, i ≠ j → polar q (b i) (b j) = 0) :
    discRep q b = (-1) ^ (n * (n - 1) / 2) * (2 ^ n * ∏ i, q (b i)) := by
  rw [discRep, Fintype.card_fin, det_polarMatrix_orthogonal b horth]

/-- **`J^2 = Disc q` modulo squares, `n` even** (proof of the corollary, L2173-2174):
`Disc q = (2^{n/2})^2 J^2`. -/
theorem discRep_eq_sq_mul_Jscalar (b : Basis (Fin n) R W)
    (horth : ∀ i j, i ≠ j → polar q (b i) (b j) = 0) (hn : Even n) :
    discRep q b = (2 ^ (n / 2)) ^ 2 * Jscalar q b := by
  rw [discRep_orthogonal b horth, Jscalar]
  obtain ⟨k, rfl⟩ := hn
  have h1 : (k + k) * (k + k + 1) / 2 = (k + k) * (k + k - 1) / 2 + 2 * k := by
    rw [← sum_range_id_add, Finset.sum_range_id]; ring
  have h2 : (k + k) / 2 = k := by omega
  rw [h1, h2, pow_add (-1 : R), pow_mul (-1 : R) 2 k]
  simp only [neg_one_sq, one_pow, mul_one]
  ring

/-- The odd-rank discriminant representative `(-1)^{n(n-1)/2} ½ det φ(e_i,e_j)` (definition at
L2051-2058). Over a field with `2 ≠ 0`, "the value of the polynomial `½ det`" is `det / 2`. -/
noncomputable def discRepOdd {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QuadraticForm K W) (b : Basis ι K W) : K :=
  (-1) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * ((polarMatrix Q b).det / 2)

/-- **`J^2 = -Disc q` modulo squares, `n` odd** (proof of the corollary, L2173-2174):
`-Disc q = (2^{(n-1)/2})^2 J^2`. -/
theorem neg_discRepOdd_eq_sq_mul_Jscalar {K : Type*} [Field K] [NeZero (2 : K)]
    {W : Type*} [AddCommGroup W] [Module K W] {q : QuadraticForm K W}
    (b : Basis (Fin n) K W) (horth : ∀ i j, i ≠ j → polar q (b i) (b j) = 0) (hn : Odd n) :
    -discRepOdd q b = (2 ^ (n / 2)) ^ 2 * Jscalar q b := by
  rw [discRepOdd, Fintype.card_fin, det_polarMatrix_orthogonal b horth, Jscalar,
    ← sum_range_id_add, Finset.sum_range_id]
  obtain ⟨k, rfl⟩ := hn
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h2, pow_add _ _ (2 * k + 1), pow_succ (-1 : K) (2 * k), pow_mul (-1 : K)]
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  field_simp
  ring

/-- First sentence of the proof (L2170): for orthogonal `γ_i, γ_j`,
`Disc(⟨γ_i,γ_j⟩, q) = -4 q(γ_i) q(γ_j)`. -/
theorem discRep_orthogonal_pair {M : Type*} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (b : Basis (Fin 2) R M) (h : polar Q (b 0) (b 1) = 0) :
    discRep Q b = -4 * Q (b 0) * Q (b 1) := by
  rw [discRep_fin_two, h]; ring

end Disc

/-! ### Toward `Z(C) = K[J]`, the split case, and `C_+` -/

section Algebra

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W} {n : ℕ} {γ : Fin n → W}

open Polynomial

/-- `J` is a root of `t^2 - J^2`, i.e. `K[J]` is a quotient of `K[t]/(t^2 - J^2)`. -/
theorem aeval_Jelt (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) :
    aeval (Jelt q γ) (X ^ 2 - C (Jscalar q γ)) = 0 := by
  simp [pow_two, Jelt_mul_Jelt horth, Polynomial.aeval_C]

/-- The `K`-algebra map `K[t]/(t^2 - J^2) → C`, `t ↦ J`. With `J^2 = -Disc q` (`n` odd) or
`J^2 = Disc q` (`n` even) modulo squares, this is the map `K[t]/(t^2 ± Disc q) → K[J]` of the
corollary. Its injectivity (and `K[J] = Z(C)`) is NOT formalized. -/
noncomputable def adjoinRootToCenter (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) :
    AdjoinRoot (X ^ 2 - C (Jscalar q γ)) →ₐ[K] Clf q :=
  Ideal.Quotient.liftₐ _ (aeval (Jelt q γ)) (by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, aeval_Jelt horth, mul_zero])

theorem adjoinRootToCenter_root (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0) :
    adjoinRootToCenter horth (AdjoinRoot.root _) = Jelt q γ := by
  exact Polynomial.aeval_X (Jelt q γ)

variable [NeZero (2 : K)]

/-- The idempotent `e = (1 + s⁻¹ J)/2` of the split case `J^2 = s^2`, `s ≠ 0`. -/
noncomputable def splitIdempotent (γ : Fin n → W) (s : K) : Clf q :=
  (2⁻¹ : K) • (1 + s⁻¹ • Jelt q γ)

theorem splitIdempotent_isIdempotent (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    {s : K} (hs : s ≠ 0) (hsq : Jscalar q γ = s ^ 2) :
    IsIdempotentElem (splitIdempotent (q := q) γ s) := by
  have hJ := Jelt_mul_Jelt horth (q := q) (γ := γ)
  rw [hsq] at hJ
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  set u : Clf q := s⁻¹ • Jelt q γ
  have hu : u * u = 1 := by
    rw [smul_mul_smul_comm, hJ, Algebra.smul_def, ← map_mul, show s⁻¹ * s⁻¹ * s ^ 2 = 1 by field_simp, map_one]
  have h1u : (1 + u) * (1 + u) = (2 : K) • (1 + u) := by
    calc (1 + u) * (1 + u) = 1 + u + u + u * u := by noncomm_ring
      _ = (2 : K) • (1 + u) := by rw [hu, two_smul]; abel
  unfold IsIdempotentElem splitIdempotent
  rw [smul_mul_smul_comm, h1u, smul_smul, show (2⁻¹ * 2⁻¹ * 2 : K) = 2⁻¹ by field_simp]

theorem splitIdempotent_mul_one_sub (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    {s : K} (hs : s ≠ 0) (hsq : Jscalar q γ = s ^ 2) :
    splitIdempotent (q := q) γ s * (1 - splitIdempotent γ s) = 0 := by
  have := splitIdempotent_isIdempotent horth hs hsq
  rw [mul_sub, mul_one, this.eq, sub_self]

omit [NeZero (2 : K)] in
theorem splitIdempotent_mem_center (horth : ∀ i j, i ≠ j → polar q (γ i) (γ j) = 0)
    (hspan : Submodule.span K (Set.range γ) = ⊤) (hn : Odd n) (s : K) :
    splitIdempotent (q := q) γ s ∈ Subalgebra.center K (Clf q) := by
  have hJ := Jelt_mem_center horth hspan hn
  unfold splitIdempotent
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
    (Subalgebra.smul_mem _ hJ _)) _

end Algebra

section Even

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {q : QuadraticForm R W}

/-- The linear map `V → C_+`, `v ↦ v γ`, of the proof (L2171). -/
noncomputable def toEvenLin (V : Submodule R W) (g : W) : V →ₗ[R] CliffordAlgebra.even (-q) :=
  LinearMap.codRestrict (CliffordAlgebra.even (-q)).toSubmodule
    ((LinearMap.mulRight R (clfι q g)) ∘ₗ clfι q ∘ₗ V.subtype)
    (fun v => by rw [even_toSubmodule]; exact ι_mul_ι_mem_evenOdd_zero (-q) v g)

/-- The algebra map `Clf(q(γ) q|_V) → C_+`, `v ↦ v γ` (proof of the corollary, L2171), for a
submodule `V` orthogonal to `γ` (the paper takes `V = ⟨γ_1,…,γ_{n-1}⟩`, `γ = γ_n`). That it is
an isomorphism is NOT formalized. -/
noncomputable def toEven (V : Submodule R W) (g : W)
    (horth : ∀ v ∈ V, polar q v g = 0) :
    Clf (q g • q.comp V.subtype) →ₐ[R] CliffordAlgebra.even (-q) :=
  CliffordAlgebra.lift _ ⟨toEvenLin V g, by
    intro v
    apply Subtype.ext
    have hanti : clfι q g * clfι q v = -(clfι q v * clfι q g) := by
      apply ι_mul_ι_comm_of_isOrtho
      rw [isOrtho_def]
      have := horth v v.2
      simp only [polar] at this
      simp only [neg_apply]
      rw [add_comm g]
      linear_combination (-1 : R) * this
    show (clfι q (v : W) * clfι q g) * (clfι q (v : W) * clfι q g) =
      algebraMap R (Clf q) ((-(q g • q.comp V.subtype)) v)
    calc (clfι q (v : W) * clfι q g) * (clfι q (v : W) * clfι q g)
        = -((clfι q (v : W) * clfι q (v : W)) * (clfι q g * clfι q g)) := by
          rw [show clfι q (v : W) * clfι q g * (clfι q (v : W) * clfι q g) =
            clfι q (v : W) * (clfι q g * clfι q (v : W)) * clfι q g by noncomm_ring, hanti]
          noncomm_ring
      _ = _ := by
          rw [clfι_sq, clfι_sq]
          simp only [neg_mul, mul_neg, neg_neg, ← map_mul, ← map_neg]
          congr 1
          simp [mul_comm]⟩

theorem toEven_ι (V : Submodule R W) (g : W) (horth : ∀ v ∈ V, polar q v g = 0) (v : V) :
    (toEven V g horth (clfι _ v) : Clf q) = clfι q v * clfι q g := by
  rw [toEven, clfι, CliffordAlgebra.lift_ι_apply]
  rfl

end Even

/-! ### Bundled statement of what is proved -/

open CliffAuto.Clifford.Decomposition in
/-- **Corollary after the Decomposition Lemma** (unlabelled, auto tex L2159-2168; proof
L2169-2174) — PARTIAL formalization.

"Let `(W,q)` be a nondegenerate quadratic space of dimension `n` over a field `K` of
characteristic `≠ 2`, let `C=Clf(W,q)`, and let `J=γ_1⋯γ_n` for an orthogonal basis
`γ_1,…,γ_n` of `W`. (1) If `n` is odd, then `Z(C) = K[J] ≅ K[t]/(t^2+Disc q)`, … (2) If `n`
is even, … `Z(C_+)=K[J] ≅ K[t]/(t^2-Disc q)`; …"

Formalized: for an orthogonal basis `b` (`polar q (b i) (b j) = 0`, `i ≠ j`) over a field with
`2 ≠ 0`,
* `J^2 = (-1)^{n(n+1)/2} ∏ q(b_i)` (`Jscalar`);
* `n` odd: `J ∈ Z(C)` and `-Disc q = (2^{(n-1)/2})^2 J^2`, so `J^2 ≡ -Disc q` mod squares;
* `n` even: `J ∈ Z(C_+)` and `Disc q = (2^{n/2})^2 J^2`, so `J^2 ≡ Disc q` mod squares.

Not formalized (see the module docstring): `Z(C) = K[J]`, `Z(C_+) = K[J]`, the tensor
decompositions into quaternion algebras, `C ≅ C_+ ⊗ Z(C)`, central simplicity, and the split
cases `C ≅ C_+ × C_+` / "a product of two". Nondegeneracy is not needed for what is proved.
`Disc q` for odd `n` is `discRepOdd` (`(-1)^{n(n-1)/2} det φ / 2`, the paper's `½ det` over a
field with `2 ≠ 0`). -/
theorem corollary_L2159_partial {K : Type*} [Field K] [NeZero (2 : K)]
    {W : Type*} [AddCommGroup W] [Module K W] (q : QuadraticForm K W) {n : ℕ}
    (b : Basis (Fin n) K W) (horth : ∀ i j, i ≠ j → polar q (b i) (b j) = 0) :
    Jelt q b * Jelt q b = algebraMap K (Clf q) (Jscalar q b) ∧
    (Odd n → Jelt q b ∈ Subalgebra.center K (Clf q) ∧
      -discRepOdd q b = (2 ^ (n / 2)) ^ 2 * Jscalar q b) ∧
    (∀ hn : Even n, (⟨Jelt q b, Jelt_mem_even hn⟩ : CliffordAlgebra.even (-q)) ∈
        Subalgebra.center K (CliffordAlgebra.even (-q)) ∧
      discRep q b = (2 ^ (n / 2)) ^ 2 * Jscalar q b) :=
  ⟨Jelt_mul_Jelt horth,
    fun hn => ⟨Jelt_mem_center horth b.span_eq hn, neg_discRepOdd_eq_sq_mul_Jscalar b horth hn⟩,
    fun hn => ⟨Jelt_mem_center_even horth b.span_eq hn, discRep_eq_sq_mul_Jscalar b horth hn⟩⟩


end CliffAuto.Clifford.CSA
