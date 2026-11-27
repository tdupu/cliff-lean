import CliffAuto.Clifford.Bott1
import CliffAuto.Clifford.Norms
import CliffAuto.Clifford.Conjugations

/-!
# Section 2 of `cliff-revised-revision-01-auto.tex`: `lem:pre-exceptional` and `lem:gl-is-group`

Two claims of `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`:

1. `lem:pre-exceptional` (theorem at L2362-2394), main declaration `lem_pre_exceptional`:
   `ψ = φ ∘ ι : M_2(Clf(q)) ≃ Clf(Q)_+`, `Q = q - yz + x^2`, restricts to multiplicative
   bijections `SL_2(Clf(q)) → Spin(Q)` and `GL_2(Clf(q)) → GSpin(Q)`, over every commutative
   ring `R`. The proof goes through `X = ψ^{-1}(W_Q e) = {(p v; s p̄)}` with both inclusions:
   `glg_cond_i`, `glg_cond_ii` (matrix side), `glgPsiC_mem_X_iff`, `glg_cond_ii_big`,
   `glgPsiC_mem_gspinMon_iff`, `glgPsiC_mem_spin_iff`, `glgPsiC_mem_gspin_iff`.
2. `lem:gl-is-group` (corollary at L2423-2433), main declaration `lem_gl_is_group`, with the
   group `glgGL2Group`, the homomorphism `glgDetHom`, the subgroup `glgSL2Subgroup` and the
   group isomorphisms `glgGL2EquivGSpin`, `glgSL2EquivSpin`; route D (direct argument).

Definitions used: `def:gl2` (`glgGL2`, `glgSL2`), `defn:spin` and the `GSpin` of the text after
it (`glgSpin`, `glgGSpin`), `defn:CliffordGroup` (`glgMon`). Reused: `pseudodet`,
`cliffordAdj`, `matTau`, `matSigma` (`GL2.lean`), `bott1Iota` (`Bott1.lean`, `thm:bott1`),
`bottPhi` (`Bott.lean`, `lem:bott2`).

Auxiliary results proved here: a Clifford algebra of a finitely generated module is a finite
module (`glg_cliffordAlgebra_finite`), and has a scalar retraction when the module is
projective (`glg_exists_retraction`).

Conventions: the paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`. The
big algebra `Clf(Q)` is Mathlib's `CliffordAlgebra (glgQ q)`, `glgQ q = Q'(-(q - yz)) = -Q`,
on `W_Q = (W × (R × R)) × R = W ⊕ Rf ⊕ Rg ⊕ Re`. For it, `x^* = reverse x`,
`x' = involute x`, `x̄ = involute (reverse x)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra CliffordAlgebra.EquivEven

variable {R : Type*} [CommRing R]

/-! ### Finiteness of Clifford algebras over a finitely generated module -/

section Finite

variable {V : Type*} [AddCommGroup V] [Module R V] (Qm : QuadraticForm R V)

/-- The product `ι(b_{i_1}) ⋯ ι(b_{i_k})` along a list of indices. -/
def glgGenProd {n : ℕ} (b : Fin n → V) (l : List (Fin n)) : CliffordAlgebra Qm :=
  (l.map fun i => ι Qm (b i)).prod

/-- The span of the products along strictly increasing lists with all indices `≥ k`. -/
def glgSortedSpan {n : ℕ} (b : Fin n → V) (k : ℕ) : Submodule R (CliffordAlgebra Qm) :=
  Submodule.span R {x | ∃ l : List (Fin n), l.Pairwise (· < ·) ∧ (∀ i ∈ l, k ≤ (i : ℕ)) ∧
    glgGenProd Qm b l = x}

variable {Qm}
variable {n : ℕ} (b : Fin n → V)

theorem glgGenProd_cons (i : Fin n) (l : List (Fin n)) :
    glgGenProd Qm b (i :: l) = ι Qm (b i) * glgGenProd Qm b l := by
  simp [glgGenProd]

theorem glgGenProd_mem {l : List (Fin n)} {k : ℕ} (hl : l.Pairwise (· < ·))
    (hk : ∀ i ∈ l, k ≤ (i : ℕ)) : glgGenProd Qm b l ∈ glgSortedSpan Qm b k :=
  Submodule.subset_span ⟨l, hl, hk, rfl⟩

theorem glg_ι_mul_sortedSpan (i : Fin n) {k : ℕ} (hk : k ≤ i) {x : CliffordAlgebra Qm}
    (hx : x ∈ glgSortedSpan Qm b ((i : ℕ) + 1)) : ι Qm (b i) * x ∈ glgSortedSpan Qm b k := by
  have h : glgSortedSpan Qm b ((i : ℕ) + 1) ≤
      (glgSortedSpan Qm b k).comap (LinearMap.mulLeft R (ι Qm (b i))) := by
    rw [glgSortedSpan, Submodule.span_le]
    rintro _ ⟨l, hl, hk', rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [← glgGenProd_cons]
    apply glgGenProd_mem
    · refine List.pairwise_cons.2 ⟨fun j hj => ?_, hl⟩
      have := hk' j hj
      rw [Fin.lt_def]; omega
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hk
      · have := hk' j hj; omega
  exact h hx

theorem glg_ι_mul_genProd : ∀ (l : List (Fin n)), l.Pairwise (· < ·) → ∀ (k : ℕ) (j : Fin n),
    k ≤ j → (∀ i ∈ l, k ≤ (i : ℕ)) → ι Qm (b j) * glgGenProd Qm b l ∈ glgSortedSpan Qm b k
  | [], _, k, j, hj, _ => by
    have := glgGenProd_mem (Qm := Qm) b (l := [j]) (k := k) (by simp) (by simpa using hj)
    simpa [glgGenProd] using this
  | i :: l, hl, k, j, hj, hk => by
    obtain ⟨hil, hl'⟩ := List.pairwise_cons.1 hl
    have hki : k ≤ i := hk i (by simp)
    have hkl : ∀ x ∈ l, k ≤ (x : ℕ) := fun x hx => hk x (by simp [hx])
    rcases lt_trichotomy j i with h | rfl | h
    · rw [← glgGenProd_cons]
      apply glgGenProd_mem
      · refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨hil, hl'⟩⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact h.trans (hil x hx)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hj
        · exact hk x hx
    · rw [glgGenProd_cons, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (glgGenProd_mem b hl' hkl)
    · have e : ι Qm (b j) * ι Qm (b i) =
          algebraMap R _ (QuadraticMap.polar Qm (b j) (b i)) - ι Qm (b i) * ι Qm (b j) := by
        rw [← ι_mul_ι_add_swap]; abel
      rw [glgGenProd_cons, ← mul_assoc, e, sub_mul, mul_assoc, ← Algebra.smul_def]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (glgGenProd_mem b hl' hkl)) ?_
      apply glg_ι_mul_sortedSpan b i hki
      exact glg_ι_mul_genProd l hl' ((i : ℕ) + 1) j (by rw [Fin.lt_def] at h; omega)
        (fun x hx => by have := hil x hx; rw [Fin.lt_def] at this; omega)

theorem glgSortedSpan_eq_top (hb : Submodule.span R (Set.range b) = ⊤) :
    glgSortedSpan Qm b 0 = ⊤ := by
  have hmul : ∀ (m : V) (x : CliffordAlgebra Qm), x ∈ glgSortedSpan Qm b 0 →
      ι Qm m * x ∈ glgSortedSpan Qm b 0 := by
    intro m
    have hm : m ∈ Submodule.span R (Set.range b) := by rw [hb]; trivial
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      intro x hx
      have h : glgSortedSpan Qm b 0 ≤
          (glgSortedSpan Qm b 0).comap (LinearMap.mulLeft R (ι Qm (b j))) := by
        conv_lhs => rw [glgSortedSpan]
        rw [Submodule.span_le]
        rintro _ ⟨l, hl, hk', rfl⟩
        exact glg_ι_mul_genProd b l hl 0 j (Nat.zero_le _) hk'
      exact h hx
    | zero => intro x _; simp
    | add m₁ m₂ _ _ h₁ h₂ =>
      intro x hx; rw [map_add, add_mul]; exact Submodule.add_mem _ (h₁ x hx) (h₂ x hx)
    | smul r m _ h =>
      intro x hx; rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ (h x hx)
  rw [eq_top_iff]
  rintro x -
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ ?_
    have := glgGenProd_mem (Qm := Qm) b (l := []) (k := 0) (by simp) (by simp)
    simpa [glgGenProd] using this
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | ι_mul x m hx => exact hmul m x hx

/-- A Clifford algebra of a finitely generated module is a finitely generated module: it is
spanned by the products of a generating family along strictly increasing index lists. -/
theorem glg_cliffordAlgebra_finite [Module.Finite R V] : Module.Finite R (CliffordAlgebra Qm) := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := V)
  rw [Module.finite_def, ← glgSortedSpan_eq_top b hb, glgSortedSpan, Submodule.fg_def]
  refine ⟨_, ?_, rfl⟩
  refine ((List.finite_length_le (Fin n) n).image (glgGenProd Qm b)).subset ?_
  rintro _ ⟨l, hl, _, rfl⟩
  refine ⟨l, ?_, rfl⟩
  have := List.Nodup.length_le_card (hl.imp ne_of_lt : l.Nodup)
  simpa using this

/-- A scalar retraction `ρ : Clf → R`, `ρ(r) = r`, for a projective module: transport to the
exterior algebra with `CliffordAlgebra.changeForm` (a companion bilinear form exists by
`exists_bilinForm_toQuadraticMap`) and take the degree-`0` part. -/
theorem glg_exists_retraction [Module.Projective R V] :
    ∃ ρ : CliffordAlgebra Qm →ₗ[R] R, ∀ r, ρ (algebraMap R _ r) = r := by
  obtain ⟨B, hB⟩ := exists_bilinForm_toQuadraticMap (-Qm)
  have h : B.toQuadraticMap = (0 : QuadraticForm R V) - Qm := by rw [hB, zero_sub]
  refine ⟨(ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R V →ₐ[R] R).toLinearMap ∘ₗ
    changeForm h, fun r => ?_⟩
  simp only [LinearMap.comp_apply, changeForm_algebraMap, AlgHom.toLinearMap_apply]
  exact ExteriorAlgebra.algebraMap_leftInverse V r

theorem glg_algebraMap_injective [Module.Projective R V] :
    Function.Injective (algebraMap R (CliffordAlgebra Qm)) := by
  obtain ⟨ρ, hρ⟩ := glg_exists_retraction (Qm := Qm)
  intro r s h
  rw [← hρ r, ← hρ s, h]

end Finite

/-! ### The matrix side: `def:gl2` and the set `X` -/

section Matrix

variable {W : Type*} [AddCommGroup W] [Module R W] (q : QuadraticForm R W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- `def:gl2` (L1826-1844 of `cliff-revised-revision-01-auto.tex`): the Clifford general
linear group `GL_2(C)`, `C = Clf(W,q)`, as the set of matrices `(a b; c d)` with
1. `ad^* - bc^* ∈ R^×`;
2. `ab^* = ba^*` and `cd^* = dc^*`;
3. `aā, bb̄, cc̄, dd̄ ∈ R`;
4. `ac̄, bd̄ ∈ Vec(C)`;
5. for `x ∈ Vec(C)`: `a x b̄ + b x̄ ā ∈ R` and `c x d̄ + d x̄ c̄ ∈ R`;
6. for `x ∈ Vec(C)`: `a x d̄ + b x̄ c̄ ∈ Vec(C)`.
"`∈ R`" is membership in `1 = R·1 ⊆ C`; "`∈ R^×`" is `IsScalarUnit`.
(Paper convention: `Clf q = CliffordAlgebra (-q)`.) -/
def glgGL2 : Set M₂ := {g |
  IsScalarUnit q (pseudodet q g) ∧
  (g 0 0 * transpose q (g 0 1) = g 0 1 * transpose q (g 0 0) ∧
    g 1 0 * transpose q (g 1 1) = g 1 1 * transpose q (g 1 0)) ∧
  (nrd q (g 0 0) ∈ (1 : Submodule R (Clf q)) ∧ nrd q (g 0 1) ∈ (1 : Submodule R (Clf q)) ∧
    nrd q (g 1 0) ∈ (1 : Submodule R (Clf q)) ∧ nrd q (g 1 1) ∈ (1 : Submodule R (Clf q))) ∧
  (g 0 0 * bar q (g 1 0) ∈ Vec q ∧ g 0 1 * bar q (g 1 1) ∈ Vec q) ∧
  (∀ x ∈ Vec q, g 0 0 * x * bar q (g 0 1) + g 0 1 * bar q x * bar q (g 0 0) ∈
      (1 : Submodule R (Clf q)) ∧
    g 1 0 * x * bar q (g 1 1) + g 1 1 * bar q x * bar q (g 1 0) ∈ (1 : Submodule R (Clf q))) ∧
  (∀ x ∈ Vec q, g 0 0 * x * bar q (g 1 1) + g 0 1 * bar q x * bar q (g 1 0) ∈ Vec q)}

/-- `def:gl2`: the Clifford special linear group `SL_2(C) = {g ∈ GL_2(C) : Δ(g) = 1}`. -/
def glgSL2 : Set M₂ := {g | g ∈ glgGL2 q ∧ pseudodet q g = 1}

/-- The set `X = {(p v; s p̄) : p ∈ Vec(C), v, s ∈ R} ⊆ M_2(C)` of the proofs of
`lem:pre-exceptional` and `lem:gl-is-group`, as an `R`-submodule. -/
def glgX : Submodule R M₂ where
  carrier := {M | M 0 0 ∈ Vec q ∧ M 1 1 = bar q (M 0 0) ∧ M 0 1 ∈ (1 : Submodule R (Clf q)) ∧
    M 1 0 ∈ (1 : Submodule R (Clf q))}
  add_mem' := by
    rintro A B ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨Submodule.add_mem _ h1 k1, ?_, Submodule.add_mem _ h3 k3, Submodule.add_mem _ h4 k4⟩
    simp [h2, k2]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_, Submodule.zero_mem _, Submodule.zero_mem _⟩
    simp
  smul_mem' := by
    rintro r A ⟨h1, h2, h3, h4⟩
    refine ⟨Submodule.smul_mem _ r h1, ?_, Submodule.smul_mem _ r h3, Submodule.smul_mem _ r h4⟩
    simp [h2]

theorem glgX_mem_iff (M : M₂) : M ∈ glgX q ↔
    ∃ p ∈ Vec q, ∃ v s : R, M = !![p, algebraMap R (Clf q) v; algebraMap R (Clf q) s, bar q p] := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v, hv⟩ := Submodule.mem_one.1 h3
    obtain ⟨s, hs⟩ := Submodule.mem_one.1 h4
    refine ⟨M 0 0, h1, v, s, ?_⟩
    rw [hv, hs, ← h2]
    exact Matrix.eta_fin_two M
  · rintro ⟨p, hp, v, s, rfl⟩
    exact ⟨hp, rfl, Submodule.mem_one.2 ⟨v, rfl⟩, Submodule.mem_one.2 ⟨s, rfl⟩⟩

theorem glg_mul_adj (g : M₂) : g * cliffordAdj q g =
    !![pseudodet q g, g 0 1 * transpose q (g 0 0) - g 0 0 * transpose q (g 0 1);
      g 1 0 * transpose q (g 1 1) - g 1 1 * transpose q (g 1 0), transpose q (pseudodet q g)] := by
  rw [Matrix.eta_fin_two g]
  simp only [cliffordAdj, pseudodet, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    map_sub, transpose_mul, transpose_transpose, mul_neg]
  congr 1; simp [sub_eq_add_neg, add_comm]

theorem glg_fin_two_eq_iff {a b c d a' b' c' d' : Clf q} :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0,
      congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Condition (i) of the proof of `lem:pre-exceptional`: `g Adj(g) = u 1_2` with `u ∈ R^×`
iff items (1) and (2) of `def:gl2` hold, and then `Δ(g) = u`. -/
theorem glg_cond_i (g : M₂) (u : R) :
    g * cliffordAdj q g = algebraMap R M₂ u ↔
      pseudodet q g = algebraMap R (Clf q) u ∧
      (g 0 0 * transpose q (g 0 1) = g 0 1 * transpose q (g 0 0) ∧
        g 1 0 * transpose q (g 1 1) = g 1 1 * transpose q (g 1 0)) := by
  rw [glg_mul_adj, algebraMap_fin_two, glg_fin_two_eq_iff, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2.symm, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.symm, h3, by rw [h1, transpose_algebraMap]⟩

theorem glg_pseudodet_eq (g : M₂) : pseudodet q g = (g * cliffordAdj q g) 0 0 := by
  rw [glg_mul_adj]; rfl

/-- The matrix `g M g^τ` for `M = (p v; s p̄) ∈ X` (proof of `lem:pre-exceptional`). The lower
right entry is the conjugate of the upper left one. -/
theorem glg_tconj (g : M₂) (p : Clf q) (v s : R) :
    g * !![p, algebraMap R (Clf q) v; algebraMap R (Clf q) s, bar q p] * matTau q g =
      !![g 0 0 * p * bar q (g 1 1) + g 0 1 * bar q p * bar q (g 1 0) +
          v • (g 0 0 * bar q (g 1 0)) + s • (g 0 1 * bar q (g 1 1)),
        g 0 0 * p * bar q (g 0 1) + g 0 1 * bar q p * bar q (g 0 0) +
          v • (g 0 0 * bar q (g 0 0)) + s • (g 0 1 * bar q (g 0 1));
        g 1 0 * p * bar q (g 1 1) + g 1 1 * bar q p * bar q (g 1 0) +
          v • (g 1 0 * bar q (g 1 0)) + s • (g 1 1 * bar q (g 1 1)),
        bar q (g 0 0 * p * bar q (g 1 1) + g 0 1 * bar q p * bar q (g 1 0) +
          v • (g 0 0 * bar q (g 1 0)) + s • (g 0 1 * bar q (g 1 1)))] := by
  conv_lhs => rw [Matrix.eta_fin_two g]
  simp only [matTau, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [glg_fin_two_eq_iff]
  simp only [map_add, map_smul, bar_mul, bar_bar, add_mul, mul_assoc,
    algebraMap_mul_eq_smul, mul_smul_comm]
  refine ⟨by abel, by abel, by abel, by abel⟩

/-- Condition (ii) of the proof of `lem:pre-exceptional`, on the matrix side:
`g X g^τ ⊆ X` iff items (3)-(6) of `def:gl2` hold. Test matrices `(p,v,s) = (0,1,0), (0,0,1),
(x,0,0)`. -/
theorem glg_cond_ii (g : M₂) :
    (∀ M ∈ glgX q, g * M * matTau q g ∈ glgX q) ↔
      ((nrd q (g 0 0) ∈ (1 : Submodule R (Clf q)) ∧ nrd q (g 0 1) ∈ (1 : Submodule R (Clf q)) ∧
        nrd q (g 1 0) ∈ (1 : Submodule R (Clf q)) ∧ nrd q (g 1 1) ∈ (1 : Submodule R (Clf q))) ∧
      (g 0 0 * bar q (g 1 0) ∈ Vec q ∧ g 0 1 * bar q (g 1 1) ∈ Vec q) ∧
      (∀ x ∈ Vec q, g 0 0 * x * bar q (g 0 1) + g 0 1 * bar q x * bar q (g 0 0) ∈
          (1 : Submodule R (Clf q)) ∧
        g 1 0 * x * bar q (g 1 1) + g 1 1 * bar q x * bar q (g 1 0) ∈ (1 : Submodule R (Clf q))) ∧
      (∀ x ∈ Vec q, g 0 0 * x * bar q (g 1 1) + g 0 1 * bar q x * bar q (g 1 0) ∈ Vec q)) := by
  have key : ∀ (p : Clf q) (v s : R), g * !![p, algebraMap R (Clf q) v;
      algebraMap R (Clf q) s, bar q p] * matTau q g ∈ glgX q ↔
      (g 0 0 * p * bar q (g 1 1) + g 0 1 * bar q p * bar q (g 1 0) +
          v • (g 0 0 * bar q (g 1 0)) + s • (g 0 1 * bar q (g 1 1)) ∈ Vec q ∧
        g 0 0 * p * bar q (g 0 1) + g 0 1 * bar q p * bar q (g 0 0) +
          v • (g 0 0 * bar q (g 0 0)) + s • (g 0 1 * bar q (g 0 1)) ∈ (1 : Submodule R (Clf q)) ∧
        g 1 0 * p * bar q (g 1 1) + g 1 1 * bar q p * bar q (g 1 0) +
          v • (g 1 0 * bar q (g 1 0)) + s • (g 1 1 * bar q (g 1 1)) ∈
            (1 : Submodule R (Clf q))) := by
    intro p v s
    rw [glg_tconj]
    change (_ ∈ Vec q ∧ _ = _ ∧ _ ∈ (1 : Submodule R (Clf q)) ∧ _ ∈ (1 : Submodule R (Clf q))) ↔ _
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, true_and]
  have h0 : bar q (0 : Clf q) = 0 := map_zero _
  constructor
  · intro h
    have e1 := (key 0 1 0).1 (h _ ((glgX_mem_iff q _).2 ⟨0, Submodule.zero_mem _, 1, 0, rfl⟩))
    have e2 := (key 0 0 1).1 (h _ ((glgX_mem_iff q _).2 ⟨0, Submodule.zero_mem _, 0, 1, rfl⟩))
    simp only [h0, mul_zero, zero_mul, zero_add, one_smul, zero_smul, add_zero] at e1 e2
    refine ⟨⟨e1.2.1, e2.2.1, e1.2.2, e2.2.2⟩, ⟨e1.1, e2.1⟩, fun x hx => ?_, fun x hx => ?_⟩
    · have e3 := (key x 0 0).1 (h _ ((glgX_mem_iff q _).2 ⟨x, hx, 0, 0, rfl⟩))
      simp only [zero_smul, add_zero] at e3
      exact e3.2
    · have e3 := (key x 0 0).1 (h _ ((glgX_mem_iff q _).2 ⟨x, hx, 0, 0, rfl⟩))
      simp only [zero_smul, add_zero] at e3
      exact e3.1
  · rintro ⟨⟨n1, n2, n3, n4⟩, ⟨v1, v2⟩, h5, h6⟩ M hM
    obtain ⟨p, hp, v, s, rfl⟩ := (glgX_mem_iff q M).1 hM
    rw [key]
    refine ⟨?_, ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h6 p hp) (Submodule.smul_mem _ _ v1))
        (Submodule.smul_mem _ _ v2)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h5 p hp).1 (Submodule.smul_mem _ _ n1))
        (Submodule.smul_mem _ _ n2)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (h5 p hp).2 (Submodule.smul_mem _ _ n3))
        (Submodule.smul_mem _ _ n4)

/-- `def:gl2` restated (proof of `lem:gl-is-group`): `g ∈ GL_2(C)` iff (a) `g Adj(g) = u 1_2`
for some `u ∈ R^×` and (b) `g X g^τ ⊆ X`. -/
theorem glgGL2_iff (g : M₂) : g ∈ glgGL2 q ↔
    (∃ u : Rˣ, g * cliffordAdj q g = algebraMap R M₂ (u : R)) ∧
      (∀ M ∈ glgX q, g * M * matTau q g ∈ glgX q) := by
  rw [glg_cond_ii]
  constructor
  · rintro ⟨⟨u, hu⟩, h2, h3⟩
    exact ⟨⟨u, (glg_cond_i q g u).2 ⟨hu, h2⟩⟩, h3⟩
  · rintro ⟨⟨u, hu⟩, h3⟩
    obtain ⟨h1, h2⟩ := (glg_cond_i q g u).1 hu
    exact ⟨⟨u, h1⟩, h2, h3⟩

end Matrix

/-! ### The big side: `Vec`, the Clifford monoid, `Spin` and `GSpin` (`defn:spin`) -/

section Big

variable {V : Type*} [AddCommGroup V] [Module R V] (Qm : QuadraticForm R V)

/-! These are stated for Mathlib's `CliffordAlgebra Qm`; the paper's `Clf(V,Q)` is
`CliffordAlgebra (-Q)`, so they are the paper's notions for `Q = -Qm`. Here
`x^* = reverse x`, `x' = involute x`, `x̄ = involute (reverse x)`. -/

/-- `Vec(V,Q)`: the span of `1` and `V` in the Clifford algebra. -/
def glgBigVec : Submodule R (CliffordAlgebra Qm) :=
  Submodule.span R (insert 1 (Set.range (ι Qm)))

/-- `V ⊆ Clf(V,Q)`. -/
def glgBigW : Submodule R (CliffordAlgebra Qm) := LinearMap.range (ι Qm)

/-- `defn:CliffordGroup`, `eqn:clifford-monoid`: the Clifford monoid
`{x : x x̄ ∈ R, x Vec x^* ⊆ Vec}`. -/
def glgMon : Set (CliffordAlgebra Qm) :=
  {x | x * involute (reverse x) ∈ (1 : Submodule R (CliffordAlgebra Qm)) ∧
    ∀ v ∈ glgBigVec Qm, x * v * reverse x ∈ glgBigVec Qm}

/-- `defn:spin` (L1752-1755): `Spin(V,Q) = {a ∈ Clf(Q)_+^mon : Ns(a) = 1, a V a^* ⊆ V}`, with
`Ns(a) = a a^*`. -/
def glgSpin : Set (CliffordAlgebra Qm) :=
  {a | a ∈ evenOdd Qm 0 ∧ a ∈ glgMon Qm ∧ a * reverse a = 1 ∧
    ∀ w ∈ glgBigW Qm, a * w * reverse a ∈ glgBigW Qm}

/-- `GSpin(V,Q)` as defined after `defn:spin` (L1760-1762):
`GSpin = \widetilde{Clf}(V,Q)^×_+`, where `\widetilde{Clf}^× = {x ∈ Clf^× : x V (x')^{-1} ⊆ V}`
and `Clf^×` is the Clifford group (the invertible elements of the Clifford monoid,
`defn:CliffordGroup`). Here `y` is the two-sided inverse of `x`, so `(x')^{-1} = y'`. -/
def glgGSpin : Set (CliffordAlgebra Qm) :=
  {x | x ∈ evenOdd Qm 0 ∧ x ∈ glgMon Qm ∧
    ∃ y, x * y = 1 ∧ y * x = 1 ∧ ∀ w ∈ glgBigW Qm, x * w * involute y ∈ glgBigW Qm}

/-- The right-hand side of part (2) of the Lemma after `defn:spin`:
`{a ∈ Clf(Q)_+^mon : nrd(a) ∈ R^×, a V a^* ⊆ V}`. -/
def glgGSpinMon : Set (CliffordAlgebra Qm) :=
  {a | a ∈ evenOdd Qm 0 ∧ a ∈ glgMon Qm ∧
    (∃ u : Rˣ, a * involute (reverse a) = algebraMap R _ (u : R)) ∧
    ∀ w ∈ glgBigW Qm, a * w * reverse a ∈ glgBigW Qm}

variable {Qm}

theorem glg_even_bar {z : CliffordAlgebra Qm} (hz : z ∈ evenOdd Qm 0) :
    involute (reverse z) = reverse z := by
  rw [← reverse_involute, involute_eq_of_mem_even hz]

theorem glgBigVec_mem_iff (x : CliffordAlgebra Qm) :
    x ∈ glgBigVec Qm ↔ ∃ (r : R) (w : V), x = algebraMap R _ r + ι Qm w := by
  rw [glgBigVec, Submodule.span_insert, Submodule.mem_sup]
  have hspan : Submodule.span R (Set.range (ι Qm)) = LinearMap.range (ι Qm) := by
    rw [← LinearMap.coe_range, Submodule.span_eq]
  rw [hspan]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨r, w, by rw [Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨r, w, rfl⟩
    refine ⟨r • (1 : CliffordAlgebra Qm),
      Submodule.smul_mem _ r (Submodule.mem_span_singleton_self 1), ι Qm w, ⟨w, rfl⟩, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]

/-- `lem:conjugations` (`item:ns-to-vec`): if `a V a^* ⊆ V` and `Ns(a) ∈ R` then
`a Vec a^* ⊆ Vec`. -/
theorem glg_vec_of_W {z : CliffordAlgebra Qm} {r : R} (hns : z * reverse z = algebraMap R _ r)
    (hW : ∀ w ∈ glgBigW Qm, z * w * reverse z ∈ glgBigW Qm) :
    ∀ v ∈ glgBigVec Qm, z * v * reverse z ∈ glgBigVec Qm := by
  intro v hv
  obtain ⟨r', w, rfl⟩ := (glgBigVec_mem_iff v).1 hv
  obtain ⟨w', hw'⟩ := hW _ ⟨w, rfl⟩
  rw [mul_add, add_mul, ← hw', Algebra.algebraMap_eq_smul_one r', mul_smul_comm, mul_one,
    smul_mul_assoc, hns, Algebra.smul_def, ← map_mul]
  exact (glgBigVec_mem_iff _).2 ⟨r' * r, w', rfl⟩

/-- For even elements, `GSpin` (`\widetilde{Clf}^×_+`) agrees with the set of part (2) of the
Lemma after `defn:spin`, when the module is finitely generated and projective. -/
theorem glg_gspin_iff [Module.Projective R V] [Module.Finite R V] {z : CliffordAlgebra Qm} :
    z ∈ glgGSpin Qm ↔ z ∈ glgGSpinMon Qm := by
  have := glg_cliffordAlgebra_finite (Qm := Qm)
  constructor
  · rintro ⟨hz, hmon, y, hzy, hyz, hW⟩
    refine ⟨hz, hmon, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Submodule.mem_one.1 hmon.1
      obtain ⟨ρ, hρ⟩ := glg_exists_retraction (Qm := Qm)
      have key : algebraMap R _ n * (involute (reverse y) * y) = 1 := by
        rw [hn, mul_assoc, ← mul_assoc (involute (reverse z)), ← map_mul, ← reverse.map_mul,
          hyz, reverse.map_one, map_one, one_mul, hzy]
      have h1 : n * ρ (involute (reverse y) * y) = 1 := by
        have := congrArg ρ key
        rw [← Algebra.smul_def, map_smul, smul_eq_mul,
          ← map_one (algebraMap R (CliffordAlgebra Qm)), hρ] at this
        exact this
      exact ⟨⟨n, _, h1, by rw [mul_comm]; exact h1⟩, hn.symm⟩
    · obtain ⟨n, hn⟩ := Submodule.mem_one.1 hmon.1
      have hy : involute y = y := by
        have h1 : involute z * involute y = 1 := by rw [← map_mul, hzy, map_one]
        rw [involute_eq_of_mem_even hz] at h1
        calc involute y = (y * z) * involute y := by rw [hyz, one_mul]
          _ = y := by rw [mul_assoc, h1, mul_one]
      have hstar : reverse z = y * algebraMap R _ n := by
        rw [hn, glg_even_bar hz, ← mul_assoc, hyz, one_mul]
      intro w hw
      have := hW w hw
      rw [hy] at this
      rw [hstar, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ this
  · rintro ⟨hz, hmon, ⟨u, hu⟩, hW⟩
    rw [glg_even_bar hz] at hu
    have hr : z * ((↑u⁻¹ : R) • reverse z) = 1 := by
      rw [mul_smul_comm, hu, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
    refine ⟨hz, hmon, _, hr, mul_eq_one_symm_of_finite (R := R) hr, fun w hw => ?_⟩
    rw [map_smul, glg_even_bar hz, mul_smul_comm]
    exact Submodule.smul_mem _ _ (hW w hw)

end Big

/-! ### The map `ψ = φ ∘ ι : M_2(Clf(q)) → Clf(Q)_+`, `Q = q - yz + x^2` -/

section Psi

variable {W : Type*} [AddCommGroup W] [Module R W] (q : QuadraticForm R W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- Mathlib's form whose Clifford algebra is the paper's `Clf(Q)`, `Q = q - yz + x^2` on
`W_Q = (W × (R × R)) × R = W ⊕ Rf ⊕ Rg ⊕ Re`: it is `Q'(-(q - yz)) = -(Q)` (`Q'_neg_eq`). -/
abbrev glgQ : QuadraticForm R ((W × (R × R)) × R) := Q' (-(bott1Form q))

/-- `ψ = φ ∘ ι : M_2(Clf(q)) ≃ Clf(Q)_+` (`lem:pre-exceptional`), the composition of the
Second Bott map `ι` (`thm:bott1`) and the First Bott map `φ` (`lem:bott2`) for `q - yz`. -/
noncomputable def glgPsi : M₂ ≃ₐ[R] CliffordAlgebra.even (glgQ q) :=
  (bott1Iota q).trans (bottPhi (bott1Form q))

/-- `ψ` with values in `Clf(Q)`. -/
noncomputable def glgPsiC (A : M₂) : CliffordAlgebra (glgQ q) := (glgPsi q A : _)

variable {q}

theorem glgPsiC_mul (A B : M₂) : glgPsiC q (A * B) = glgPsiC q A * glgPsiC q B := by
  simp [glgPsiC]

theorem glgPsiC_one : glgPsiC q 1 = 1 := by simp [glgPsiC]

theorem glgPsiC_algebraMap (r : R) : glgPsiC q (algebraMap R M₂ r) = algebraMap R _ r := by
  simp [glgPsiC]

theorem glgPsiC_injective : Function.Injective (glgPsiC q) :=
  Subtype.val_injective.comp (glgPsi q).injective

theorem glgPsiC_even (A : M₂) : glgPsiC q A ∈ evenOdd (glgQ q) 0 := by
  rw [← even_toSubmodule]; exact (glgPsi q A).prop

theorem glgPsiC_surj {z : CliffordAlgebra (glgQ q)} (hz : z ∈ evenOdd (glgQ q) 0) :
    ∃ A, glgPsiC q A = z := by
  rw [← even_toSubmodule] at hz
  exact ⟨(glgPsi q).symm ⟨z, hz⟩, by simp [glgPsiC]⟩

/-- `lem:pre-exceptional`: `ψ(Adj(A)) = ψ(A)^*`. -/
theorem glgPsiC_adj (A : M₂) : glgPsiC q (cliffordAdj q A) = reverse (glgPsiC q A) := by
  simp only [glgPsiC, glgPsi, AlgEquiv.trans_apply, bott1Iota_adj]
  exact bottPhi_bar (bott1Form q) _

/-- `ψ(A^τ) = e^{-1} ψ(A)^* e`, in the form `e ψ(A^τ) = ψ(A)^* e`. -/
theorem glgPsiC_tau (A : M₂) :
    bottE (bott1Form q) * glgPsiC q (matTau q A) = reverse (glgPsiC q A) * bottE (bott1Form q) := by
  have h : glgPsiC q (matTau q A) = satakeS (bott1Form q) (glgPsiC q A) := by
    simp only [glgPsiC, glgPsi, AlgEquiv.trans_apply, bott1Iota_tau]
    exact bottPhi_transpose_s (bott1Form q) _
  rw [h, satakeS, satakeAlpha, mul_neg, ← mul_assoc, ← mul_assoc, bottE_sq, neg_one_mul, neg_mul,
    neg_neg]

/-- Elements of `X` parametrized by `m = ((w, (v, s)), t) ∈ W_Q`:
`(p v; s p̄)` with `p = -t + w`. -/
noncomputable def glgMx (m : (W × (R × R)) × R) : M₂ :=
  !![algebraMap R (Clf q) (-m.2) + clfι q m.1.1, algebraMap R (Clf q) m.1.2.1;
    algebraMap R (Clf q) m.1.2.2, bar q (algebraMap R (Clf q) (-m.2) + clfι q m.1.1)]

theorem glgMx_mem (m : (W × (R × R)) × R) : glgMx m ∈ glgX q :=
  (glgX_mem_iff q _).2 ⟨_, Submodule.add_mem _ (algebraMap_mem_Vec q _) (clfι_mem_Vec q _),
    _, _, rfl⟩

theorem glg_iota_Mx (m : (W × (R × R)) × R) :
    bott1Iota q (glgMx m) = algebraMap R _ (-m.2) + ι (-(bott1Form q)) m.1 := by
  have hp : parity q (bar q (algebraMap R (Clf q) (-m.2) + clfι q m.1.1)) =
      algebraMap R (Clf q) (-m.2) + clfι q m.1.1 := by
    rw [parity_bar, map_add, transpose_algebraMap, transpose_ι]
  have hFG : bott1Incl q (algebraMap R (Clf q) (-m.2) + clfι q m.1.1) * (bottF q * bottG q) +
      bott1Incl q (algebraMap R (Clf q) (-m.2) + clfι q m.1.1) * (bottG q * bottF q) =
      bott1Incl q (algebraMap R (Clf q) (-m.2) + clfι q m.1.1) := by
    rw [← mul_add, bottF_bottG, mul_one]
  rw [bott1Iota_apply]
  simp only [glgMx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hp, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def,
    ← Algebra.smul_def, ι_decomp]
  rw [show ∀ a b c d : BigClf1 q, a + b + c + d = (a + d) + b + c from fun a b c d => by abel,
    hFG, map_add, AlgHom.commutes]
  simp only [add_assoc]

theorem glgPsiC_Mx (m : (W × (R × R)) × R) :
    glgPsiC q (glgMx m) = ι (glgQ q) m * bottE (bott1Form q) := by
  have h0 : algebraMap R (Clf (bott1Form q)) (-m.2) ∈ evenOdd (-(bott1Form q)) 0 :=
    one_le_evenOdd_zero _ (Submodule.mem_one.2 ⟨_, rfl⟩)
  have h1 : ι (-(bott1Form q)) m.1 ∈ evenOdd (-(bott1Form q)) 1 := ι_mem_evenOdd_one _ _
  simp only [glgPsiC, glgPsi, AlgEquiv.trans_apply, glg_iota_Mx]
  rw [bottPhi_apply _ h0 h1, AlgHom.commutes]
  have hι : ι (glgQ q) m = v (-(bott1Form q)) m.1 + m.2 • bottE (bott1Form q) := by
    simp only [v, bottE, e0, LinearMap.comp_apply, LinearMap.inl_apply, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  rw [hι, add_mul, smul_mul_assoc, bottE_sq, bottIncl_ι, map_neg, Algebra.algebraMap_eq_smul_one,
    smul_neg]
  abel

/-- `X = ψ^{-1}(W_Q e)` (proof of `lem:pre-exceptional`). -/
theorem glgPsiC_mem_X_iff (M : M₂) :
    M ∈ glgX q ↔ ∃ y ∈ glgBigW (glgQ q), glgPsiC q M = y * bottE (bott1Form q) := by
  constructor
  · intro hM
    obtain ⟨p, hp, v, s, rfl⟩ := (glgX_mem_iff q M).1 hM
    obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q p).1 hp
    refine ⟨_, ⟨((w, (v, s)), -r), rfl⟩, ?_⟩
    rw [← glgPsiC_Mx]
    simp only [glgMx, neg_neg]
  · rintro ⟨_, ⟨m, rfl⟩, h⟩
    rw [← glgPsiC_Mx] at h
    rw [glgPsiC_injective h]
    exact glgMx_mem m

theorem glg_cancel_e {x y : CliffordAlgebra (glgQ q)}
    (h : x * bottE (bott1Form q) = y * bottE (bott1Form q)) : x = y := by
  have := congrArg (· * bottE (bott1Form q)) h
  simp only [mul_assoc, bottE_sq, mul_neg, mul_one, neg_inj] at this
  exact this

/-- Condition (ii) of the proof of `lem:pre-exceptional`: for `z = ψ(A)`,
`z W_Q z^* ⊆ W_Q` iff `A X A^τ ⊆ X`. -/
theorem glg_cond_ii_big (A : M₂) :
    (∀ w ∈ glgBigW (glgQ q), glgPsiC q A * w * reverse (glgPsiC q A) ∈ glgBigW (glgQ q)) ↔
      (∀ M ∈ glgX q, A * M * matTau q A ∈ glgX q) := by
  have key : ∀ M y, glgPsiC q M = y * bottE (bott1Form q) →
      glgPsiC q (A * M * matTau q A) =
        (glgPsiC q A * y * reverse (glgPsiC q A)) * bottE (bott1Form q) := by
    intro M y hM
    rw [glgPsiC_mul, glgPsiC_mul, hM]
    simp only [mul_assoc]
    rw [glgPsiC_tau]
  constructor
  · intro h M hM
    obtain ⟨y, hy, hMy⟩ := (glgPsiC_mem_X_iff M).1 hM
    exact (glgPsiC_mem_X_iff _).2 ⟨_, h y hy, key M y hMy⟩
  · rintro h _ ⟨m, rfl⟩
    obtain ⟨y', hy', e⟩ := (glgPsiC_mem_X_iff _).1 (h _ (glgMx_mem m))
    rw [key _ _ (glgPsiC_Mx m)] at e
    rw [glg_cancel_e e]
    exact hy'

/-- `ψ(A Adj(A)) = Ns(ψ(A))` (`lem:pre-exceptional`). -/
theorem glgPsiC_ns (A : M₂) :
    glgPsiC q (A * cliffordAdj q A) = glgPsiC q A * reverse (glgPsiC q A) := by
  rw [glgPsiC_mul, glgPsiC_adj]

theorem glgPsiC_eq_algebraMap_iff (A : M₂) (r : R) :
    glgPsiC q A = algebraMap R _ r ↔ A = algebraMap R M₂ r := by
  rw [← glgPsiC_algebraMap]
  exact glgPsiC_injective.eq_iff

/-- The `GL_2` half of `lem:pre-exceptional` with `GSpin` in the form of part (2) of the Lemma
after `defn:spin`: `ψ(A) ∈ GSpin(Q)` iff `A ∈ GL_2(Clf(q))`. Valid over every commutative `R`
and every module `W`. -/
theorem glgPsiC_mem_gspinMon_iff (A : M₂) :
    glgPsiC q A ∈ glgGSpinMon (glgQ q) ↔ A ∈ glgGL2 q := by
  have hev := glgPsiC_even A
  rw [glgGL2_iff, ← glg_cond_ii_big]
  constructor
  · rintro ⟨-, -, ⟨u, hu⟩, hW⟩
    rw [glg_even_bar hev, ← glgPsiC_ns, glgPsiC_eq_algebraMap_iff] at hu
    exact ⟨⟨u, hu⟩, hW⟩
  · rintro ⟨⟨u, hu⟩, hW⟩
    have hns : glgPsiC q A * reverse (glgPsiC q A) = algebraMap R _ (u : R) := by
      rw [← glgPsiC_ns, hu, glgPsiC_algebraMap]
    refine ⟨hev, ⟨?_, glg_vec_of_W hns hW⟩, ⟨u, by rw [glg_even_bar hev, hns]⟩, hW⟩
    rw [glg_even_bar hev, hns]
    exact Submodule.mem_one.2 ⟨_, rfl⟩

/-- The `SL_2` half of `lem:pre-exceptional`: `ψ(A) ∈ Spin(Q)` iff `A ∈ SL_2(Clf(q))`. -/
theorem glgPsiC_mem_spin_iff (A : M₂) :
    glgPsiC q A ∈ glgSpin (glgQ q) ↔ A ∈ glgSL2 q := by
  have hev := glgPsiC_even A
  constructor
  · rintro ⟨-, -, hns, hW⟩
    rw [← glgPsiC_ns, ← map_one (algebraMap R (CliffordAlgebra (glgQ q))),
      glgPsiC_eq_algebraMap_iff, map_one] at hns
    refine ⟨(glgGL2_iff q A).2 ⟨⟨1, by rw [hns, Units.val_one, map_one]⟩,
      (glg_cond_ii_big A).1 hW⟩, ?_⟩
    rw [glg_pseudodet_eq, hns]; rfl
  · rintro ⟨hA, hΔ⟩
    have h2 := hA.2.1
    have hu : A * cliffordAdj q A = 1 := by
      rw [← map_one (algebraMap R M₂), glg_cond_i]
      exact ⟨by rw [hΔ, map_one], h2⟩
    have hns : glgPsiC q A * reverse (glgPsiC q A) = 1 := by
      rw [← glgPsiC_ns, hu, glgPsiC_one]
    have hW := (glg_cond_ii_big A).2 ((glgGL2_iff q A).1 hA).2
    refine ⟨hev, ⟨?_, glg_vec_of_W (r := 1) (by rw [hns, map_one]) hW⟩, hns, hW⟩
    rw [glg_even_bar hev, hns]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩

end Psi

/-! ### Matrix involutions: multiplicativity -/

section MatrixInv

variable {W : Type*} [AddCommGroup W] [Module R W] (q : QuadraticForm R W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- `A ↦ A^τ` is an anti-automorphism of `M_2(C)` (via `ι(A^τ) = ι(A)^*`). -/
theorem glg_matTau_mul (A B : M₂) : matTau q (A * B) = matTau q B * matTau q A := by
  apply (bott1Iota q).injective
  rw [map_mul, bott1Iota_tau, bott1Iota_tau, bott1Iota_tau, map_mul, transpose_mul]

/-- `A ↦ Adj(A)` is an anti-automorphism of `M_2(C)` (via `ι(Adj A) = \overline{ι(A)}`). -/
theorem glg_adj_mul (A B : M₂) : cliffordAdj q (A * B) = cliffordAdj q B * cliffordAdj q A := by
  apply (bott1Iota q).injective
  rw [map_mul, bott1Iota_adj, bott1Iota_adj, bott1Iota_adj, map_mul, bar_mul]

theorem glg_adj_adj (A : M₂) : cliffordAdj q (cliffordAdj q A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj]

theorem glg_matTau_smul (r : R) (A : M₂) : matTau q (r • A) = r • matTau q A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTau]

theorem glg_adj_smul (r : R) (A : M₂) : cliffordAdj q (r • A) = r • cliffordAdj q A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj]

theorem glg_matTau_one : matTau q (1 : M₂) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTau, bar_one]

theorem glg_adj_one : cliffordAdj q (1 : M₂) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj]

/-! ### `lem:gl-is-group`: closure under products and inverses (route D) -/

theorem glg_one_mem : (1 : M₂) ∈ glgGL2 q := by
  rw [glgGL2_iff]
  refine ⟨⟨1, by rw [glg_adj_one, mul_one, Units.val_one, map_one]⟩, fun M hM => ?_⟩
  rwa [glg_matTau_one, one_mul, mul_one]

theorem glg_mul_mem {g h : M₂} (hg : g ∈ glgGL2 q) (hh : h ∈ glgGL2 q) : g * h ∈ glgGL2 q := by
  rw [glgGL2_iff] at hg hh ⊢
  obtain ⟨⟨ug, hug⟩, hXg⟩ := hg
  obtain ⟨⟨uh, huh⟩, hXh⟩ := hh
  refine ⟨⟨uh * ug, ?_⟩, fun M hM => ?_⟩
  · rw [glg_adj_mul, show g * h * (cliffordAdj q h * cliffordAdj q g) =
        g * (h * cliffordAdj q h) * cliffordAdj q g by simp only [mul_assoc], huh,
      ← Algebra.commutes, mul_assoc, hug, ← map_mul, Units.val_mul]
  · rw [glg_matTau_mul, show g * h * M * (matTau q h * matTau q g) =
        g * (h * M * matTau q h) * matTau q g by simp only [mul_assoc]]
    exact hXg _ (hXh M hM)

theorem glg_smul_one_eq (u : Rˣ) : (↑u⁻¹ : R) • algebraMap R M₂ (u : R) = 1 := by
  rw [Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

variable [Module.Finite R W]

/-- `lem:gl-is-group` (1), the inverse: if `g ∈ GL_2(C)` with `g Adj(g) = u 1_2`, then
`g^{-1} = u^{-1} Adj(g)` is a two-sided inverse lying in `GL_2(C)`. Two-sidedness uses that
`M_2(C)` is a finitely generated `R`-module (`[Stacks 05G8]`-type argument, here via Mathlib's
`OrzechProperty`), and `g^{-1} X (g^{-1})^τ ⊆ X` uses the same property on `M_2(C)/X`. -/
theorem glg_inv_spec {g : M₂} (hg : g ∈ glgGL2 q) {u : Rˣ}
    (hu : g * cliffordAdj q g = algebraMap R M₂ (u : R)) :
    g * ((↑u⁻¹ : R) • cliffordAdj q g) = 1 ∧ ((↑u⁻¹ : R) • cliffordAdj q g) * g = 1 ∧
      (↑u⁻¹ : R) • cliffordAdj q g ∈ glgGL2 q := by
  have : Module.Finite R (Clf q) := glg_cliffordAlgebra_finite (Qm := -q)
  have : Module.Finite R M₂ := inferInstanceAs (Module.Finite R (Fin 2 → Fin 2 → Clf q))
  set gi := (↑u⁻¹ : R) • cliffordAdj q g with hgi
  have hr : g * gi = 1 := by rw [hgi, mul_smul_comm, hu, glg_smul_one_eq]
  have hl : gi * g = 1 := mul_eq_one_symm_of_finite (R := R) hr
  refine ⟨hr, hl, ?_⟩
  have hXg := ((glgGL2_iff q g).1 hg).2
  rw [glgGL2_iff]
  refine ⟨⟨u⁻¹, ?_⟩, ?_⟩
  · have hag : cliffordAdj q g * g = algebraMap R M₂ (u : R) := by
      have := congrArg (fun A => (u : R) • A) hl
      simp only [hgi, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] at this
      rw [this, Algebra.algebraMap_eq_smul_one]
    rw [hgi, glg_adj_smul, glg_adj_adj, smul_mul_assoc, mul_smul_comm, hag, smul_smul,
      Algebra.smul_def, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  · -- `L(M) = g M g^τ` is bijective on `M_2(C)` and preserves `X`; it is surjective on `X`.
    let L : M₂ →ₗ[R] M₂ := LinearMap.mulLeft R g ∘ₗ LinearMap.mulRight R (matTau q g)
    have hL : ∀ M, L M = g * M * matTau q g := fun M => by simp [L, mul_assoc]
    have hτ : matTau q gi * matTau q g = 1 := by rw [← glg_matTau_mul, hr, glg_matTau_one]
    have hLX : glgX q ≤ (glgX q).comap L := fun M hM => by
      rw [Submodule.mem_comap, hL]; exact hXg M hM
    let f := (glgX q).mapQ (glgX q) L hLX
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨N, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨Submodule.Quotient.mk (gi * N * matTau q gi), ?_⟩
      rw [Submodule.mapQ_apply, hL]
      congr 1
      calc g * (gi * N * matTau q gi) * matTau q g
          = (g * gi) * N * (matTau q gi * matTau q g) := by simp only [mul_assoc]
        _ = N := by rw [hr, hτ, one_mul, mul_one]
    have hfi := OrzechProperty.injective_of_surjective_endomorphism f hf
    intro M hM
    have h0 : f (Submodule.Quotient.mk (gi * M * matTau q gi)) = 0 := by
      rw [Submodule.mapQ_apply, hL, Submodule.Quotient.mk_eq_zero]
      have e : g * (gi * M * matTau q gi) * matTau q g = M := by
        calc g * (gi * M * matTau q gi) * matTau q g
            = (g * gi) * M * (matTau q gi * matTau q g) := by simp only [mul_assoc]
          _ = M := by rw [hr, hτ, one_mul, mul_one]
      rw [e]; exact hM
    rw [← map_zero f] at h0
    exact (Submodule.Quotient.mk_eq_zero _).1 (hfi h0)

end MatrixInv

/-! ### The groups `GL_2(C)`, `SL_2(C)` and the isomorphisms with `GSpin(Q)`, `Spin(Q)` -/

section Groups

variable {W : Type*} [AddCommGroup W] [Module R W] (q : QuadraticForm R W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- `GL_2(C)` as a submonoid of `M_2(C)`. -/
def glgGL2Submonoid : Submonoid M₂ where
  carrier := glgGL2 q
  one_mem' := glg_one_mem q
  mul_mem' := glg_mul_mem q

theorem glgGL2Submonoid_mem {A : M₂} : A ∈ glgGL2Submonoid q ↔ A ∈ glgGL2 q := Iff.rfl

/-- The preimage `ψ^{-1}(z)` of an even element. -/
noncomputable def glgPsiInv {z : CliffordAlgebra (glgQ q)} (hz : z ∈ evenOdd (glgQ q) 0) : M₂ :=
  Classical.choose (glgPsiC_surj hz)

theorem glgPsiC_psiInv {z : CliffordAlgebra (glgQ q)} (hz : z ∈ evenOdd (glgQ q) 0) :
    glgPsiC q (glgPsiInv q hz) = z :=
  Classical.choose_spec (glgPsiC_surj hz)

variable {q}

theorem glg_bijOn_of_iff {S : Set M₂} {T : Set (CliffordAlgebra (glgQ q))}
    (hT : ∀ z ∈ T, z ∈ evenOdd (glgQ q) 0) (h : ∀ A, glgPsiC q A ∈ T ↔ A ∈ S) :
    Set.BijOn (glgPsiC q) S T := by
  refine ⟨fun A hA => (h A).2 hA, glgPsiC_injective.injOn, fun z hz => ?_⟩
  obtain ⟨A, rfl⟩ := glgPsiC_surj (hT z hz)
  exact ⟨A, (h A).1 hz, rfl⟩

/-- The unit `Δ(g) ∈ R^×` of `g ∈ GL_2(C)` (item (1) of `def:gl2`). -/
noncomputable def glgDetUnit (g : glgGL2Submonoid q) : Rˣ := Classical.choose g.2.1

theorem glgDetUnit_spec (g : glgGL2Submonoid q) :
    pseudodet q g = algebraMap R (Clf q) (glgDetUnit g : R) := Classical.choose_spec g.2.1

theorem glg_mul_adj_unit (g : glgGL2Submonoid q) :
    (g : M₂) * cliffordAdj q g = algebraMap R M₂ (glgDetUnit g : R) :=
  (glg_cond_i q g _).2 ⟨glgDetUnit_spec g, g.2.2.1⟩

variable [Module.Free R W] [Module.Finite R W]

omit [Module.Finite R W] in
theorem glgDetUnit_eq (g : glgGL2Submonoid q) {u : Rˣ}
    (hu : pseudodet q g = algebraMap R (Clf q) (u : R)) : glgDetUnit g = u := by
  apply Units.ext
  apply glg_algebraMap_injective (Qm := -q)
  rw [← glgDetUnit_spec, hu]

variable (q) in
/-- `lem:gl-is-group` (1): `GL_2(C)` is a group, with `g^{-1} = Δ(g)^{-1} Adj(g)`. -/
noncomputable instance glgGL2Group : Group (glgGL2Submonoid q) :=
  { (glgGL2Submonoid q).toMonoid with
    inv := fun g => ⟨(↑(glgDetUnit g)⁻¹ : R) • cliffordAdj q g,
      (glg_inv_spec q g.2 (glg_mul_adj_unit g)).2.2⟩
    inv_mul_cancel := fun g => Subtype.ext (glg_inv_spec q g.2 (glg_mul_adj_unit g)).2.1 }

/-- `lem:gl-is-group` (1): the inverse of `g ∈ GL_2(C)` is `Δ(g)^{-1} Adj(g)`. -/
theorem glgGL2_inv_eq (g : glgGL2Submonoid q) {u : Rˣ}
    (hu : pseudodet q g = algebraMap R (Clf q) (u : R)) :
    ((g⁻¹ : glgGL2Submonoid q) : M₂) = (↑u⁻¹ : R) • cliffordAdj q g := by
  change (↑(glgDetUnit g)⁻¹ : R) • cliffordAdj q g = _
  rw [glgDetUnit_eq g hu]

variable (q) in
/-- `lem:gl-is-group` (2): `Δ : GL_2(C) → R^×` is a group homomorphism. -/
noncomputable def glgDetHom : glgGL2Submonoid q →* Rˣ where
  toFun := glgDetUnit
  map_one' := glgDetUnit_eq 1 (by
    change pseudodet q 1 = _
    simp [pseudodet, Units.val_one, map_one])
  map_mul' g h := by
    apply glgDetUnit_eq
    change pseudodet q ((g : M₂) * h) = _
    rw [glg_pseudodet_eq, glg_adj_mul, show (g : M₂) * h * (cliffordAdj q h * cliffordAdj q g) =
        g * (h * cliffordAdj q h) * cliffordAdj q g by simp only [mul_assoc],
      glg_mul_adj_unit h, ← Algebra.commutes, mul_assoc, glg_mul_adj_unit g, ← map_mul,
      algebraMap_fin_two, mul_comm]
    rfl

omit [Module.Finite R W] in
theorem glgDetHom_spec (g : glgGL2Submonoid q) :
    algebraMap R (Clf q) (glgDetHom q g : R) = pseudodet q g := (glgDetUnit_spec g).symm

variable (q) in
/-- `lem:gl-is-group`: `SL_2(C)` is the kernel of `Δ`, hence a subgroup of `GL_2(C)`. -/
noncomputable def glgSL2Subgroup : Subgroup (glgGL2Submonoid q) := (glgDetHom q).ker

theorem glgSL2Subgroup_mem_iff (g : glgGL2Submonoid q) :
    g ∈ glgSL2Subgroup q ↔ (g : M₂) ∈ glgSL2 q := by
  rw [glgSL2Subgroup, MonoidHom.mem_ker]
  constructor
  · intro h
    refine ⟨g.2, ?_⟩
    rw [← glgDetHom_spec, h, Units.val_one, map_one]
  · intro h
    apply glgDetUnit_eq
    rw [h.2, Units.val_one, map_one]

/-- `ψ(A) ∈ GSpin(Q)` (`\widetilde{Clf}(Q)^×_+`, as defined after `defn:spin`) iff
`A ∈ GL_2(Clf(q))`. -/
theorem glgPsiC_mem_gspin_iff (A : M₂) :
    glgPsiC q A ∈ glgGSpin (glgQ q) ↔ A ∈ glgGL2 q := by
  rw [glg_gspin_iff, glgPsiC_mem_gspinMon_iff]

variable (q)

/-- `lem:pre-exceptional` (theorem at L2362-2394 of `cliff-revised-revision-01-auto.tex`),
the restriction statement:

  "Furthermore, `ψ` restricts to multiplicative bijections
  `SL_2(Clf(q)) → Spin(Q)`, `GL_2(Clf(q)) → GSpin(Q)`."

together with the facts used for it: `ψ = φ ∘ ι` is an `R`-algebra isomorphism
`M_2(Clf(q)) ≃ Clf(Q)_+` (`glgPsi`), `ψ(Adj(A)) = ψ(A)^*`, `ψ(A Adj(A)) = Ns(ψ(A))`, and
`Ns(ψ(A)) = Δ(A)` for `A ∈ GL_2(Clf(q))` (both read in `R`).

Here `Q = q - yz + x^2` on `W_Q = (W × (R × R)) × R`; its paper Clifford algebra `Clf(Q)` is
Mathlib's `CliffordAlgebra (glgQ q)` with `glgQ q = Q'(-(q - yz)) = -Q` (`Q'_neg_eq`), and
`Spin(Q)` (`defn:spin`), `GSpin(Q) = \widetilde{Clf}(Q)^×_+` are `glgSpin`, `glgGSpin`.
The proof follows the paper: conditions (i) `Ns(z) ∈ R^×` and (ii) `z W_Q z^* ⊆ W_Q` are
matched with items (1)-(2) and (3)-(6) of `def:gl2` through
`X = ψ^{-1}(W_Q e) = {(p v; s p̄)}`, with both inclusions (`glg_cond_ii`, `glg_cond_ii_big`).

Divergences: (1) the formula `eqn:psi-map` for `ψ` in even/odd parts is not restated (`ψ` is
defined as `φ ∘ ι`, and `φ`'s right-`e` formula is `bottPhi_apply`); (2) sign convention
`Clf Q = CliffordAlgebra (-Q)`; `Δ(A) ∈ Clf(q)` and `Ns(ψ(A)) ∈ Clf(Q)` are compared as images
of the same `u ∈ R^×`. The `SL_2 → Spin` bijection and the characterization
`glgPsiC_mem_gspinMon_iff` hold for every module `W`; only `GSpin` in its literal form
(`glg_gspin_iff`) uses the standing hypothesis that `W` is free of finite rank. -/
theorem lem_pre_exceptional :
    (∀ A B : M₂, glgPsiC q (A * B) = glgPsiC q A * glgPsiC q B) ∧
    (∀ A : M₂, glgPsiC q (cliffordAdj q A) = reverse (glgPsiC q A)) ∧
    (∀ A : M₂, glgPsiC q (A * cliffordAdj q A) = glgPsiC q A * reverse (glgPsiC q A)) ∧
    (∀ A ∈ glgGL2 q, ∃ u : Rˣ, pseudodet q A = algebraMap R (Clf q) (u : R) ∧
      glgPsiC q A * reverse (glgPsiC q A) = algebraMap R _ (u : R)) ∧
    Set.BijOn (glgPsiC q) (glgSL2 q) (glgSpin (glgQ q)) ∧
    Set.BijOn (glgPsiC q) (glgGL2 q) (glgGSpin (glgQ q)) := by
  refine ⟨glgPsiC_mul, glgPsiC_adj, glgPsiC_ns, fun A hA => ?_,
    glg_bijOn_of_iff (fun z hz => hz.1) glgPsiC_mem_spin_iff,
    glg_bijOn_of_iff (fun z hz => hz.1) glgPsiC_mem_gspin_iff⟩
  obtain ⟨u, hu⟩ := hA.1
  refine ⟨u, hu, ?_⟩
  rw [← glgPsiC_ns, (glg_cond_i q A u).2 ⟨hu, hA.2.1⟩, glgPsiC_algebraMap]

/-- `GSpin(Q)` as a submonoid of `Clf(Q)` (closure transported along `ψ`). -/
noncomputable def glgGSpinSubmonoid : Submonoid (CliffordAlgebra (glgQ q)) where
  carrier := glgGSpin (glgQ q)
  one_mem' := by
    rw [← glgPsiC_one (q := q)]
    exact (glgPsiC_mem_gspin_iff 1).2 (glg_one_mem q)
  mul_mem' := by
    intro z₁ z₂ h₁ h₂
    obtain ⟨A, rfl⟩ := glgPsiC_surj h₁.1
    obtain ⟨B, rfl⟩ := glgPsiC_surj h₂.1
    rw [← glgPsiC_mul]
    exact (glgPsiC_mem_gspin_iff _).2 (glg_mul_mem q ((glgPsiC_mem_gspin_iff A).1 h₁)
      ((glgPsiC_mem_gspin_iff B).1 h₂))

/-- `Spin(Q)` as a submonoid of `Clf(Q)` (closure transported along `ψ`). -/
noncomputable def glgSpinSubmonoid : Submonoid (CliffordAlgebra (glgQ q)) where
  carrier := glgSpin (glgQ q)
  one_mem' := by
    rw [← glgPsiC_one (q := q)]
    exact (glgPsiC_mem_spin_iff 1).2 ⟨glg_one_mem q, by simp [pseudodet]⟩
  mul_mem' := by
    intro z₁ z₂ h₁ h₂
    obtain ⟨A, rfl⟩ := glgPsiC_surj h₁.1
    obtain ⟨B, rfl⟩ := glgPsiC_surj h₂.1
    rw [← glgPsiC_mul]
    have hA := (glgPsiC_mem_spin_iff A).1 h₁
    have hB := (glgPsiC_mem_spin_iff B).1 h₂
    refine (glgPsiC_mem_spin_iff _).2 ⟨glg_mul_mem q hA.1 hB.1, ?_⟩
    have := (glgDetHom q).map_mul ⟨A, hA.1⟩ ⟨B, hB.1⟩
    have e := glgDetHom_spec (q := q) (⟨A, hA.1⟩ * ⟨B, hB.1⟩)
    rw [this, Units.val_mul, map_mul, glgDetHom_spec, glgDetHom_spec] at e
    change _ = pseudodet q (A * B) at e
    rw [← e, hA.2, hB.2, one_mul]

theorem glgGSpinSubmonoid_mem {z : CliffordAlgebra (glgQ q)} :
    z ∈ glgGSpinSubmonoid q ↔ z ∈ glgGSpin (glgQ q) := Iff.rfl

omit [Module.Finite R W] in
theorem glgSpinSubmonoid_mem {z : CliffordAlgebra (glgQ q)} :
    z ∈ glgSpinSubmonoid q ↔ z ∈ glgSpin (glgQ q) := Iff.rfl

/-- `lem:gl-is-group`, "in particular": `ψ` is a group isomorphism `GL_2(Clf(q)) ≅ GSpin(Q)`
(an isomorphism of monoids out of the group `GL_2(Clf(q))`). -/
noncomputable def glgGL2EquivGSpin : glgGL2Submonoid q ≃* glgGSpinSubmonoid q where
  toFun g := ⟨glgPsiC q g, (glgGSpinSubmonoid_mem q).2
    ((glgPsiC_mem_gspin_iff (g : M₂)).2 ((glgGL2Submonoid_mem q).1 g.2))⟩
  invFun z := ⟨glgPsiInv q ((glgGSpinSubmonoid_mem q).1 z.2).1, (glgGL2Submonoid_mem q).2
    ((glgPsiC_mem_gspin_iff _).1 (by rw [glgPsiC_psiInv]; exact z.2))⟩
  left_inv g := Subtype.ext (glgPsiC_injective (glgPsiC_psiInv q (glgPsiC_even _)))
  right_inv z := Subtype.ext (glgPsiC_psiInv q ((glgGSpinSubmonoid_mem q).1 z.2).1)
  map_mul' g h := Subtype.ext (glgPsiC_mul (g : M₂) h)

/-- `lem:gl-is-group`, "in particular": `ψ` is a group isomorphism `SL_2(Clf(q)) ≅ Spin(Q)`. -/
noncomputable def glgSL2EquivSpin : glgSL2Subgroup q ≃* glgSpinSubmonoid q where
  toFun g := ⟨glgPsiC q ((g : glgGL2Submonoid q) : M₂), (glgSpinSubmonoid_mem q).2
    ((glgPsiC_mem_spin_iff _).2 ((glgSL2Subgroup_mem_iff _).1 g.2))⟩
  invFun z :=
    have hA : glgPsiInv q ((glgSpinSubmonoid_mem q).1 z.2).1 ∈ glgSL2 q :=
      (glgPsiC_mem_spin_iff _).1 (by rw [glgPsiC_psiInv]; exact z.2)
    ⟨⟨_, (glgGL2Submonoid_mem q).2 hA.1⟩, (glgSL2Subgroup_mem_iff _).2 hA⟩
  left_inv g := Subtype.ext (Subtype.ext
    (glgPsiC_injective (glgPsiC_psiInv q (glgPsiC_even _))))
  right_inv z := Subtype.ext (glgPsiC_psiInv q ((glgSpinSubmonoid_mem q).1 z.2).1)
  map_mul' g h := Subtype.ext (glgPsiC_mul ((g : glgGL2Submonoid q) : M₂) h)

/-- `lem:gl-is-group` (corollary at L2423-2433 of `cliff-revised-revision-01-auto.tex`):

  "Let `C = Clf(W,q)`, where `W` is a free module of finite rank over a commutative ring `R`.
  (1) The sets `GL_2(C)` and `SL_2(C)` are groups, and the inverse of `g ∈ GL_2(C)` is
  `Δ(g)^{-1} Adj(g)`. (2) `Δ` is a homomorphism from `GL_2(C)` to `R^×`. In particular, the
  bijections of Theorem `lem:pre-exceptional` are group isomorphisms
  `SL_2(Clf(q)) ≅ Spin(Q)` and `GL_2(Clf(q)) ≅ GSpin(Q)`."

Conjuncts: `GL_2(C)` contains `1` and is closed under products; for `g ∈ GL_2(C)` with
`Δ(g) = u ∈ R^×`, `u^{-1} Adj(g)` is a two-sided inverse of `g` lying in `GL_2(C)`; in the
group `glgGL2Group` the inverse is `Δ(g)^{-1} Adj(g)`; `Δ(gh) = Δ(g)Δ(h)` and `Δ` is the
homomorphism `glgDetHom : GL_2(C) →* R^×`; `SL_2(C)` is its kernel `glgSL2Subgroup`; and the
group isomorphisms `glgGL2EquivGSpin`, `glgSL2EquivSpin` are given by `ψ`.

Proof (route D, the direct argument of the paper): `M_2(C)` is a finite `R`-module
(`glg_cliffordAlgebra_finite`), so the right inverse `u^{-1}Adj(g)` is two-sided
([Stacks, Tag 05G8], Mathlib's `OrzechProperty`). In place of the paper's Nakayama step on
`X ⊗ k(𝔪)` ([Stacks, Tag 00DV]) we use the same Tag 05G8 on the finite module `M_2(C)/X`:
`T(M) = g M g^τ` is bijective on `M_2(C)` and preserves `X`, so the induced endomorphism of
`M_2(C)/X` is surjective, hence injective, hence `T^{-1}(X) ⊆ X`, i.e.
`g^{-1} X (g^{-1})^τ ⊆ X`. This needs neither freeness of `X` nor residue fields.

Divergences: none in the hypotheses (`W` free of finite rank; freeness is used only through
projectivity, for `R ↪ C`, and finiteness for `M_2(C)` finite). "`Δ` is a homomorphism to
`R^×`" is read through the injection `R ↪ C`. Sign convention `Clf q = CliffordAlgebra (-q)`. -/
theorem lem_gl_is_group :
    (1 : M₂) ∈ glgGL2 q ∧
    (∀ g ∈ glgGL2 q, ∀ h ∈ glgGL2 q, g * h ∈ glgGL2 q) ∧
    (∀ g ∈ glgGL2 q, ∀ u : Rˣ, pseudodet q g = algebraMap R (Clf q) (u : R) →
      g * ((↑u⁻¹ : R) • cliffordAdj q g) = 1 ∧ ((↑u⁻¹ : R) • cliffordAdj q g) * g = 1 ∧
      (↑u⁻¹ : R) • cliffordAdj q g ∈ glgGL2 q) ∧
    (∀ (g : glgGL2Submonoid q) (u : Rˣ), pseudodet q g = algebraMap R (Clf q) (u : R) →
      ((g⁻¹ : glgGL2Submonoid q) : M₂) = (↑u⁻¹ : R) • cliffordAdj q g) ∧
    (∀ g h : glgGL2Submonoid q,
      pseudodet q ((g * h : glgGL2Submonoid q) : M₂) = pseudodet q g * pseudodet q h) ∧
    (∀ g : glgGL2Submonoid q, algebraMap R (Clf q) (glgDetHom q g : R) = pseudodet q g) ∧
    (∀ g : glgGL2Submonoid q, g ∈ glgSL2Subgroup q ↔ (g : M₂) ∈ glgSL2 q) ∧
    (∀ g : glgGL2Submonoid q, (glgGL2EquivGSpin q g : CliffordAlgebra (glgQ q)) =
      glgPsiC q g) ∧
    (∀ g : glgSL2Subgroup q, (glgSL2EquivSpin q g : CliffordAlgebra (glgQ q)) =
      glgPsiC q ((g : glgGL2Submonoid q) : M₂)) := by
  refine ⟨glg_one_mem q, fun g hg h hh => glg_mul_mem q hg hh, fun g hg u hu => ?_,
    fun g u hu => glgGL2_inv_eq g hu, fun g h => ?_, glgDetHom_spec,
    glgSL2Subgroup_mem_iff, fun _ => rfl, fun _ => rfl⟩
  · exact glg_inv_spec q hg ((glg_cond_i q g u).2 ⟨hu, hg.2.1⟩)
  · rw [← glgDetHom_spec, ← glgDetHom_spec, ← glgDetHom_spec, map_mul, Units.val_mul, map_mul]

end Groups

end CliffAuto.Clifford

