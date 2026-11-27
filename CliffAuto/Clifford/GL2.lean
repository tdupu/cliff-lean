import CliffAuto.Clifford.Conjugations

/-!
# Section 2 of `cliff-revised.tex`: pseudodeterminant, matrix involutions, and the
computational core of `thm:gl2-short` items (5)-(6)

* the pseudodeterminant `Δ(g) = a d^* - b c^*` (L1612-1616): `pseudodet`;
* the matrix involutions `eqn:matrix-involutions-i`, `eqn:matrix-involutions-ii`
  (L2090-2101) and the identity `A^a = A^{τσ} = A^{στ}` (L2101):
  `cliffordAdj`, `matTau`, `matSigma`, `matTauU`, `matSigmaU`, `adj_eq_tau_sigma`,
  `adj_eq_sigma_tau`;
* the computational core of `thm:gl2-short` (L1669-1813), items (5) and (6) of
  `def:gl2` (the referee review, finding S02-36, checked these steps; S02-08 lists what is
  wrong elsewhere in the proof): `trd_mul_mem_one`, `gl2_item5_identity`, `gl2_item5_core`,
  `gl2_item5`, `gl2_item6_a_eq_zero_identity`, `gl2_item6_a_eq_zero_core`,
  `gl2_item6_identity`, `gl2_item6_core`.

This file does NOT define `GL_2(C)` or `SL_2(C)` and does NOT claim they are groups
(`lem:gl-is-group` is BLOCKING in the referee review, cluster A).

Sign convention: the paper's `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)` (paper:
`v^2 = -q(v)`; Mathlib: `ι m ^ 2 = +Q m`); see `CliffAuto.Clifford.Basic`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code under a workflow orchestration script) on 2026-11-08, working
for Taylor Dupuy. All Lean statements and proofs in this file are AI-generated, following
the AI referee review `ai/2026-11-08-referee-cliff-revised/sec-02-clifford.md`. The
proofs are checked by the Lean kernel; the fidelity of each statement to the manuscript
has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

theorem mul_algebraMap_eq_smul (y : Clf q) (r : R) : y * algebraMap R (Clf q) r = r • y := by
  rw [← Algebra.commutes, Algebra.smul_def]

theorem algebraMap_mul_eq_smul (y : Clf q) (r : R) : algebraMap R (Clf q) r * y = r • y :=
  (Algebra.smul_def r y).symm

/-! ### The pseudodeterminant and the matrix involutions -/

/-- The pseudodeterminant (L1612-1616): `Δ(g) = a d^* - b c^*` for
`g = (a b; c d) ∈ M_2(Clf(W,q))`. (Paper convention: `Clf q = CliffordAlgebra (-q)`.) -/
def pseudodet (g : Matrix (Fin 2) (Fin 2) (Clf q)) : Clf q :=
  g 0 0 * transpose q (g 1 1) - g 0 1 * transpose q (g 1 0)

/-- The Clifford adjugate `Adj(A) = A^a = (d^*, -b^*; -c^*, a^*)`
(`eqn:matrix-involutions-i`, L2093-2095). -/
def cliffordAdj (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Matrix (Fin 2) (Fin 2) (Clf q) :=
  !![transpose q (A 1 1), -transpose q (A 0 1); -transpose q (A 1 0), transpose q (A 0 0)]

/-- The transported transpose `A^τ = (d̄, b̄; c̄, ā)` (`eqn:matrix-involutions-i`). -/
def matTau (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Matrix (Fin 2) (Fin 2) (Clf q) :=
  !![bar q (A 1 1), bar q (A 0 1); bar q (A 1 0), bar q (A 0 0)]

/-- The transported parity involution `A^σ = (a', -b'; -c', d')`
(`eqn:matrix-involutions-i`). -/
def matSigma (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Matrix (Fin 2) (Fin 2) (Clf q) :=
  !![parity q (A 0 0), -parity q (A 0 1); -parity q (A 1 0), parity q (A 1 1)]

/-- `A^{\underline τ} = (d̄, b^*; c^*, ā)` (`eqn:matrix-involutions-ii`, L2097-2099). -/
def matTauU (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Matrix (Fin 2) (Fin 2) (Clf q) :=
  !![bar q (A 1 1), transpose q (A 0 1); transpose q (A 1 0), bar q (A 0 0)]

/-- `A^{\underline σ} = (a, -b'; -c', d)` (`eqn:matrix-involutions-ii`). -/
def matSigmaU (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Matrix (Fin 2) (Fin 2) (Clf q) :=
  !![A 0 0, -parity q (A 0 1); -parity q (A 1 0), A 1 1]

/-- L2101: `A^a = A^{τσ}`, i.e. `Adj(A) = (A^σ)^τ`. -/
theorem adj_eq_tau_sigma (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    cliffordAdj q A = matTau q (matSigma q A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordAdj, matTau, matSigma, bar_parity]

/-- L2101: `A^a = A^{στ}`, i.e. `Adj(A) = (A^τ)^σ`. -/
theorem adj_eq_sigma_tau (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    cliffordAdj q A = matSigma q (matTau q A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordAdj, matTau, matSigma, parity_bar]

theorem matTau_matTau (A : Matrix (Fin 2) (Fin 2) (Clf q)) : matTau q (matTau q A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matTau, bar_bar]

theorem matSigma_matSigma (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    matSigma q (matSigma q A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matSigma]

/-! ### `thm:gl2-short`: the computational core of items (5) and (6) -/

/-- `eqn:yybarinR` (L1765-1768): if `u, v ∈ Vec(C)` then `y + ȳ ∈ R` for `y = uv`, i.e.
`trd(uv) ∈ R`. ("`∈ R`" is membership in `1 = R·1 ⊆ Clf(W,q)`.) -/
theorem trd_mul_mem_one {u v : Clf q} (hu : u ∈ Vec q) (hv : v ∈ Vec q) :
    trd q (u * v) ∈ (1 : Submodule R (Clf q)) := by
  obtain ⟨r, p, rfl⟩ := (mem_Vec_iff q u).mp hu
  obtain ⟨s, w, rfl⟩ := (mem_Vec_iff q v).mp hv
  rw [Submodule.mem_one]
  refine ⟨r * s + r * s + QuadraticMap.polar (-q) p w, ?_⟩
  simp only [trd, bar_mul, map_add, bar_algebraMap, bar_ι, map_mul]
  have hpw : clfι q p * clfι q w + clfι q w * clfι q p =
      algebraMap R (Clf q) (QuadraticMap.polar (-q) p w) := ι_mul_ι_add_swap p w
  rw [← hpw]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, neg_mul, mul_neg, smul_add, smul_neg]
  rw [mul_comm s r]
  abel

/-- `thm:gl2-short`, item (5), the identity of L1772:
`nrd(b^*) a x b̄ = a b^* b' x b̄ = (a b^*)(b x' b^*)'`. -/
theorem gl2_item5_identity (a b x : Clf q) :
    a * nrd q (transpose q b) * x * bar q b =
      (a * transpose q b) * parity q (b * parity q x * transpose q b) := by
  simp only [nrd, bar_transpose, parity_mul, parity_parity, parity_transpose, mul_assoc]

/-- `thm:gl2-short`, item (5), computational core (L1760-1775): if `a b^* ∈ Vec(C)`,
`b ∈ C^mon`, `nrd(b^*) = n ∈ R`, and `x ∈ Vec(C)`, then
`n (a x b̄ + b x̄ ā) ∈ R`. Note `b x̄ ā = \overline{a x b̄}`.

DIVERGENCE: the paper derives `nrd(b^*) ∈ R` from "`C^mon` is closed under transposition"
(an unlabeled lemma that depends on S02-03/S02-11, not safe now); here it is the hypothesis
`hnb`. -/
theorem gl2_item5_core {a b x : Clf q} {n : R} (hab : a * transpose q b ∈ Vec q)
    (hb : b ∈ cliffordMonoid q) (hnb : nrd q (transpose q b) = algebraMap R (Clf q) n)
    (hx : x ∈ Vec q) :
    n • (a * x * bar q b + b * bar q x * bar q a) ∈ (1 : Submodule R (Clf q)) := by
  have hv : parity q (b * parity q x * transpose q b) ∈ Vec q :=
    parity_mem_Vec q (hb.2 _ (parity_mem_Vec q hx))
  have key := trd_mul_mem_one q hab hv
  have e : n • (a * x * bar q b) = (a * transpose q b) *
      parity q (b * parity q x * transpose q b) := by
    rw [← gl2_item5_identity, hnb]
    simp only [mul_algebraMap_eq_smul, smul_mul_assoc]
  have ebar : b * bar q x * bar q a = bar q (a * x * bar q b) := by
    rw [bar_mul, bar_mul, bar_bar, mul_assoc]
  rw [ebar, smul_add, ← map_smul, e]
  exact key

/-- `thm:gl2-short`, item (5) of `def:gl2` (L1760-1775), with the cancellation of the
nonzero scalar `nrd(b^*)` via `lem:int-domain-module`: over an integral domain, if
`Clf(W,q)` is free and `R·1` has a complement, then `a x b̄ + b x̄ ā ∈ R` for `x ∈ Vec(C)`.
The case `b = 0` is immediate.

DIVERGENCE: (i) `nrd(b^*) ∈ R`, `nrd(b^*) ≠ 0` (which the paper gets from strong
anisotropy, S02-03, not safe now) are hypotheses; (ii) freeness of `Clf(W,q)` and the
complement of `R·1` (from the basis theorem, S02-20, an imported obligation) are
hypotheses. -/
theorem gl2_item5 [IsDomain R] [Module.Free R (Clf q)] {P : Submodule R (Clf q)}
    (hP : IsCompl (1 : Submodule R (Clf q)) P) {a b x : Clf q} {n : R}
    (hab : a * transpose q b ∈ Vec q) (hb : b ∈ cliffordMonoid q)
    (hnb : nrd q (transpose q b) = algebraMap R (Clf q) n) (hn : n ≠ 0) (hx : x ∈ Vec q) :
    a * x * bar q b + b * bar q x * bar q a ∈ (1 : Submodule R (Clf q)) :=
  (int_domain_module hP (gl2_item5_core q hab hb hnb hx)).resolve_right hn

/-- `thm:gl2-short`, item (6), case `a = 0`, the identity of L1782-1784:
`nrd(b^*) b x̄ c̄ = b x̄ b^* b' c̄ = (b x̄ b^*)(b c^*)'`. -/
theorem gl2_item6_a_eq_zero_identity (b c x : Clf q) :
    b * bar q x * nrd q (transpose q b) * bar q c =
      (b * bar q x * transpose q b) * parity q (b * transpose q c) := by
  simp only [nrd, bar_transpose, parity_mul, parity_transpose, mul_assoc]

/-- `thm:gl2-short`, item (6), case `a = 0` (L1778-1785): if `b ∈ C^mon`, `b c^* ∈ R`
(as `Δ = -b c^* ∈ R^×`), `nrd(b^*) = n ∈ R` and `x ∈ Vec(C)`, then
`n · b x̄ c̄ ∈ Vec(C)`; so `a x d̄ + b x̄ c̄ ∈ Vec(C)` after cancelling `n ≠ 0`.

DIVERGENCE: `nrd(b^*) ∈ R` (from the transpose-closure lemma, not safe now) is the
hypothesis `hnb`; the cancellation of `n` is left to `int_domain_module`. -/
theorem gl2_item6_a_eq_zero_core {b c x : Clf q} {n t : R} (hb : b ∈ cliffordMonoid q)
    (hbc : b * transpose q c = algebraMap R (Clf q) t)
    (hnb : nrd q (transpose q b) = algebraMap R (Clf q) n) (hx : x ∈ Vec q) :
    n • (b * bar q x * bar q c) ∈ Vec q := by
  have h := gl2_item6_a_eq_zero_identity q b c x
  rw [hnb, hbc, AlgHom.commutes] at h
  simp only [mul_algebraMap_eq_smul, smul_mul_assoc] at h
  rw [h]
  exact (Vec q).smul_mem _ (hb.2 _ (bar_mem_Vec q hx))

/-- `thm:gl2-short`, item (6), case `a ≠ 0`, the identity of L1788-1801: if `a b^* = b a^*`
and `nrd(a^*) = a^* a' = N` is central (a scalar), then
`N (a x d̄ + b x̄ c̄) = a x a^* (a d^* - b c^*)' + a · trd(x (a^* b')) · c̄`.
(Here `trd(x (a^* b')) = x (a^* b') + \overline{a^* b'} x̄` is the `r` of the paper.) -/
theorem gl2_item6_identity {a b c d x : Clf q} {n : R}
    (hab : a * transpose q b = b * transpose q a)
    (hna : nrd q (transpose q a) = algebraMap R (Clf q) n) :
    algebraMap R (Clf q) n * (a * x * bar q d + b * bar q x * bar q c) =
      a * x * transpose q a * parity q (a * transpose q d - b * transpose q c) +
        a * trd q (x * (transpose q a * parity q b)) * bar q c := by
  have hna' : transpose q a * parity q a = algebraMap R (Clf q) n := by
    rw [← hna, nrd, bar_transpose]
  have hab' : ∀ z : Clf q, a * (transpose q b * z) = b * (transpose q a * z) := by
    intro z; rw [← mul_assoc, hab, mul_assoc]
  have hn' : ∀ z : Clf q, transpose q a * (parity q a * z) = algebraMap R (Clf q) n * z := by
    intro z; rw [← mul_assoc, hna']
  simp only [trd, bar_mul, bar_parity, bar_transpose, map_sub, map_mul, parity_transpose,
    mul_add, add_mul, mul_sub, mul_assoc, hab', hn']
  simp only [algebraMap_mul_eq_smul, mul_smul_comm]
  abel

/-- `thm:gl2-short`, item (6), case `a ≠ 0` (L1786-1806): with `a b^* = b a^*`,
`nrd(a^*) = n ∈ R`, `Δ = a d^* - b c^* = δ ∈ R^×`, `a c̄ ∈ Vec(C)`, `a^* b' ∈ Vec(C)` and
`x ∈ Vec(C)`, one has `n (a x d̄ + b x̄ c̄) ∈ Vec(C) ⟺ a x a^* ∈ Vec(C)`.

DIVERGENCE: `nrd(a^*) ∈ R` and `a^* b' ∈ Vec(C)` are hypotheses (the paper derives them
from the transpose-closure lemma and an earlier step of the proof, not safe now); the
cancellation of `n ≠ 0` is left to `int_domain_module`. -/
theorem gl2_item6_core {a b c d x : Clf q} {n : R} {δ : Rˣ}
    (hab : a * transpose q b = b * transpose q a)
    (hna : nrd q (transpose q a) = algebraMap R (Clf q) n)
    (hΔ : a * transpose q d - b * transpose q c = algebraMap R (Clf q) δ)
    (hac : a * bar q c ∈ Vec q) (hab'' : transpose q a * parity q b ∈ Vec q)
    (hx : x ∈ Vec q) :
    n • (a * x * bar q d + b * bar q x * bar q c) ∈ Vec q ↔
      a * x * transpose q a ∈ Vec q := by
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp (trd_mul_mem_one q hx hab'')
  have h := gl2_item6_identity q (d := d) (c := c) (x := x) hab hna
  rw [hΔ, AlgHom.commutes, ← hr] at h
  simp only [mul_algebraMap_eq_smul, algebraMap_mul_eq_smul, smul_mul_assoc] at h
  rw [h]
  have hδ : ∀ y : Clf q, (δ : R) • y ∈ Vec q ↔ y ∈ Vec q := by
    intro y
    have := Submodule.smul_mem_iff' (Vec q) δ (x := y)
    rwa [Units.smul_def] at this
  rw [← hδ (a * x * transpose q a)]
  constructor
  · intro hs
    have := (Vec q).sub_mem hs ((Vec q).smul_mem r hac)
    rwa [add_sub_cancel_right] at this
  · intro hs
    exact (Vec q).add_mem hs ((Vec q).smul_mem r hac)

end CliffAuto.Clifford
