import CliffAuto.CasesLarge.C111

/-!
# §13: the fundamental domain `F` of `PSL₂(𝒪₄)_∞`

`cliff-revised.tex`, `cor:O4-F` (l. 6708–6713) and the Remark that follows it
(l. 6715–6723).

Points of `V₄ = span(1, i₁, i₂, i₃) ≅ ℝ⁴` are written `(a, b, c, d)`
(coordinates of `1, i₁, i₂, i₃`). As in the manuscript,

* `L = {0 ≤ d ≤ c ≤ b ≤ a ≤ 1/2, a ≥ b + c + d}`,
* `σ(a,b,c,d) = (a,b,d,c)`, `τ(a,b,c,d) = (a,b,c,-d)`,
* `F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)`.

The Remark (l. 6715) — the inequality description of `F`, and the reduction
to seven inequalities — is proved here (`F_eq_ineqs`, `F_eq_ineqs_reduced`).
The fundamental-domain statement `cor:O4-F` is stated (`cor_O4_F`) and not
proved. The referee (S13-03) marks the surrounding 24-cell theorem and the
`W(F₄)` lemma as false/misstated; they are not formalized. `cor:O4-F` itself
and the Remark are recorded as verified.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code,
via a workflow orchestration script) working for Taylor Dupuy, 2026-11-08.
Responsibility for the mathematics stays with the human authors; no human has
reviewed this file yet.
-/

namespace CliffCases.C111

open CliffCases

/-- A point `(a, b, c, d)` of `V₄`. -/
abbrev P4 := ℝ × ℝ × ℝ × ℝ

/-- The locus `L` (l. 6681). -/
def Lset : Set P4 :=
  {p | 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ 1/2 ∧
    p.2.1 + p.2.2.1 + p.2.2.2 ≤ p.1}

/-- `σ(a,b,c,d) = (a,b,d,c)`. -/
def σ (p : P4) : P4 := (p.1, p.2.1, p.2.2.2, p.2.2.1)

/-- `τ(a,b,c,d) = (a,b,c,-d)`. -/
def τ (p : P4) : P4 := (p.1, p.2.1, p.2.2.1, -p.2.2.2)

/-- `F = L ∪ σ(L) ∪ τ(L) ∪ στ(L)` (`cor:O4-F`). -/
def F : Set P4 := Lset ∪ σ '' Lset ∪ τ '' Lset ∪ (σ ∘ τ) '' Lset

/-- The inequalities of the Remark, l. 6716:
`1/2 ≥ a ≥ b ≥ ±c; b ≥ ±d; a ≥ b + c ± d; a ≥ b - c + d; c + d ≥ 0`. -/
def Fineq : Set P4 :=
  {p | p.1 ≤ 1/2 ∧ p.2.1 ≤ p.1 ∧ p.2.2.1 ≤ p.2.1 ∧ -p.2.2.1 ≤ p.2.1 ∧
    p.2.2.2 ≤ p.2.1 ∧ -p.2.2.2 ≤ p.2.1 ∧ p.2.1 + p.2.2.1 + p.2.2.2 ≤ p.1 ∧
    p.2.1 + p.2.2.1 - p.2.2.2 ≤ p.1 ∧ p.2.1 - p.2.2.1 + p.2.2.2 ≤ p.1 ∧
    0 ≤ p.2.2.1 + p.2.2.2}

/-- The reduced list of the Remark, l. 6722–6723:
`1/2 ≥ a, b ≥ c, b ≥ d, c + d ≥ 0, a ≥ b + c ± d, a ≥ b - c + d`. -/
def FineqReduced : Set P4 :=
  {p | p.1 ≤ 1/2 ∧ p.2.2.1 ≤ p.2.1 ∧ p.2.2.2 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 + p.2.2.2 ∧
    p.2.1 + p.2.2.1 + p.2.2.2 ≤ p.1 ∧ p.2.1 + p.2.2.1 - p.2.2.2 ≤ p.1 ∧
    p.2.1 - p.2.2.1 + p.2.2.2 ≤ p.1}

theorem mem_σ_image (p : P4) : p ∈ σ '' Lset ↔ σ p ∈ Lset := by
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro h; exact ⟨σ p, h, rfl⟩

theorem mem_τ_image (p : P4) : p ∈ τ '' Lset ↔ τ p ∈ Lset := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : τ (τ q) = q := by
      obtain ⟨a, b, c, d⟩ := q; simp [τ]
    rw [this]; exact hq
  · intro h
    refine ⟨τ p, h, ?_⟩
    obtain ⟨a, b, c, d⟩ := p; simp [τ]

theorem mem_στ_image (p : P4) : p ∈ (σ ∘ τ) '' Lset ↔ τ (σ p) ∈ Lset := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : τ (σ ((σ ∘ τ) q)) = q := by
      obtain ⟨a, b, c, d⟩ := q; simp [τ, σ]
    rw [this]; exact hq
  · intro h
    refine ⟨τ (σ p), h, ?_⟩
    obtain ⟨a, b, c, d⟩ := p; simp [τ, σ]

/-- **Remark l. 6715 (first part).** `F` is described by the inequalities
`1/2 ≥ a ≥ b ≥ ±c; b ≥ ±d; a ≥ b + c ± d; a ≥ b - c + d; c + d ≥ 0`. -/
theorem F_eq_ineqs : F = Fineq := by
  ext p
  obtain ⟨a, b, c, d⟩ := p
  simp only [F, Set.mem_union, mem_σ_image, mem_τ_image, mem_στ_image]
  simp only [Lset, Fineq, σ, τ, Set.mem_setOf_eq]
  constructor
  · rintro (((h | h) | h) | h) <;> obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rcases le_total 0 d with hd | hd
    · rcases le_total d c with hcd | hcd
      · left; left; left; exact ⟨hd, hcd, h3, h2, h1, h7⟩
      · rcases le_total 0 c with hc | hc
        · left; left; right; exact ⟨hc, hcd, h5, h2, h1, by linarith⟩
        · right; exact ⟨by linarith, by linarith, h5, h2, h1, by linarith⟩
    · left; right; exact ⟨by linarith, by linarith, h3, h2, h1, by linarith⟩

/-- **Remark l. 6715 (second part).** Only seven inequalities are needed:
`1/2 ≥ a, b ≥ c, b ≥ d, c + d ≥ 0, a ≥ b + c ± d, a ≥ b - c + d`. -/
theorem F_eq_ineqs_reduced : F = FineqReduced := by
  rw [F_eq_ineqs]
  ext p
  obtain ⟨a, b, c, d⟩ := p
  simp only [Fineq, FineqReduced, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h3, h5, h10, h7, h8, h9⟩
  · rintro ⟨h1, h3, h5, h10, h7, h8, h9⟩
    exact ⟨h1, by linarith, h3, by linarith, h5, by linarith, h7, h8, h9, h10⟩

/-! ### `cor:O4-F` -/

/-- The point of `V₄ ⊗ ℝ` with coordinates `(a, b, c, d)` as a function. -/
def P4.toFun (p : P4) : Fin 4 → ℝ := ![p.1, p.2.1, p.2.2.1, p.2.2.2]

/-- The action of `π_u τ_v ∈ Γ_∞` on `V₄ ⊗ ℝ`: `x ↦ u x u* + v`
(`piMat` is the rational matrix of `x ↦ u x u*` on `span(1,i₁,i₂,i₃)`). -/
noncomputable def actΓ (u : A) (v : Fin 4 → ℚ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun r => ∑ c, (piMat u r c : ℝ) * x c + v r

/-- `v` (coordinates on `1, i₁, i₂, i₃`) lies in `Vec(𝒪₄)`. -/
def InVecO4 (v : Fin 4 → ℚ) : Prop :=
  (Cl.mk ![v 0, v 1, v 2, 0, v 3, 0, 0, 0] : A) ∈ O4

/-- **`cor:O4-F`** (l. 6708–6713): `F` is a fundamental domain for
`PSL₂(𝒪₄)_∞ = {x ↦ u x u* + v : u ∈ 𝒪₄^×, v ∈ Vec(𝒪₄)}` acting on `V₄ ⊗ ℝ`:
every point has an image in `F`, and two interior points of `F` in the same
orbit coincide. Stated, not proved. -/
theorem cor_O4_F :
    (∀ x : Fin 4 → ℝ, ∃ u ∈ units O4, ∃ v, InVecO4 v ∧ ∃ p ∈ F, actΓ u v x = p.toFun) ∧
    (∀ p ∈ interior F, ∀ q ∈ interior F, ∀ u ∈ units O4, ∀ v, InVecO4 v →
      actΓ u v p.toFun = q.toFun → p = q) := by
  sorry

end CliffCases.C111
