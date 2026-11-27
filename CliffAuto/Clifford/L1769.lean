import CliffAuto.Clifford.GLGroup

/-!
# `L1769-lemma`: `Spin = Pin ∩ GSpin` and the monoid description of `GSpin`

The unlabelled lemma at L1769-1774 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex` (subsection "The Pin and
Spin Groups"), with the definitions it uses:

* `defn:spin` (L1752-1755): `Spin(W,q) = {a ∈ Clf(q)_+^mon : ns(a) = 1, a W a^* ⊆ W}`
  (`spinSet`);
* L1761-1763: `\widetilde{Clf}(W,q)^× = {x ∈ Clf(W,q)^× : x W (x')^{-1} ⊆ W}`
  (`imCliffordGroup`), `GSpin(W,q) = \widetilde{Clf}(W,q)^×_+` (`gspinSet`),
  `Pin(W,q) = {u ∈ \widetilde{Clf}(W,q)^× : u ū = 1}` (`pinSet`).

Here `Clf(W,q)^×` is the Clifford group of `defn:CliffordGroup` (invertible elements of the
Clifford monoid, `cliffordGroup`), `Clf(q)_+^mon = Clf(q)^mon ∩ Clf(q)_+`, and `W ⊆ Clf(W,q)` is
`ImVec q`. Paper convention: `Clf q = CliffordAlgebra (-q)`; `a^* = transpose q a`,
`a' = parity q a`, `ā = bar q a`. `(x')^{-1}` is `Ring.inverse (parity q x)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- `defn:spin` (L1752-1755): `Spin(W,q) = {a ∈ Clf(q)_+^mon : ns(a) = 1, a W a^* ⊆ W}`. -/
def spinSet : Set (Clf q) :=
  {a | a ∈ evenOdd (-q) 0 ∧ a ∈ cliffordMonoid q ∧ ns q a = 1 ∧
    ∀ w ∈ ImVec q, a * w * transpose q a ∈ ImVec q}

/-- L1761: the imaginary Clifford group
`\widetilde{Clf}(W,q)^× = {x ∈ Clf(W,q)^× : x W (x')^{-1} ⊆ W}`. -/
def imCliffordGroup : Set (Clf q) :=
  {x | x ∈ cliffordGroup q ∧ ∀ w ∈ ImVec q, x * w * Ring.inverse (parity q x) ∈ ImVec q}

/-- L1761: `GSpin(W,q) = \widetilde{Clf}(W,q)^×_+`. -/
def gspinSet : Set (Clf q) :=
  {x | x ∈ imCliffordGroup q ∧ x ∈ evenOdd (-q) 0}

/-- L1763: `Pin(W,q) = {u ∈ \widetilde{Clf}(W,q)^× : u ū = 1}`. -/
def pinSet : Set (Clf q) :=
  {u | u ∈ imCliffordGroup q ∧ nrd q u = 1}

/-- The right-hand side of part (2) of the lemma at L1772:
`{a ∈ Clf(q)_+^mon : nrd(a) ∈ R^×, a W a^* ⊆ W}`. -/
def gspinMonSet : Set (Clf q) :=
  {a | a ∈ evenOdd (-q) 0 ∧ a ∈ cliffordMonoid q ∧ IsScalarUnit q (nrd q a) ∧
    ∀ w ∈ ImVec q, a * w * transpose q a ∈ ImVec q}

omit [Module R W] in
private theorem inverse_eq_of_mul {A : Type*} [Ring A] {x t : A} (hx : IsUnit x)
    (h : x * t = 1) : Ring.inverse x = t := by
  rw [Ring.inverse_of_isUnit hx]
  exact Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact h)

/-- Part (1) of the lemma at L1769-1774 of the auto tex:
"`Spin(W,q) = Pin(W,q) ∩ GSpin(W,q)`."

DIVERGENCE: added hypothesis `[Module.Finite R (Clf q)]` (it holds when `W` is finitely
generated, `glg_cliffordAlgebra_finite`). The direction `Spin ⊆ Pin` needs `a` to be invertible
from `a a^* = 1`, i.e. the right inverse `a^*` to be two-sided; the proof of
`lem:conjugations` (1)-(2) gets this from module finiteness (L1475). -/
theorem L1769_lemma_1 [Module.Finite R (Clf q)] :
    spinSet q = pinSet q ∩ gspinSet q := by
  ext a
  constructor
  · rintro ⟨hev, hmon, hns, hW⟩
    have hns' : a * transpose q a = 1 := hns
    have hl : transpose q a * a = 1 := mul_eq_one_symm_of_finite (R := R) hns'
    have hu : IsUnit a := ⟨⟨a, _, hns', hl⟩, rfl⟩
    have hpar : parity q a = a := involute_eq_of_mem_even hev
    have hinv : Ring.inverse (parity q a) = transpose q a := by
      rw [hpar]; exact inverse_eq_of_mul hu hns'
    have himc : a ∈ imCliffordGroup q := ⟨⟨hmon, hu⟩, by rw [hinv]; exact hW⟩
    refine ⟨⟨himc, ?_⟩, himc, hev⟩
    rw [conjugations_5_norm q hev]; exact hns
  · rintro ⟨⟨⟨⟨hmon, hu⟩, hW⟩, hnrd⟩, -, hev⟩
    have hns : ns q a = 1 := by rw [← conjugations_5_norm q hev]; exact hnrd
    have hpar : parity q a = a := involute_eq_of_mem_even hev
    have hinv : Ring.inverse (parity q a) = transpose q a := by
      rw [hpar]; exact inverse_eq_of_mul hu hns
    refine ⟨hev, hmon, hns, ?_⟩
    rw [← hinv]; exact hW

/-- Part (2) of the lemma at L1769-1774 of the auto tex:
"`GSpin(W,q) = {a ∈ Clf(q)_+^mon : nrd(a) ∈ R^×, a W a^* ⊆ W}`."

DIVERGENCE: added hypotheses `[Module.Finite R W] [Module.Projective R W]` (the manuscript's
quadratic spaces carry no finiteness condition, but the proof relies on `lem:conjugations`,
whose items (1) and (8) use that `Clf(W,q)` is a finitely generated `R`-module and that `R` is
a direct summand of `Clf(W,q)`, L1475 and L1493). They give `Module.Finite R (Clf q)`
(`glg_cliffordAlgebra_finite`) and a scalar retraction `Clf q → R` (`glg_exists_retraction`). -/
theorem L1769_lemma_2 [Module.Finite R W] [Module.Projective R W] :
    gspinSet q = gspinMonSet q := by
  have : Module.Finite R (Clf q) := glg_cliffordAlgebra_finite (Qm := -q)
  ext a
  constructor
  · rintro ⟨⟨⟨hmon, hu⟩, hW⟩, hev⟩
    obtain ⟨ε, hε⟩ := glg_exists_retraction (Qm := -q)
    have hnrd : IsScalarUnit q (nrd q a) := conjugations_8 q hu hmon.1 ε hε
    have hns : IsScalarUnit q (ns q a) := by rw [← conjugations_5_norm q hev]; exact hnrd
    have hpar : parity q a = a := involute_eq_of_mem_even hev
    rw [hpar, Ring.inverse_of_isUnit hu] at hW
    exact ⟨hev, hmon, hnrd, ((conjugations_3 q hu hns).1).2 hW⟩
  · rintro ⟨hev, hmon, hnrd, hW⟩
    obtain ⟨hu, -⟩ := conjugations_1 q hnrd
    have hns : IsScalarUnit q (ns q a) := by rw [← conjugations_5_norm q hev]; exact hnrd
    have hpar : parity q a = a := involute_eq_of_mem_even hev
    refine ⟨⟨⟨hmon, hu⟩, ?_⟩, hev⟩
    rw [hpar, Ring.inverse_of_isUnit hu]
    exact ((conjugations_3 q hu hns).1).1 hW

/-- The lemma at L1769-1774 of `cliff-revised-revision-01-auto.tex` (inventory ID
`L1769-lemma`):
"(1) `Spin(W,q) = Pin(W,q) ∩ GSpin(W,q)`. (2) `GSpin(W,q) = {a ∈ Clf(q)_+^mon : nrd(a) ∈ R^×,
a W a^* ⊆ W}`."

DIVERGENCE: added hypotheses `[Module.Finite R W] [Module.Projective R W]`; see
`L1769_lemma_1` (which needs only `Module.Finite R (Clf q)`) and `L1769_lemma_2`.
Paper convention: `Clf q = CliffordAlgebra (-q)`. -/
theorem L1769_lemma [Module.Finite R W] [Module.Projective R W] :
    spinSet q = pinSet q ∩ gspinSet q ∧ gspinSet q = gspinMonSet q := by
  have : Module.Finite R (Clf q) := glg_cliffordAlgebra_finite (Qm := -q)
  exact ⟨L1769_lemma_1 q, L1769_lemma_2 q⟩

end CliffAuto.Clifford
