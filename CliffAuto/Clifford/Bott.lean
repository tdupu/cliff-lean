import CliffAuto.Clifford.Basic

/-!
# Section 2 of `cliff-revised.tex`: First Bott periodicity (`lem:bott2`)

`lem:bott2` (First Bott Periodicity, L2039-2078): an algebra isomorphism
`φ : Clf(q) → Clf(q + x_0^2)_+`, `φ(v_+ + v_-) = v_+ + v_- e`, with the involution identities
`eqn:phi-involutions`. It is connected to Mathlib's `CliffordAlgebra.equivEven`.

## Sign convention and the connection with Mathlib

The paper's `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)` (paper: `v^2 = -q(v)`, Mathlib:
`ι m ^ 2 = +Q m`). Mathlib's `equivEven Q : CliffordAlgebra Q ≃ₐ even (Q' Q)` uses
`Q' Q = Q ⊕ (-x^2)` on `W × R` and `e0 = ι (0,1)` with `e0^2 = -1`. For `Q = -q`,
`Q' (-q) = -(q ⊕ x^2)` (`Q'_neg_eq`), so Mathlib's `even (Q' (-q))` is the paper's
`Clf(q + x_0^2)_+`, and `e0` is the paper's `e` (`e^2 = -1`, matching `v^2 = -q(v)` with
`q(e) = 1`).

Mathlib's `toEven` sends a vector `w` to `e0 * w` (left multiplication), while the paper's
statement uses `v_- e` (right multiplication); the two differ by the sign on odd parts
(referee finding S02-26; the paper's own proof uses the left version). We formalize the
paper's *statement*: `bottPhi q = equivEven (-q) ∘ (parity)`, which is `v_+ + v_- ↦ v_+ + v_- e`
(`bottPhi_apply`), and prove the identities `eqn:phi-involutions` for it.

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

open CliffordAlgebra CliffordAlgebra.EquivEven

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- The paper's form `q + x_0^2` on `W × R` (L2012). -/
abbrev bottForm : QuadraticForm R (W × R) := q.prod QuadraticMap.sq

/-- Mathlib's augmented form for `-q` is `-(q + x_0^2)`: so Mathlib's
`CliffordAlgebra (Q' (-q))` is the paper's `Clf(q + x_0^2)` (paper convention
`Clf Q = CliffordAlgebra (-Q)`). -/
theorem Q'_neg_eq : Q' (-q) = -(bottForm q) := by
  ext ⟨m, r⟩
  simp [QuadraticMap.prod_apply, QuadraticMap.sq_apply]
  ring

/-- The paper's big algebra `Clf(q + x_0^2)`, as Mathlib's `CliffordAlgebra (Q' (-q))`. -/
abbrev BigClf : Type _ := CliffordAlgebra (Q' (-q))

/-- The generator `e` of `Clf(q + x_0^2)` for the new variable `x_0`, `e^2 = -1`. -/
abbrev bottE : BigClf q := e0 (-q)

/-- The inclusion `Clf(q) ⊆ Clf(q + x_0^2)`, `e_i ↦ e_i` (L2013-2015). -/
abbrev bottIncl : Clf q →ₐ[R] BigClf q :=
  CliffordAlgebra.map (QuadraticMap.Isometry.inl (-q) (-QuadraticMap.sq))

theorem bottIncl_ι (w : W) : bottIncl q (clfι q w) = v (-q) w := by
  simp [bottIncl, clfι, v, map_apply_ι]

theorem bottE_sq : bottE q * bottE q = -1 := e0_mul_e0 (-q)

/-- The rules of L2023-2027: `z e = e z'` for `z ∈ Clf(q)`; in particular `e` commutes with
the even part and anticommutes with the odd part. -/
theorem bottE_mul_incl (x : Clf q) :
    bottE q * bottIncl q x = bottIncl q (parity q x) * bottE q := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι m =>
    rw [parity_ι, bottIncl_ι, bottIncl_ι, map_neg, neg_mul, neg_v_mul_e0]
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, parity_mul, map_mul]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add, add_mul]

theorem toEven_even {x : Clf q} (hx : x ∈ evenOdd (-q) 0) :
    (toEven (-q) x : BigClf q) = bottIncl q x := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, toEven_ι, toEven_ι, ih,
      map_mul, map_mul]
    rw [← mul_assoc, e0_mul_v_mul_e0, bottIncl_ι, bottIncl_ι]

theorem toEven_odd {x : Clf q} (hx : x ∈ evenOdd (-q) 1) :
    (toEven (-q) x : BigClf q) = bottE q * bottIncl q x := by
  induction x, hx using CliffordAlgebra.odd_induction with
  | ι v => rw [toEven_ι, bottIncl_ι]
  | add x y _ _ hx hy => rw [map_add, Subalgebra.coe_add, hx, hy, map_add, mul_add]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have h2 : (toEven (-q) (ι (-q) m₁ * ι (-q) m₂) : BigClf q) =
        bottIncl q (ι (-q) m₁ * ι (-q) m₂) :=
      toEven_even q (ι_mul_ι_mem_evenOdd_zero (-q) m₁ m₂)
    rw [map_mul, Subalgebra.coe_mul, h2, ih, ← mul_assoc, map_mul (bottIncl q) _ x,
      ← mul_assoc]
    congr 1
    have := bottE_mul_incl q (ι (-q) m₁ * ι (-q) m₂)
    rw [involute_eq_of_mem_even (ι_mul_ι_mem_evenOdd_zero (-q) m₁ m₂)] at this
    exact this.symm

/-- `lem:bott2`, `eqn:bott2` (L2039-2046): the First Bott periodicity isomorphism
`φ : Clf(q) ≃ Clf(q + x_0^2)_+`, defined as Mathlib's `CliffordAlgebra.equivEven (-q)`
composed with the parity involution (so that it matches the paper's right-`e` formula, see
the module docstring). The codomain `even (Q' (-q))` is the paper's `Clf(q + x_0^2)_+` by
`Q'_neg_eq`. Paper convention: `Clf q = CliffordAlgebra (-q)`. -/
def bottPhi : Clf q ≃ₐ[R] CliffordAlgebra.even (Q' (-q)) :=
  involuteEquiv.trans (equivEven (-q))

theorem bottPhi_coe (x : Clf q) :
    (bottPhi q x : BigClf q) = toEven (-q) (involute x) := rfl

/-- `lem:bott2`, `eqn:bott2` (L2042-2043): `φ(v_+ + v_-) = v_+ + v_- e` for `v_+` even and
`v_-` odd (the even/odd components are identified with their images in `Clf(q + x_0^2)`). -/
theorem bottPhi_apply {vp vm : Clf q} (hp : vp ∈ evenOdd (-q) 0) (hm : vm ∈ evenOdd (-q) 1) :
    (bottPhi q (vp + vm) : BigClf q) = bottIncl q vp + bottIncl q vm * bottE q := by
  rw [bottPhi_coe, map_add, involute_eq_of_mem_even hp, involute_eq_of_mem_odd hm,
    ← sub_eq_add_neg, map_sub, Subalgebra.coe_sub, toEven_even q hp, toEven_odd q hm,
    bottE_mul_incl, involute_eq_of_mem_odd hm, map_neg, neg_mul, sub_neg_eq_add]

/-- The Satake involution `x ↦ x^α = -e x e` (`eqn:satake-involutions`, L2031-2035), on
`Clf(q + x_0^2)`. -/
def satakeAlpha (y : BigClf q) : BigClf q := -(bottE q * y * bottE q)

/-- The Satake involution `x ↦ x^s = x^{*α}` (`eqn:satake-involutions`). -/
def satakeS (y : BigClf q) : BigClf q := satakeAlpha q (reverse y)

/-- `eqn:satake-involutions`: `x^{*α} = x^{α*}`. -/
theorem satakeS_eq (y : BigClf q) : satakeS q y = reverse (satakeAlpha q y) := by
  simp only [satakeS, satakeAlpha, map_neg, reverse.map_mul, reverse_e0, mul_assoc]

theorem satakeAlpha_toEven (y : Clf q) :
    satakeAlpha q (toEven (-q) y : BigClf q) = toEven (-q) (involute y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [satakeAlpha, AlgHom.commutes, Subalgebra.coe_algebraMap, ← Algebra.commutes,
      mul_assoc, bottE_sq, mul_neg, mul_one, neg_neg]
  | ι m =>
    simp only [satakeAlpha, toEven_ι, involute_ι, map_neg, Subalgebra.coe_neg]
    rw [← mul_assoc, bottE_sq, neg_one_mul, neg_mul, neg_neg]
    exact (neg_e0_mul_v (-q) m).symm
  | mul x y hx hy =>
    simp only [satakeAlpha, map_mul, Subalgebra.coe_mul] at hx hy ⊢
    rw [← hx, ← hy]
    have := bottE_sq q
    calc -(bottE q * (↑(toEven (-q) x) * ↑(toEven (-q) y)) * bottE q)
        = -(bottE q * ↑(toEven (-q) x) * (-(bottE q * bottE q)) * ↑(toEven (-q) y) * bottE q) := by
          rw [this, neg_neg, mul_one]; simp only [mul_assoc]
      _ = -(bottE q * ↑((toEven (-q)) x) * bottE q) * -(bottE q * ↑((toEven (-q)) y) * bottE q) := by
          noncomm_ring
  | add x y hx hy =>
    simp only [satakeAlpha, map_add, Subalgebra.coe_add] at hx hy ⊢
    rw [← hx, ← hy]; noncomm_ring

/-- `eqn:phi-involutions` (L2048-2050), the transpose parts:
`φ(v') = φ(v^*)^*`, `φ(v^*) = φ(v')^*` and `φ(v̄) = φ(v)^*`. These follow from Mathlib's
`CliffordAlgebra.coe_toEven_reverse_involute`. -/
theorem bottPhi_bar (x : Clf q) :
    (bottPhi q (bar q x) : BigClf q) = reverse (bottPhi q x : BigClf q) := by
  rw [bottPhi_coe, bottPhi_coe, ← coe_toEven_reverse_involute]
  congr 2
  simp only [bar_apply, involute_involute]

theorem bottPhi_parity (x : Clf q) :
    (bottPhi q (parity q x) : BigClf q) = reverse (bottPhi q (transpose q x) : BigClf q) := by
  rw [← bottPhi_bar, bar_transpose]

theorem bottPhi_transpose (x : Clf q) :
    (bottPhi q (transpose q x) : BigClf q) = reverse (bottPhi q (parity q x) : BigClf q) := by
  rw [← bottPhi_bar, bar_parity]

/-- `eqn:phi-involutions`: `φ(v') = φ(v)^α`. -/
theorem bottPhi_parity_alpha (x : Clf q) :
    (bottPhi q (parity q x) : BigClf q) = satakeAlpha q (bottPhi q x : BigClf q) := by
  rw [bottPhi_coe, bottPhi_coe, satakeAlpha_toEven]

/-- `eqn:phi-involutions`: `φ(v^*) = φ(v)^s`. -/
theorem bottPhi_transpose_s (x : Clf q) :
    (bottPhi q (transpose q x) : BigClf q) = satakeS q (bottPhi q x : BigClf q) := by
  rw [satakeS, ← bottPhi_bar, ← bottPhi_parity_alpha, parity_bar]

/-- `lem:bott2`, all of `eqn:phi-involutions` (L2048-2050):
`φ(v') = φ(v^*)^* = φ(v)^α`, `φ(v^*) = φ(v')^* = φ(v)^s`, `φ(v̄) = φ(v)^*`. -/
theorem phi_involutions (x : Clf q) :
    ((bottPhi q (parity q x) : BigClf q) = reverse (bottPhi q (transpose q x) : BigClf q) ∧
      (bottPhi q (parity q x) : BigClf q) = satakeAlpha q (bottPhi q x : BigClf q)) ∧
    ((bottPhi q (transpose q x) : BigClf q) = reverse (bottPhi q (parity q x) : BigClf q) ∧
      (bottPhi q (transpose q x) : BigClf q) = satakeS q (bottPhi q x : BigClf q)) ∧
    (bottPhi q (bar q x) : BigClf q) = reverse (bottPhi q x : BigClf q) :=
  ⟨⟨bottPhi_parity q x, bottPhi_parity_alpha q x⟩,
    ⟨bottPhi_transpose q x, bottPhi_transpose_s q x⟩, bottPhi_bar q x⟩

end CliffAuto.Clifford
