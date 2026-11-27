import CliffAuto.Domains.BubbleDomain
import CliffAuto.Domains.L4673

/-!
# `L4684-theorem`: `Φ : \overline{M_2(CC_n)}_herm^pos → ℋ^{n+1}` is an equivariant bijection

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
theorem at L4684-4697 (subsection `sec:action-hermitian`), with the Clifford adjoint
(L4649-4650), positive definite Hermitian matrices and homothety (L4653-4671), the quotient
`\overline{M_2(CC_n)}_herm^pos` (L4671), the action of the theorem at L4673, `def:gl2`
(L1826-1844) and `ℋ^{n+1}` (`eqn:clifford-uniformization`, L386). The paper's proof cites
`[Elstrodt1988, Prop. 3.4, 3.5]`; a self-contained proof is given here.

Main declarations: `L4684_theorem`; the map `phi` (`Φ`), the equivalence `phiEquiv`, the
action `instMulActionBar` on homothety classes, `phi_equivariant`, and the key identity
`act_hermX`: `g Φ^{-1}(x) g^† = |cx + d|² Φ^{-1}(g(x))`.

Reused: `act_hmat`, `smul_val`, `sl2Mat_mem`, `dagger` (`Domains/L4673.lean`),
`hermMat`, `normSq`, `nrd_eq_normSq` (`Domains/HermitianForm.lean`), `hermX`, `zpart`, `ht`,
`vec_injective` (`Domains/BubbleDomain.lean`), `magic_corollaries`,
`magic_corollaries_height`, `inv_of_nrd`, `vec_split`, `psi` (`Mobius/MagicCor.lean`,
`Mobius/Inverses.lean`).

## Conventions

* `CC_n = C p = Clf (Q p)` with `n = p + 1` and `Q p` definitionally `sumSq (Fin p)`, as in
  `Domains/BubbleDomain.lean`; `|w|² = normSq w`, `w̄ = bar`.
* `M_2(CC_n)_herm^pos` is `PosDefHerm (Fin p)` of `Domains/L4673.lean`: matrices
  `(a b; \bar b c)` with `a, c ∈ ℝ`, `b ∈ V_n`, `a, c > 0`, `ac - |b|² > 0`. Homothety is the
  setoid `homothety` (`A = kB`, `k > 0`) and `\overline{M_2(CC_n)}_herm^pos` is its quotient
  `PosDefHermBar p`.
* `SL_2(CC_n)` is `glgSL2Subgroup (sumSq (Fin p))` (`def:gl2` with `Δ = 1`), acting on classes
  by `g · [A] = [g A g^†]` (`instMulActionBar`, well defined by the theorem at L4673).
* `ℋ^{n+1} = {x ∈ V_{n+1} : x_n > 0}` is `Hyp p = {x : E (p + 1) // 0 < ht x}`; `x` is the
  coordinate vector of `vec (p + 1) x ∈ V_{n+1} ⊂ C_{n+1}`, and `x = z + i_n ζ` with
  `z = zpart x ∈ V_n`, `ζ = ht x` (`vec_split`).
* `g ∈ SL_2(CC_n)` acts on `ℋ^{n+1}` by the Möbius map `g(x) = (ax + b)(cx + d)^{-1}` computed in
  `C_{n+1}` (`gmap ((sl2Mat g).map (incl p 1))`, as in `Domains/BubbleDomain.lean`).
* `b/c` is `c⁻¹ • b` (`c` is real).

## Divergences

* "`SL_2(CC_n)`-equivariant" is stated as `vec (Φ(g · [A])) = g(Φ([A]))` for all `g`, `[A]`:
  the Möbius image of the point `Φ([A])` is the point `Φ(g · [A])` of `ℋ^{n+1}` (in particular it
  lies in `ℋ^{n+1}`). That the Möbius maps form a group action on `ℋ^{n+1}` is not restated.
* "The inverse is given by `(c(ζ² + |z|²), cz; c\bar z, c)` for some choice of `c > 0`" is read
  as: for every `c > 0` this matrix lies in `M_2(CC_n)_herm^pos` and its class is `Φ^{-1}(x)`.
* Proof route: instead of citing `[Elstrodt1988]`, the key identity
  `g Φ^{-1}(x) g^† = |cx + d|² Φ^{-1}(g(x))` (representatives `c = 1`) is proved directly. Its
  entries are the `C_n`-parts of `u_i \bar u_j`, `u_i = g_{i0} x + g_{i1}` (`entry_eq`, read off
  through `psi : C_{n+1} → M₂(C_n)`); `g(x) = |cx + d|^{-2} u_0 \bar u_1`, the height
  `g(x)_n = x_n / |cx + d|²` is `cor:magic-corollaries` (4), and the top left entry comes from
  preservation of `det` (`act_hmat`). Then `Φ^{-1}` is a two-sided inverse of `Φ` by direct
  computation.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673

noncomputable section

namespace CliffAuto.Domains.L4684

variable {p : ℕ}

/-- The `C_n`-part of `u \bar w` for `u = aX + b`, `w = cX + d`, `X ∈ V_{n+1}`, read through
`psi : C_{n+1} → M₂(C_n)`. -/
theorem psi_entry (a b c d : C p) (y : E (p + 1)) :
    psi p ((step p a * vec (p + 1) y + step p b) *
      bar (Q (p + 1)) (step p c * vec (p + 1) y + step p d)) 0 0 =
      a * zpart y * bar (Q p) (zpart y) * bar (Q p) c + a * zpart y * bar (Q p) d +
        b * bar (Q p) (zpart y) * bar (Q p) c + b * bar (Q p) d +
        (ht y ^ 2) • (a * bar (Q p) c) := by
  rw [vec_split]
  set X := vec p (y.1, Fin.init y.2) with hX
  set t := y.2 (Fin.last p)
  have hb : bar (Q (p + 1)) (step p c * (step p X + t • e p) + step p d) =
      (step p (bar (Q p) X) - t • e p) * step p (bar (Q p) c) + step p (bar (Q p) d) := by
    rw [map_add, bar_mul, map_add, map_smul, bar_e, ← step_bar, ← step_bar, ← step_bar, smul_neg,
      sub_eq_add_neg]
  rw [hb]
  simp only [map_mul, map_add, map_sub, map_smul, psi_step, CliffAuto.Mobius.AffineMoebius.psi_e]
  simp [Matrix.mul_apply, Fin.sum_univ_two, zpart, ht, ← hX]
  rw [smul_smul]
  noncomm_ring

/-- `psi (vec y) 0 0 = z`, the `V_n`-part of `y`. -/
theorem psi_vec_zero (y : E (p + 1)) : psi p (vec (p + 1) y) 0 0 = zpart y := by
  rw [vec_split]
  simp [psi_step, CliffAuto.Mobius.AffineMoebius.psi_e, zpart]


/-- `u_i = g_{i0} x + g_{i1}`, computed in `C_{n+1}`. -/
def uRow (g : Matrix (Fin 2) (Fin 2) (C p)) (i : Fin 2) (x : E (p + 1)) : C (p + 1) :=
  step p (g i 0) * vec (p + 1) x + step p (g i 1)

/-- The entries of `g Φ^{-1}(x) g^†` are the `C_n`-parts of `u_i \bar u_j`. -/
theorem entry_eq (g : Matrix (Fin 2) (Fin 2) (C p)) (x : E (p + 1)) (i j : Fin 2) :
    (g * hermX x * dagger (Q p) g) i j =
      psi p (uRow g i x * bar (Q (p + 1)) (uRow g j x)) 0 0 := by
  rw [uRow, uRow, psi_entry]
  have hzz : zpart x * bar (Q p) (zpart x) = algebraMap ℝ (C p) (normSq (ι := Fin p) (zpart x)) :=
    nrd_eq_normSq (ι := Fin p) (isScalar_nrd_of_mem_Vec (ι := Fin p) (zpart_mem x))
  have hH : hermX x = !![(ht x ^ 2 + normSq (ι := Fin p) (zpart x)) • (1 : C p), zpart x;
      bar (Q p) (zpart x), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermX, hermMat, Algebra.algebraMap_eq_smul_one] <;> rfl
  have hzz' : ∀ m : C p, zpart x * (bar (Q p) (zpart x) * m) =
      normSq (ι := Fin p) (zpart x) • m := by
    intro m; rw [← mul_assoc, hzz, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hH]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dagger, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    add_smul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hzz', one_mul]
  abel


theorem smul_hmat {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    (q : QuadraticForm R W) (k a : R) (b : Clf q) (c : R) :
    hmat q (k * a) (k • b) (k * c) = k • hmat q a b c := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hmat, Algebra.smul_def, map_mul]
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

theorem psi_algebraMap_zero (r : ℝ) :
    psi p (algebraMap ℝ (C (p + 1)) r) 0 0 = algebraMap ℝ (C p) r := by
  rw [AlgHom.commutes]; rfl

/-- **Key identity.** For `g ∈ SL_2(C_n)` and `x ∈ ℋ^{n+1}`, `g(x) ∈ ℋ^{n+1}` and
`g Φ^{-1}(x) g^† = |cx + d|² Φ^{-1}(g(x))` (with the representatives `c = 1`). -/
theorem act_hermX {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgSL2 (Q p)) (x : E (p + 1))
    (hx : 0 < ht x) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧ 0 < ht y ∧
      ∃ k : ℝ, 0 < k ∧ g * hermX x * dagger (Q p) g = k • hermX y := by
  have hG := hg.1
  have hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) 1 := by rw [hg.2, map_one]
  have hw := CliffAuto.Mobius.Isometries.isUnit_of_height hG x hx.ne'
  obtain ⟨-, -, -, -, ρ, hρ, hn, -⟩ := magic_corollaries hG hΔ 1 x hw
  obtain ⟨y, hy, hyn, -⟩ := magic_corollaries_height hG hΔ x hw hρ hn
  have hr : 0 < ρ ^ 2 := by positivity
  obtain ⟨-, -, hinv⟩ := inv_of_nrd hw hn
  have huw : uRow g 0 x * bar (Q (p + 1)) (uRow g 1 x) = (ρ ^ 2) • vec (p + 1) y := by
    have h1 : vec (p + 1) y = uRow g 0 x * Ring.inverse (uRow g 1 x) := hy
    have hinv' : Ring.inverse (uRow g 1 x) = (ρ ^ 2)⁻¹ • bar (Q (p + 1)) (uRow g 1 x) := hinv
    rw [h1, hinv', mul_smul_comm, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hww : uRow g 1 x * bar (Q (p + 1)) (uRow g 1 x) = algebraMap ℝ _ (ρ ^ 2) := hn
  obtain ⟨v, s, P, hP, he, hdet⟩ :=
    act_hmat (Q p) hg (ht x ^ 2 + normSq (ι := Fin p) (zpart x)) 1 (zpart_mem x)
  have hXe : hermX x = hmat (Q p) (ht x ^ 2 + normSq (ι := Fin p) (zpart x)) (zpart x) 1 := rfl
  have e11 := entry_eq g x 1 1
  have e01 := entry_eq g x 0 1
  rw [hww, psi_algebraMap_zero, hXe, he] at e11
  rw [huw, map_smul, Matrix.smul_apply, psi_vec_zero, hXe, he] at e01
  have hs : s = ρ ^ 2 := algebraMap_inj' (ι := Fin p) e11
  have hPe : P = (ρ ^ 2) • zpart y := e01
  have hzz : zpart x * bar (Q p) (zpart x) =
      algebraMap ℝ (C p) (normSq (ι := Fin p) (zpart x)) :=
    nrd_eq_normSq (ι := Fin p) (isScalar_nrd_of_mem_Vec (ι := Fin p) (zpart_mem x))
  have hPP : P * bar (Q p) P = algebraMap ℝ (C p) (normSq (ι := Fin p) P) :=
    nrd_eq_normSq (ι := Fin p) (isScalar_nrd_of_mem_Vec (ι := Fin p) hP)
  rw [hPP, hzz, ← map_sub, ← map_sub] at hdet
  have hdet' := algebraMap_inj' (ι := Fin p) hdet
  have hn2 : normSq (ι := Fin p) P = (ρ ^ 2) ^ 2 * normSq (ι := Fin p) (zpart y) := by
    rw [hPe]; exact normSq_smul (ι := Fin p) _ _
  rw [hn2, hs] at hdet'
  have hyn' : ht y = (ρ ^ 2)⁻¹ * ht x := by simp only [ht]; rw [hyn]; ring
  have hv : v = ρ ^ 2 * (ht y ^ 2 + normSq (ι := Fin p) (zpart y)) := by
    rw [hyn']
    field_simp
    nlinarith [hdet']
  refine ⟨y, hy, by rw [hyn']; positivity, ρ ^ 2, hr, ?_⟩
  have hYe : hermX y = hmat (Q p) (ht y ^ 2 + normSq (ι := Fin p) (zpart y)) (zpart y) 1 := rfl
  rw [hXe, he, hYe, ← smul_hmat, hv, hs, hPe, mul_one]


/-! ### Points `z + i_n ζ` of `V_{n+1}` -/

open Classical in
/-- Coordinates of `z ∈ V_n` (`0` off `V_n`). -/
def vcoord (z : C p) : E p :=
  if h : z ∈ Vec (Q p) then Classical.choose (CliffAuto.Mobius.GMtoGL2.vec_of_mem h) else 0

theorem vec_vcoord {z : C p} (h : z ∈ Vec (Q p)) : vec p (vcoord z) = z := by
  simp only [vcoord, h, dite_true]
  exact Classical.choose_spec (CliffAuto.Mobius.GMtoGL2.vec_of_mem h)

/-- The point `z + i_n ζ ∈ V_{n+1}` for `z ∈ V_n`, `ζ ∈ ℝ`. -/
def mkPt (z : C p) (ζ : ℝ) : E (p + 1) := ((vcoord z).1, Fin.snoc (α := fun _ => ℝ) (vcoord z).2 ζ)

theorem zpart_mkPt {z : C p} (h : z ∈ Vec (Q p)) (ζ : ℝ) : zpart (mkPt z ζ) = z := by
  simp only [zpart, mkPt, Fin.init_snoc]
  exact vec_vcoord h

theorem ht_mkPt (z : C p) (ζ : ℝ) : ht (mkPt z ζ) = ζ := by
  simp [ht, mkPt]

theorem mkPt_zpart_ht (x : E (p + 1)) : mkPt (zpart x) (ht x) = x := by
  have h : vcoord (zpart x) = (x.1, Fin.init x.2) := vec_injective p (vec_vcoord (zpart_mem x))
  simp only [mkPt, h, ht, Fin.snoc_init_self]

theorem eq_of_zpart_ht {x y : E (p + 1)} (h1 : zpart x = zpart y) (h2 : ht x = ht y) : x = y := by
  rw [← mkPt_zpart_ht x, h1, h2, mkPt_zpart_ht]

/-! ### `ℋ^{n+1}` and homothety classes -/

variable (p) in
/-- `ℋ^{n+1} = {x = z + i_n ζ ∈ V_{n+1} : ζ > 0}` (`eqn:clifford-uniformization`). -/
abbrev Hyp := {x : E (p + 1) // 0 < ht x}

variable (p) in
/-- Homothety of positive definite Hermitian matrices: `A ~ B` iff `A = kB`, `k > 0`. -/
def homothety : Setoid (PosDefHerm (Fin p)) where
  r A B := ∃ k : ℝ, 0 < k ∧ A.1 = k • B.1
  iseqv :=
    { refl := fun A => ⟨1, one_pos, (one_smul _ _).symm⟩
      symm := fun {A B} ⟨k, hk, h⟩ =>
        ⟨k⁻¹, inv_pos.2 hk, by rw [h, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]⟩
      trans := fun {A B C} ⟨k, hk, h⟩ ⟨l, hl, h'⟩ =>
        ⟨k * l, mul_pos hk hl, by rw [h, h', smul_smul]⟩ }

variable (p) in
/-- `\overline{M_2(CC_n)}_herm^pos = M_2(CC_n)_herm^pos / ℝ_{>0}^×`. -/
abbrev PosDefHermBar := Quotient (homothety p)

/-- The action of `SL_2(CC_n)` on homothety classes, induced by `g · A = g A g^†`
(well defined by the theorem at L4673). -/
instance instMulActionBar : MulAction (glgSL2Subgroup (sumSq (Fin p))) (PosDefHermBar p) where
  smul g := Quotient.map (g • ·) (fun A B ⟨k, hk, h⟩ =>
    ⟨k, hk, by rw [smul_val, smul_val, h, Matrix.mul_smul, Matrix.smul_mul]⟩)
  one_smul := Quotient.ind fun A => congrArg (Quotient.mk _) (one_smul _ A)
  mul_smul g h := Quotient.ind fun A => congrArg (Quotient.mk _) (mul_smul g h A)

theorem smul_mk (g : glgSL2Subgroup (sumSq (Fin p))) (A : PosDefHerm (Fin p)) :
    g • (Quotient.mk (homothety p) A) = Quotient.mk (homothety p) (g • A) := rfl

/-! ### The map `Φ` -/

/-- The entries `a, c ∈ ℝ`, `b ∈ V_n` of `A = (a b; \bar b c)`. -/
def aOf (A : PosDefHerm (Fin p)) : ℝ := re (ι := Fin p) (A.1 0 0)
def cOf (A : PosDefHerm (Fin p)) : ℝ := re (ι := Fin p) (A.1 1 1)
def bOf (A : PosDefHerm (Fin p)) : C p := A.1 0 1

theorem data_of_eq {A : PosDefHerm (Fin p)} {a c : ℝ} {b : C p}
    (h : A.1 = hermMat (ι := Fin p) a b c) : aOf A = a ∧ cOf A = c ∧ bOf A = b := by
  refine ⟨re_eq_of_eq (ι := Fin p) ?_, re_eq_of_eq (ι := Fin p) ?_, ?_⟩ <;>
    simp [bOf, h, hermMat]

theorem pd_data (A : PosDefHerm (Fin p)) :
    bOf A ∈ Vec (Q p) ∧ 0 < aOf A ∧ 0 < cOf A ∧
      0 < aOf A * cOf A - normSq (ι := Fin p) (bOf A) ∧
      A.1 = hermMat (ι := Fin p) (aOf A) (bOf A) (cOf A) := by
  obtain ⟨a, c, b, hb, he, ha, hc, hd⟩ := A.2
  obtain ⟨h1, h2, h3⟩ := data_of_eq he
  rw [h1, h2, h3]
  exact ⟨hb, ha, hc, hd, he⟩

/-- `Φ(A) = b/c + i_n √(ac - |b|²)/c` on representatives. -/
def phiPt (A : PosDefHerm (Fin p)) : E (p + 1) :=
  mkPt ((cOf A)⁻¹ • bOf A) (Real.sqrt (aOf A * cOf A - normSq (ι := Fin p) (bOf A)) / cOf A)

theorem zpart_phiPt (A : PosDefHerm (Fin p)) : zpart (phiPt A) = (cOf A)⁻¹ • bOf A :=
  zpart_mkPt ((Vec (Q p)).smul_mem _ (pd_data A).1) _

theorem ht_phiPt (A : PosDefHerm (Fin p)) :
    ht (phiPt A) = Real.sqrt (aOf A * cOf A - normSq (ι := Fin p) (bOf A)) / cOf A :=
  ht_mkPt _ _

theorem ht_phiPt_pos (A : PosDefHerm (Fin p)) : 0 < ht (phiPt A) := by
  obtain ⟨-, -, hc, hd, -⟩ := pd_data A
  rw [ht_phiPt]; exact div_pos (Real.sqrt_pos.2 hd) hc

theorem phiPt_wd {A B : PosDefHerm (Fin p)} (h : (homothety p).r A B) : phiPt A = phiPt B := by
  obtain ⟨k, hk, hAB⟩ := h
  obtain ⟨-, -, hc, hd, hB⟩ := pd_data B
  have hA : A.1 = hermMat (ι := Fin p) (k * aOf B) (k • bOf B) (k * cOf B) := by
    rw [hAB, hB]; exact (smul_hmat (Q p) k _ _ _).symm
  obtain ⟨ea, ec, eb⟩ := data_of_eq hA
  apply eq_of_zpart_ht
  · rw [zpart_phiPt, zpart_phiPt, ec, eb, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hk.ne', mul_one]
  · have hn : normSq (ι := Fin p) (k • bOf B) = k ^ 2 * normSq (ι := Fin p) (bOf B) :=
      normSq_smul (ι := Fin p) _ _
    rw [ht_phiPt, ht_phiPt, ea, ec, eb, hn]
    have : k * aOf B * (k * cOf B) - k ^ 2 * normSq (ι := Fin p) (bOf B) =
        k ^ 2 * (aOf B * cOf B - normSq (ι := Fin p) (bOf B)) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, mul_div_mul_left _ _ hk.ne']

/-- `Φ : \overline{M_2(CC_n)}_herm^pos → ℋ^{n+1}` (L4686-4690). -/
def phi : PosDefHermBar p → Hyp p :=
  Quotient.lift (fun A => ⟨phiPt A, ht_phiPt_pos A⟩) fun _ _ h => Subtype.ext (phiPt_wd h)

theorem phi_mk (A : PosDefHerm (Fin p)) : (phi (Quotient.mk _ A)).1 = phiPt A := rfl

theorem isPosDefHerm_hermX {x : E (p + 1)} (hx : 0 < ht x) : IsPosDefHerm (hermX x) :=
  ⟨_, 1, zpart x, zpart_mem x, rfl,
    add_pos_of_pos_of_nonneg (pow_pos hx 2) (normSq_nonneg (ι := Fin p) _), one_pos, by
    rw [mul_one, add_sub_cancel_right]; exact pow_pos hx 2⟩

/-- `Φ^{-1}(x)` on representatives, with `c = 1`. -/
def psiPt (x : Hyp p) : PosDefHerm (Fin p) := ⟨hermX x.1, isPosDefHerm_hermX x.2⟩

theorem phi_psiPt (x : Hyp p) : phi (Quotient.mk _ (psiPt x)) = x := by
  apply Subtype.ext
  obtain ⟨ea, ec, eb⟩ := data_of_eq (A := psiPt x) rfl
  apply eq_of_zpart_ht
  · rw [phi_mk, zpart_phiPt, ec, eb, inv_one, one_smul]
  · rw [phi_mk, ht_phiPt, ea, ec, eb, mul_one, add_sub_cancel_right, div_one,
      Real.sqrt_sq x.2.le]

theorem psiPt_phi (A : PosDefHerm (Fin p)) :
    Quotient.mk (homothety p) (psiPt (phi (Quotient.mk _ A))) = Quotient.mk _ A := by
  apply Quotient.sound
  obtain ⟨hb, -, hc, hd, hA⟩ := pd_data A
  refine ⟨(cOf A)⁻¹, inv_pos.2 hc, ?_⟩
  change hermX (phiPt A) = _
  have hX : hermX (phiPt A) = hmat (Q p) (ht (phiPt A) ^ 2 + normSq (ι := Fin p) (zpart (phiPt A)))
      (zpart (phiPt A)) 1 := rfl
  have hA' : A.1 = hmat (Q p) (aOf A) (bOf A) (cOf A) := hA
  have hz : zpart (phiPt A) = (cOf A)⁻¹ • bOf A := zpart_phiPt A
  have hn : normSq (ι := Fin p) (zpart (phiPt A)) =
      (cOf A)⁻¹ ^ 2 * normSq (ι := Fin p) (bOf A) := by
    rw [hz]; exact normSq_smul (ι := Fin p) _ _
  have hh : ht (phiPt A) ^ 2 = (aOf A * cOf A - normSq (ι := Fin p) (bOf A)) / cOf A ^ 2 := by
    rw [ht_phiPt, div_pow, Real.sq_sqrt hd.le]
  have hreal : ht (phiPt A) ^ 2 + normSq (ι := Fin p) (zpart (phiPt A)) = (cOf A)⁻¹ * aOf A := by
    rw [hn, hh]; field_simp; ring
  rw [hX]
  refine (?_ : _ = hmat (Q p) ((cOf A)⁻¹ * aOf A) ((cOf A)⁻¹ • bOf A) ((cOf A)⁻¹ * cOf A)).trans
    ((smul_hmat (Q p) _ _ _ _).trans (congrArg ((cOf A)⁻¹ • ·) hA'.symm))
  rw [inv_mul_cancel₀ hc.ne']
  congr 1

/-- `Φ` as an equivalence, with inverse `x ↦ [Φ^{-1}(x)]`. -/
def phiEquiv : PosDefHermBar p ≃ Hyp p where
  toFun := phi
  invFun x := Quotient.mk _ (psiPt x)
  left_inv := Quotient.ind psiPt_phi
  right_inv := phi_psiPt

theorem phi_equivariant (g : glgSL2Subgroup (sumSq (Fin p))) (A : PosDefHermBar p) :
    vec (p + 1) (phi (g • A)).1 = gmap ((sl2Mat g).map (incl p 1)) (phi A).1 := by
  set x := phi A
  have hA : A = Quotient.mk _ (psiPt x) := (phiEquiv.left_inv A).symm
  obtain ⟨y, hy, hyp, k, hk, hgk⟩ := act_hermX (sl2Mat_mem g) x.1 x.2
  have hgA : g • A = Quotient.mk _ (psiPt ⟨y, hyp⟩) := by
    rw [hA, smul_mk]
    exact Quotient.sound ⟨k, hk, by rw [smul_val]; exact hgk⟩
  rw [hgA, phi_psiPt]
  exact hy


/-- The theorem at L4684-4697 of the target (unlabelled, `sec:action-hermitian`).

"The map `Φ : \overline{M_2(CC_n)}_herm^pos → ℋ^{n+1}` given by
`(a b; \bar b c) ↦ b/c + i_n √(ac - |b|²)/c` is an `SL_2(CC_n)`-equivariant bijection. The
inverse is given by `Φ^{-1}(z + i_n ζ) = (c(ζ² + |z|²), cz; c\bar z, c)` for some choice of
`c > 0`. Here we are writing `x ∈ ℋ^{n+1}` as `x = z + i_n ζ` where `ζ ∈ ℝ_{>0}` and `z ∈ V_n`."

Conjuncts: (1) `Φ` is bijective; (2) the formula for `Φ`, as the coordinates `z = b/c`,
`ζ = √(ac - |b|²)/c` of `Φ([A])`; (3) equivariance for the Möbius action on `ℋ^{n+1}`;
(4) the inverse formula, for every `c > 0` (see the module docstring for conventions and
divergences). -/
theorem L4684_theorem :
    Function.Bijective (phi (p := p)) ∧
    (∀ (a c : ℝ) (b : C p) (h : IsPosDefHerm (hermMat (ι := Fin p) a b c)),
      zpart (phi (Quotient.mk _ ⟨_, h⟩)).1 = c⁻¹ • b ∧
      ht (phi (Quotient.mk _ ⟨_, h⟩)).1 = Real.sqrt (a * c - normSq (ι := Fin p) b) / c) ∧
    (∀ (g : glgSL2Subgroup (sumSq (Fin p))) (A : PosDefHermBar p),
      vec (p + 1) (phi (g • A)).1 = gmap ((sl2Mat g).map (incl p 1)) (phi A).1) ∧
    (∀ (x : Hyp p) (c : ℝ), 0 < c →
      ∃ h : IsPosDefHerm (hermMat (ι := Fin p) (c * (ht x.1 ^ 2 + normSq (ι := Fin p) (zpart x.1)))
          (c • zpart x.1) c),
        phiEquiv.symm x = Quotient.mk _ ⟨_, h⟩) := by
  refine ⟨phiEquiv.bijective, fun a c b h => ?_, phi_equivariant, fun x c hc => ?_⟩
  · obtain ⟨ea, ec, eb⟩ := data_of_eq (A := ⟨_, h⟩) rfl
    rw [phi_mk, zpart_phiPt, ht_phiPt, ea, ec, eb]
    exact ⟨rfl, rfl⟩
  · set a0 := ht x.1 ^ 2 + normSq (ι := Fin p) (zpart x.1)
    have hn : normSq (ι := Fin p) (c • zpart x.1) = c ^ 2 * normSq (ι := Fin p) (zpart x.1) :=
      normSq_smul (ι := Fin p) _ _
    have hpd : IsPosDefHerm (hermMat (ι := Fin p) (c * a0) (c • zpart x.1) c) := by
      refine ⟨c * a0, c, c • zpart x.1, (Vec (Q p)).smul_mem _ (zpart_mem x.1), rfl,
        mul_pos hc (add_pos_of_pos_of_nonneg (pow_pos x.2 2) (normSq_nonneg (ι := Fin p) _)), hc, ?_⟩
      rw [hn]
      have : c * a0 * c - c ^ 2 * normSq (ι := Fin p) (zpart x.1) = c ^ 2 * ht x.1 ^ 2 := by
        simp only [a0]; ring
      rw [this]; exact mul_pos (pow_pos hc 2) (pow_pos x.2 2)
    refine ⟨hpd, ?_⟩
    have heq : hermMat (ι := Fin p) (c * a0) (c • zpart x.1) c = c • hermX x.1 := by
      have := smul_hmat (Q p) c a0 (zpart x.1) 1
      rw [mul_one] at this
      exact this
    exact Quotient.sound ((homothety p).iseqv.symm ⟨c, hc, heq⟩)

end CliffAuto.Domains.L4684
