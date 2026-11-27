import CliffAuto.Clifford.Basic

/-!
# Section 2 of `cliff-revised.tex`: the conjugation lemma, the Clifford monoid

* `lem:conjugations` (L1251-1289), items (1)-(8), with the edits of referee finding
  S02-22: `conjugations_1` ... `conjugations_8`, `conjugations_8_converse`;
* `defn:CliffordGroup` (L1290-1311): `cliffordMonoid`, `cliffordGroup`, `unitGroup`;
* `lem:int-domain-module` (L1641-1653): `int_domain_module`;
* `lem:useful` (L1416-1425), with the proof of S02-23 (see the divergence in its
  docstring): `useful_lemma`.

Sign convention: the paper's `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)` (paper:
`v^2 = -q(v)`; Mathlib: `ι m ^ 2 = +Q m`); see `CliffAuto.Clifford.Basic`. The statements of
this file do not depend on the sign, but they are stated for `Clf q = CliffordAlgebra (-q)`.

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

/-! ### Auxiliary facts -/

/-- In an algebra that is finitely generated as an `R`-module, a right inverse is a
two-sided inverse (Vasconcelos / Orzech property). This is the "module-finiteness" input
that referee finding S02-14 says `lem:conjugations` (1)-(2) need. -/
theorem mul_eq_one_symm_of_finite {A : Type*} [Ring A] [Algebra R A] [Module.Finite R A]
    {a b : A} (h : a * b = 1) : b * a = 1 := by
  let L : A →ₗ[R] A := LinearMap.mulLeft R a
  have hs : Function.Surjective L := fun y => ⟨b * y, by simp [L, ← mul_assoc, h]⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism L hs
  apply hi
  simp [L, ← mul_assoc, h]

theorem smul_conj_iff (P : Submodule R (Clf q)) (a t : Clf q) (c : Rˣ) :
    (∀ w ∈ P, a * w * t ∈ P) ↔ (∀ w ∈ P, a * w * ((c : R) • t) ∈ P) := by
  constructor
  · intro h w hw
    rw [mul_smul_comm]
    exact P.smul_mem _ (h w hw)
  · intro h w hw
    have := P.smul_mem (↑c⁻¹ : R) (h w hw)
    rwa [mul_smul_comm, smul_smul, Units.inv_mul, one_smul] at this

/-! ### `lem:conjugations` -/

/-- `lem:conjugations` (1), the computation of its proof (L1271-1273): if `nrd(a) = u ∈ R^×`
then `ā u⁻¹` is a right inverse of `a`. (Paper convention: `Clf q = CliffordAlgebra (-q)`.) -/
theorem conjugations_1_right {a : Clf q} {u : Rˣ} (h : nrd q a = algebraMap R (Clf q) u) :
    a * ((↑u⁻¹ : R) • bar q a) = 1 := by
  rw [mul_smul_comm]
  change (↑u⁻¹ : R) • nrd q a = 1
  rw [h, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

/-- `lem:conjugations` (2), the computation of its proof: if `ns(a) = u ∈ R^×` then
`a^* u⁻¹` is a right inverse of `a`. -/
theorem conjugations_2_right {a : Clf q} {u : Rˣ} (h : ns q a = algebraMap R (Clf q) u) :
    a * ((↑u⁻¹ : R) • transpose q a) = 1 := by
  rw [mul_smul_comm]
  change (↑u⁻¹ : R) • ns q a = 1
  rw [h, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

/-- `lem:conjugations` (1) (L1256): if `nrd(a) ∈ R^×` then `a` is invertible and
`a⁻¹ = ā u` for some `u ∈ R^×`.

DIVERGENCE: added hypothesis `[Module.Finite R (Clf q)]` (true when `W` is finitely
generated). The paper's proof only produces a right inverse; two-sidedness needs module
finiteness (referee finding S02-14 / S02-22(f)). -/
theorem conjugations_1 [Module.Finite R (Clf q)] {a : Clf q} (h : IsScalarUnit q (nrd q a)) :
    ∃ (ha : IsUnit a) (u : Rˣ), (↑ha.unit⁻¹ : Clf q) = (u : R) • bar q a := by
  obtain ⟨u, hu⟩ := h
  have hr := conjugations_1_right q hu
  have hl := mul_eq_one_symm_of_finite (R := R) hr
  have ha : IsUnit a := ⟨⟨a, _, hr, hl⟩, rfl⟩
  exact ⟨ha, u⁻¹, Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hr)⟩

/-- `lem:conjugations` (2) (L1257): if `ns(a) ∈ R^×` then `a` is invertible and
`a⁻¹ = a^* u` for some `u ∈ R^×`.

DIVERGENCE: added hypothesis `[Module.Finite R (Clf q)]`, as for `conjugations_1`
(S02-14 / S02-22(f)). -/
theorem conjugations_2 [Module.Finite R (Clf q)] {a : Clf q} (h : IsScalarUnit q (ns q a)) :
    ∃ (ha : IsUnit a) (u : Rˣ), (↑ha.unit⁻¹ : Clf q) = (u : R) • transpose q a := by
  obtain ⟨u, hu⟩ := h
  have hr := conjugations_2_right q hu
  have hl := mul_eq_one_symm_of_finite (R := R) hr
  have ha : IsUnit a := ⟨⟨a, _, hr, hl⟩, rfl⟩
  exact ⟨ha, u⁻¹, Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hr)⟩

theorem inv_eq_of_ns {a : Clf q} (ha : IsUnit a) {u : Rˣ}
    (h : ns q a = algebraMap R (Clf q) u) :
    (↑ha.unit⁻¹ : Clf q) = (↑u⁻¹ : R) • transpose q a :=
  Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact conjugations_2_right q h)

theorem inv_eq_of_nrd {a : Clf q} (ha : IsUnit a) {u : Rˣ}
    (h : nrd q a = algebraMap R (Clf q) u) :
    (↑ha.unit⁻¹ : Clf q) = (↑u⁻¹ : R) • bar q a :=
  Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact conjugations_1_right q h)

/-- `lem:conjugations` (3) (L1258-1261): if `ns(a) ∈ R^×` then
`a W a^* ⊆ W ⟺ a W a⁻¹ ⊆ W` and `a Vec a^* ⊆ Vec ⟺ a Vec a⁻¹ ⊆ Vec`.

DIVERGENCE: the hypothesis `IsUnit a` is explicit, since `a⁻¹` must exist (S02-14; with
`[Module.Finite R (Clf q)]` it follows from `conjugations_2`). -/
theorem conjugations_3 {a : Clf q} (ha : IsUnit a) (h : IsScalarUnit q (ns q a)) :
    ((∀ w ∈ ImVec q, a * w * transpose q a ∈ ImVec q) ↔
        (∀ w ∈ ImVec q, a * w * ↑ha.unit⁻¹ ∈ ImVec q)) ∧
      ((∀ x ∈ Vec q, a * x * transpose q a ∈ Vec q) ↔
        (∀ x ∈ Vec q, a * x * ↑ha.unit⁻¹ ∈ Vec q)) := by
  obtain ⟨u, hu⟩ := h
  rw [inv_eq_of_ns q ha hu]
  exact ⟨smul_conj_iff q _ _ _ u⁻¹, smul_conj_iff q _ _ _ u⁻¹⟩

/-- `lem:conjugations` (4) (L1262-1265): if `nrd(a) ∈ R^×` then
`a W ā ⊆ W ⟺ a W a⁻¹ ⊆ W` and `a Vec ā ⊆ Vec ⟺ a Vec a⁻¹ ⊆ Vec`.

DIVERGENCE: the hypothesis `IsUnit a` is explicit (as in `conjugations_3`). -/
theorem conjugations_4 {a : Clf q} (ha : IsUnit a) (h : IsScalarUnit q (nrd q a)) :
    ((∀ w ∈ ImVec q, a * w * bar q a ∈ ImVec q) ↔
        (∀ w ∈ ImVec q, a * w * ↑ha.unit⁻¹ ∈ ImVec q)) ∧
      ((∀ x ∈ Vec q, a * x * bar q a ∈ Vec q) ↔
        (∀ x ∈ Vec q, a * x * ↑ha.unit⁻¹ ∈ Vec q)) := by
  obtain ⟨u, hu⟩ := h
  rw [inv_eq_of_nrd q ha hu]
  exact ⟨smul_conj_iff q _ _ _ u⁻¹, smul_conj_iff q _ _ _ u⁻¹⟩

/-- `lem:conjugations` (5), first claim (L1266): on the even part, `ā = a^*`, so
`nrd(a) = ns(a)`. -/
theorem conjugations_5_bar {a : Clf q} (ha : a ∈ evenOdd (-q) 0) : bar q a = transpose q a := by
  rw [bar_apply, ← reverse_involute, involute_eq_of_mem_even ha]

theorem conjugations_5_norm {a : Clf q} (ha : a ∈ evenOdd (-q) 0) : nrd q a = ns q a := by
  rw [nrd, ns, conjugations_5_bar q ha]

/-- `lem:conjugations` (5) (L1266-1269), with the typo of S02-22(b) corrected
(`a Vec ā ⊆ Vec`, not `⊆ W`): for `a ∈ Clf(q)_+` with `nrd(a) = ns(a) ∈ R^×`,
`a W a^* ⊆ W ⟺ a W ā ⊆ W ⟺ a W a⁻¹ ⊆ W`, and the same for `Vec`.

DIVERGENCE: the hypothesis `IsUnit a` is explicit (as in `conjugations_3`). -/
theorem conjugations_5 {a : Clf q} (ha0 : a ∈ evenOdd (-q) 0) (ha : IsUnit a)
    (h : IsScalarUnit q (nrd q a)) :
    ((∀ w ∈ ImVec q, a * w * transpose q a ∈ ImVec q) ↔
        (∀ w ∈ ImVec q, a * w * bar q a ∈ ImVec q)) ∧
      ((∀ w ∈ ImVec q, a * w * bar q a ∈ ImVec q) ↔
        (∀ w ∈ ImVec q, a * w * ↑ha.unit⁻¹ ∈ ImVec q)) ∧
      ((∀ x ∈ Vec q, a * x * transpose q a ∈ Vec q) ↔
        (∀ x ∈ Vec q, a * x * bar q a ∈ Vec q)) ∧
      ((∀ x ∈ Vec q, a * x * bar q a ∈ Vec q) ↔
        (∀ x ∈ Vec q, a * x * ↑ha.unit⁻¹ ∈ Vec q)) := by
  have h4 := conjugations_4 q ha h
  rw [conjugations_5_bar q ha0] at h4 ⊢
  exact ⟨Iff.rfl, h4.1, Iff.rfl, h4.2⟩

/-- `lem:conjugations` (6) (L1270; proof supplied per S02-22(c), since `a·1·a^* = ns(a)`):
if `a W a^* ⊆ W` and `ns(a) ∈ R` then `a Vec a^* ⊆ Vec`. -/
theorem conjugations_6 {a : Clf q} (h1 : ∀ w ∈ ImVec q, a * w * transpose q a ∈ ImVec q)
    (h2 : IsScalar q (ns q a)) : ∀ x ∈ Vec q, a * x * transpose q a ∈ Vec q := by
  obtain ⟨s, hs⟩ := h2
  intro x hx
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q x).mp hx
  rw [mul_add, add_mul]
  refine Submodule.add_mem _ ?_ (ImVec_le_Vec q (h1 _ ⟨w, rfl⟩))
  rw [← Algebra.commutes, mul_assoc]
  change algebraMap R (Clf q) r * ns q a ∈ Vec q
  rw [hs, ← map_mul]
  exact algebraMap_mem_Vec q _

/-- `lem:conjugations` (7) (L1271; proof supplied per S02-22(c)): if `a W ā ⊆ W` and
`nrd(a) ∈ R` then `a Vec ā ⊆ Vec`. -/
theorem conjugations_7 {a : Clf q} (h1 : ∀ w ∈ ImVec q, a * w * bar q a ∈ ImVec q)
    (h2 : IsScalar q (nrd q a)) : ∀ x ∈ Vec q, a * x * bar q a ∈ Vec q := by
  obtain ⟨s, hs⟩ := h2
  intro x hx
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q x).mp hx
  rw [mul_add, add_mul]
  refine Submodule.add_mem _ ?_ (ImVec_le_Vec q (h1 _ ⟨w, rfl⟩))
  rw [← Algebra.commutes, mul_assoc]
  change algebraMap R (Clf q) r * nrd q a ∈ Vec q
  rw [hs, ← map_mul]
  exact algebraMap_mem_Vec q _

/-- `lem:conjugations` (8) (L1272), with the proof of S02-22(e): if `a ∈ U(Clf(q))` and
`nrd(a) ∈ R` then `nrd(a) ∈ R^×`.

DIVERGENCE: the step "`R → Clf` is split (via the `γ_∅` coefficient)" of S02-22(e) needs the
free-basis theorem (S02-20, not in Mathlib without `2` invertible). It is made an explicit
hypothesis: an `R`-linear retraction `ε` of `R → Clf(W,q)`. (`scalarPart` below provides
one when `2` is invertible.) -/
theorem conjugations_8 {a : Clf q} (ha : IsUnit a) (h : IsScalar q (nrd q a))
    (ε : Clf q →ₗ[R] R) (hε : ∀ r, ε (algebraMap R (Clf q) r) = r) :
    IsScalarUnit q (nrd q a) := by
  obtain ⟨r, hr⟩ := h
  set y : Clf q := ↑ha.unit⁻¹ with hy
  have hay : a * y = 1 := by rw [hy]; simp
  have hya : y * a = 1 := by rw [hy]; simp
  have hbar : bar q y * bar q a = 1 := by rw [← bar_mul, hay, bar_one]
  have key : r • (bar q y * y) = 1 := by
    rw [Algebra.smul_def, Algebra.commutes, ← hr]
    change bar q y * y * (a * bar q a) = 1
    rw [mul_assoc, ← mul_assoc y, hya, one_mul, hbar]
  have hu : r * ε (bar q y * y) = 1 := by
    rw [← smul_eq_mul, ← map_smul, key, ← map_one (algebraMap R (Clf q)), hε]
  exact ⟨(IsUnit.of_mul_eq_one _ hu).unit, by rw [hr, IsUnit.unit_spec]⟩

/-- `lem:conjugations` (8), the converse (L1272 "The converse also holds"): if
`nrd(a) ∈ R^×` then `a ∈ U(Clf(q))` (and `nrd(a) ∈ R`).

DIVERGENCE: added hypothesis `[Module.Finite R (Clf q)]` (S02-14: two-sidedness of the
inverse). -/
theorem conjugations_8_converse [Module.Finite R (Clf q)] {a : Clf q}
    (h : IsScalarUnit q (nrd q a)) : IsUnit a ∧ IsScalar q (nrd q a) := by
  obtain ⟨ha, _⟩ := conjugations_1 q h
  obtain ⟨u, hu⟩ := h
  exact ⟨ha, ⟨u, hu⟩⟩

/-- An `R`-linear retraction of `R → Clf(W,q)` when `2` is invertible: transport to the
exterior algebra (`CliffordAlgebra.equivExterior`) and take the degree-0 part. -/
noncomputable def scalarPart [Invertible (2 : R)] : Clf q →ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R W →ₐ[R] R).toLinearMap ∘ₗ
    (equivExterior (-q)).toLinearMap

theorem scalarPart_algebraMap [Invertible (2 : R)] (r : R) :
    scalarPart q (algebraMap R (Clf q) r) = r := by
  simp only [scalarPart, equivExterior, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AlgHom.toLinearMap_apply]
  erw [changeFormEquiv_apply, changeForm_algebraMap]
  exact ExteriorAlgebra.algebraMap_leftInverse W r

/-- `lem:conjugations` (8) when `2` is invertible in `R`: no extra hypothesis needed. -/
theorem conjugations_8_of_invertible_two [Invertible (2 : R)] {a : Clf q} (ha : IsUnit a)
    (h : IsScalar q (nrd q a)) : IsScalarUnit q (nrd q a) :=
  conjugations_8 q ha h (scalarPart q) (scalarPart_algebraMap q)

/-! ### `defn:CliffordGroup` -/

/-- `defn:CliffordGroup`, `eqn:clifford-monoid` (L1290-1296): the Clifford monoid
`Clf(W,q)^mon = {x : x x̄ ∈ R, x Vec(W,q) x^* ⊆ Vec(W,q)}`, a submonoid of `Clf(W,q)`.
(Paper convention: `Clf q = CliffordAlgebra (-q)`.) -/
def cliffordMonoid : Submonoid (Clf q) where
  carrier := {x | IsScalar q (nrd q x) ∧ ∀ v ∈ Vec q, x * v * transpose q x ∈ Vec q}
  one_mem' := by
    refine ⟨⟨1, by simp [nrd, bar_one]⟩, fun v hv => ?_⟩
    simpa [transpose] using hv
  mul_mem' := by
    rintro x y ⟨⟨r, hr⟩, hx⟩ ⟨⟨s, hs⟩, hy⟩
    refine ⟨⟨s * r, ?_⟩, fun v hv => ?_⟩
    · change x * y * bar q (x * y) = _
      rw [bar_mul, map_mul]
      calc x * y * (bar q y * bar q x) = x * (y * bar q y) * bar q x := by
            simp only [mul_assoc]
        _ = algebraMap R (Clf q) s * (x * bar q x) := by
            change x * nrd q y * bar q x = _
            rw [hs, ← Algebra.commutes, mul_assoc]
        _ = _ := by change _ * nrd q x = _; rw [hr]
    · rw [transpose_mul]
      have := hx _ (hy v hv)
      simpa only [mul_assoc] using this

/-- `defn:CliffordGroup` (L1298-1299): the "Clifford group" `Clf(W,q)^×`, the invertible
elements of the Clifford monoid. It is a submonoid; closure under inverses over a general
`R` is open (referee finding S02-14), so it is NOT asserted to be a group. -/
def cliffordGroup : Submonoid (Clf q) :=
  cliffordMonoid q ⊓ IsUnit.submonoid (Clf q)

/-- `defn:CliffordGroup` (L1300): the full unit group `U(Clf(W,q))`. -/
abbrev unitGroup : Type _ := (Clf q)ˣ

/-! ### `lem:int-domain-module` -/

/-- `lem:int-domain-module` (L1641-1653): over an integral domain `R`, if `M = P ⊕ Q` is free,
`m ∈ M`, `r ∈ R` and `r m ∈ P`, then `m ∈ P` or `r = 0`. -/
theorem int_domain_module {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Free R M] {P Q : Submodule R M} (hPQ : IsCompl P Q) {m : M} {r : R}
    (h : r • m ∈ P) : m ∈ P ∨ r = 0 := by
  have hm : m ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; trivial
  obtain ⟨p, hp, x, hx, rfl⟩ := Submodule.mem_sup.mp hm
  have hxP : r • x ∈ P := by
    have := P.sub_mem h (P.smul_mem r hp)
    rwa [smul_add, add_sub_cancel_left] at this
  have hx0 : r • x = 0 := by
    have : r • x ∈ P ⊓ Q := ⟨hxP, Q.smul_mem r hx⟩
    rwa [hPQ.inf_eq_bot, Submodule.mem_bot] at this
  rcases smul_eq_zero.mp hx0 with h0 | h0
  · exact Or.inr h0
  · left; rw [h0, add_zero]; exact hp

/-! ### `lem:useful` -/

/-- `lem:useful` (the Useful Lemma, L1416-1425), with the proof of referee finding S02-23 /
S02-32: for `c` with `c, c⁻¹` in the Clifford monoid and `nrd(c) ∈ R^×`,
`a^* c ∈ Vec ⟺ a c⁻¹ ∈ Vec`. The proof: `π_{c⁻¹}((a c⁻¹)') = nrd(c)^{-2} · \overline{a^* c}`
and `π_c`, `π_{c⁻¹}` preserve `Vec`, where `π_x(v) = x v x^*`.

DIVERGENCE: the manuscript states this for `a, c ∈ ℂ_n^×` (and "similarly" for strongly
anisotropic `C` over a field). This formalization is over an arbitrary commutative ring and
arbitrary quadratic space, with hypotheses on `c` only: `c` invertible, `c, c⁻¹ ∈ C^mon`, and
`nrd(c) ∈ R^×`. For `ℂ_n` these hold for every `c ∈ ℂ_n^×` once `ℂ_n^×` is known to be a group
(`lem:generated-by-clifford-vectors`, not formalized: S02-11, S02-14). The hypothesis on `a`
in the paper (`a ∈ ℂ_n^×`) is not needed. Paper convention: `Clf q = CliffordAlgebra (-q)`. -/
theorem useful_lemma (a : Clf q) (c : (Clf q)ˣ) (hc : (c : Clf q) ∈ cliffordMonoid q)
    (hc' : ((c⁻¹ : (Clf q)ˣ) : Clf q) ∈ cliffordMonoid q) {u : Rˣ}
    (hu : nrd q c = algebraMap R (Clf q) u) :
    transpose q a * c ∈ Vec q ↔ a * ↑c⁻¹ ∈ Vec q := by
  -- `c⁻¹ = u⁻¹ c̄`
  have hcinv : ((c⁻¹ : (Clf q)ˣ) : Clf q) = (↑u⁻¹ : R) • bar q c :=
    Units.inv_eq_of_mul_eq_one_right (conjugations_1_right q hu)
  -- `c̄ c = u`
  have hbc : bar q c * c = algebraMap R (Clf q) u := by
    have h1 : (c : Clf q) * ↑c⁻¹ = 1 := c.mul_inv
    have h2 : ((c⁻¹ : (Clf q)ˣ) : Clf q) * c = 1 := c.inv_mul
    rw [hcinv, smul_mul_assoc] at h2
    have := congrArg (fun z => (u : R) • z) h2
    simp only [smul_smul, Units.mul_inv, one_smul] at this
    rw [this, Algebra.algebraMap_eq_smul_one]
  -- `c^* c' = u`
  have hrc : transpose q c * parity q c = algebraMap R (Clf q) u := by
    rw [← parity_bar, ← parity_mul, hbc, AlgHom.commutes]
  -- the key identity
  have key : (c⁻¹ : (Clf q)ˣ) * parity q (a * ↑c⁻¹) * transpose q ↑c⁻¹ =
      ((↑u⁻¹ : R) * ↑u⁻¹) • bar q (transpose q a * c) := by
    rw [parity_mul, hcinv, map_smul, map_smul, parity_bar, transpose_bar, bar_mul,
      bar_transpose]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [hrc, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, smul_smul]
    congr 1
    simp only [mul_assoc, Units.inv_mul, mul_one]
  -- `π_{c⁻¹}` and `π_c` are mutually inverse and preserve `Vec`
  have hpi : ∀ y : Clf q, (↑c⁻¹ * y * transpose q ↑c⁻¹ ∈ Vec q ↔ y ∈ Vec q) := by
    intro y
    refine ⟨fun h => ?_, fun h => hc'.2 y h⟩
    have := hc.2 _ h
    have e : (c : Clf q) * (↑c⁻¹ * y * transpose q ↑c⁻¹) * transpose q c = y := by
      have : transpose q ((c⁻¹ : (Clf q)ˣ) : Clf q) * transpose q c = 1 := by
        rw [← transpose_mul, c.mul_inv]; exact reverse.map_one
      calc (c : Clf q) * (↑c⁻¹ * y * transpose q ↑c⁻¹) * transpose q c
          = ((c : Clf q) * ↑c⁻¹) * y * (transpose q ↑c⁻¹ * transpose q c) := by
            simp only [mul_assoc]
        _ = y := by rw [c.mul_inv, this, one_mul, mul_one]
    rwa [e] at this
  have hsm : ∀ x : Clf q, ((↑u⁻¹ : R) * ↑u⁻¹) • x ∈ Vec q ↔ x ∈ Vec q := by
    intro x
    have := Submodule.smul_mem_iff' (Vec q) (u⁻¹ * u⁻¹ : Rˣ) (x := x)
    simpa [Units.smul_def] using this
  refine (bar_mem_Vec_iff q _).symm.trans ((hsm _).symm.trans ?_)
  rw [← key]
  exact (hpi _).trans (parity_mem_Vec_iff q _)

end CliffAuto.Clifford
