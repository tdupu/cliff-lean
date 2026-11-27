import CliffAuto.Representability.SpinCentralizer

/-!
# `thm:h-as-sym-space`: `K = Spin(u₀^⊥) ≅ Spin_{n+1}(ℝ)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`thm:h-as-sym-space` (line 3999):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K=Spin_{n+1}(ℝ)` is a maximal compact subgroup.

`Representability/SpinCentralizer.lean` shows that `K = ψ(SU_2(CC_n))` is the image of
`Spin(u₀^⊥)` under the injective map `Clf(u₀^⊥) → Clf(Q)`. This file identifies `Spin(u₀^⊥)`
with the standard spin group `Spin_{n+1}(ℝ)`.

* `SpinTransport` (general): for an isometry equivalence `e : Q₁ ≅ Q₂` over a commutative ring,
  `CliffordAlgebra.equivOfIsometry e` commutes with `reverse` and `involute`, preserves the
  parity grading, and maps `glgSpin Q₁` onto `glgSpin Q₂` (`mem_glgSpin_equiv_iff`,
  `image_glgSpin`). `glgSpin` (`defn:spin`) is defined intrinsically from `ι`, the grading,
  `reverse` and `involute`, so no hypothesis on the forms is needed.
* `SymSpace` (the case `Q = q - yz + x²`, `q = sumSq (Fin p)`, `n = p + 1`):
  - `glgQ_apply`: Mathlib's form is `glgQ((w,(y,z)),x) = -Σ wᵢ² + y z - x²` (that is `-Q`);
  - `mem_perp_u0_iff`: `u₀^⊥ = {z = -y}` for `u₀ = f + g`; it has dimension `p + 2 = n + 1`,
    with orthonormal basis `e₁,…,e_p` (the `V_n` part), `f - g` and `e` (`Q(f - g) = Q(e) = 1`);
  - `stdIsoPerp : (stdQ p).IsometryEquiv (Qp (glgQ _) (u0 p))`, the explicit isometry
    `v ↦ ((v₀,…,v_{p-1}), (v_p, -v_p)), v_{p+1})` from `ℝ^{p+2}` with `stdQ p = -Σ vᵢ²`;
  - `jStd = incl ∘ equivOfIsometry stdIsoPerp : Clf(stdQ p) → Clf(glgQ)`, injective;
  - `mem_Kspin_iff_std`: `z ∈ K ↔ z = jStd s` for some `s ∈ Spin_{n+1}(ℝ) := glgSpin (stdQ p)`;
  - `stdSpinSubmonoid`, `stdSpinEquivK : stdSpinSubmonoid p ≃* Kspin p`.

## What `Spin_{n+1}(ℝ)` means here

The workspace convention is that the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`, and `glgSpin Qm` is the paper's `Spin(W, -Qm)` of `defn:spin`. So
`glgSpin (stdQ p) = glgSpin (-(sumSq (Fin (p+2))))` is the paper's `Spin(ℝ^{n+1}, x₁² + ⋯ +
x_{n+1}²)` by `defn:spin`, with `n = p + 1`: the even elements `a` of the Clifford monoid of
`CC_{n+1}` with `a a^* = 1` and `a ℝ^{n+1} a^* ⊆ ℝ^{n+1}`. The manuscript does not define
`Spin_{n+1}(ℝ)` separately; reading it as `Spin(ℝ^{n+1}, Σ x²)` of `defn:spin` is the
interpretation used here. The comparison of `defn:spin` with the classical compact spin group
(`Pin ∩ GSpin`, the lemma after `defn:spin`) is not used or reproved here.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 17) on 2026-11-13, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

noncomputable section

namespace CliffAuto.Representability.SpinTransport

variable {R : Type*} [CommRing R] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂] {Q₁ : QuadraticForm R V₁} {Q₂ : QuadraticForm R V₂}

theorem map_reverse (f : Q₁ →qᵢ Q₂) (a : CliffordAlgebra Q₁) :
    map f (reverse a) = reverse (map f a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp only [reverse.commutes, AlgHom.commutes]
  | ι w => rw [reverse_ι, map_apply_ι, reverse_ι]
  | mul a b ha hb => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem map_involute (f : Q₁ →qᵢ Q₂) (a : CliffordAlgebra Q₁) :
    map f (involute a) = involute (map f a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι w => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem map_mem_evenOdd (f : Q₁ →qᵢ Q₂) {n : ZMod 2} {a : CliffordAlgebra Q₁}
    (ha : a ∈ evenOdd Q₁ n) : map f a ∈ evenOdd Q₂ n := by
  have : (evenOdd Q₁ n).map (map f).toLinearMap ≤ evenOdd Q₂ n := by
    simp_rw [evenOdd, Submodule.map_iSup, Submodule.map_pow, ι_range_map_map]
    exact iSup_mono fun j => pow_le_pow_left' (LinearMap.map_le_range) _
  exact this ⟨a, ha, rfl⟩

variable (e : Q₁.IsometryEquiv Q₂)

theorem equiv_reverse (a : CliffordAlgebra Q₁) :
    equivOfIsometry e (reverse a) = reverse (equivOfIsometry e a) := by
  simp only [equivOfIsometry_apply]; exact map_reverse _ a

theorem equiv_involute (a : CliffordAlgebra Q₁) :
    equivOfIsometry e (involute a) = involute (equivOfIsometry e a) := by
  simp only [equivOfIsometry_apply]; exact map_involute _ a

theorem equiv_apply_symm (b : CliffordAlgebra Q₂) :
    equivOfIsometry e (equivOfIsometry e.symm b) = b :=
  (equivOfIsometry e).apply_symm_apply b

theorem equiv_mem_evenOdd {n : ZMod 2} {a : CliffordAlgebra Q₁} (ha : a ∈ evenOdd Q₁ n) :
    equivOfIsometry e a ∈ evenOdd Q₂ n := by
  rw [equivOfIsometry_apply]; exact map_mem_evenOdd _ ha

theorem equiv_mem_bigW {a : CliffordAlgebra Q₁} (ha : a ∈ glgBigW Q₁) :
    equivOfIsometry e a ∈ glgBigW Q₂ := by
  obtain ⟨m, rfl⟩ := ha
  exact ⟨e m, by rw [equivOfIsometry_apply, map_apply_ι]; rfl⟩

theorem equiv_mem_bigVec {a : CliffordAlgebra Q₁} (ha : a ∈ glgBigVec Q₁) :
    equivOfIsometry e a ∈ glgBigVec Q₂ := by
  obtain ⟨r, m, rfl⟩ := (glgBigVec_mem_iff a).1 ha
  exact (glgBigVec_mem_iff _).2 ⟨r, e m, by
    rw [map_add, AlgEquiv.commutes, equivOfIsometry_apply, map_apply_ι]; rfl⟩

/-- `equivOfIsometry e` maps `Spin(Q₁)` into `Spin(Q₂)` (`glgSpin`, `defn:spin`). -/
theorem equiv_mem_glgSpin {a : CliffordAlgebra Q₁} (ha : a ∈ glgSpin Q₁) :
    equivOfIsometry e a ∈ glgSpin Q₂ := by
  obtain ⟨hev, ⟨hmon1, hmon2⟩, hns, hW⟩ := ha
  refine ⟨equiv_mem_evenOdd e hev, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.1 hmon1
    exact Submodule.mem_one.2 ⟨r, by
      rw [← equiv_reverse, ← equiv_involute, ← map_mul, ← hr, AlgEquiv.commutes]⟩
  · intro v hv
    have := equiv_mem_bigVec e (hmon2 _ (equiv_mem_bigVec e.symm hv))
    rwa [map_mul, map_mul, equiv_reverse, equiv_apply_symm] at this
  · rw [← equiv_reverse, ← map_mul, hns, map_one]
  · intro w hw
    have := equiv_mem_bigW e (hW _ (equiv_mem_bigW e.symm hw))
    rwa [map_mul, map_mul, equiv_reverse, equiv_apply_symm] at this

/-- **Transport of `Spin` along an isometry.** For an isometry equivalence `e : Q₁ ≅ Q₂`,
`a ∈ Spin(Q₁) ↔ equivOfIsometry e a ∈ Spin(Q₂)` (`glgSpin`, `defn:spin`). -/
theorem mem_glgSpin_equiv_iff (a : CliffordAlgebra Q₁) :
    equivOfIsometry e a ∈ glgSpin Q₂ ↔ a ∈ glgSpin Q₁ := by
  refine ⟨fun h => ?_, equiv_mem_glgSpin e⟩
  have := equiv_mem_glgSpin e.symm h
  rwa [← equivOfIsometry_symm, AlgEquiv.symm_apply_apply] at this

/-- `equivOfIsometry e '' Spin(Q₁) = Spin(Q₂)`. -/
theorem image_glgSpin : equivOfIsometry e '' glgSpin Q₁ = glgSpin Q₂ := by
  ext b
  refine ⟨?_, fun hb => ⟨equivOfIsometry e.symm b, ?_, equiv_apply_symm e b⟩⟩
  · rintro ⟨a, ha, rfl⟩; exact equiv_mem_glgSpin e ha
  · rw [← mem_glgSpin_equiv_iff e, equiv_apply_symm]; exact hb

end CliffAuto.Representability.SpinTransport

namespace CliffAuto.Representability.SymSpace

open CliffAuto.Representability.SpinCentralizer CliffAuto.Representability.SpinTransport

variable {p : ℕ}

theorem glgQ_apply (m : ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ) :
    glgQ (sumSq (Fin p)) m = -(∑ i, m.1.1 i * m.1.1 i) + m.1.2.1 * m.1.2.2 - m.2 * m.2 := by
  obtain ⟨⟨w, y, z⟩, x⟩ := m
  simp [QuadraticMap.weightedSumSquares_apply]
  ring

theorem mem_perp_u0_iff (m : ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ) :
    m ∈ perp (glgQ (sumSq (Fin p))) (u0 p) ↔ m.1.2.2 = -m.1.2.1 := by
  rw [mem_perp, QuadraticMap.polar, glgQ_apply, glgQ_apply, glgQ_apply]
  obtain ⟨⟨w, y, z⟩, x⟩ := m
  simp [u0]
  constructor <;> intro h <;> linear_combination h

variable (p) in
/-- The standard form on `ℝ^{n+1} = ℝ^{p+2}` in Mathlib's sign convention: `-Σ vᵢ²`, so that
`CliffordAlgebra (stdQ p)` is the paper's `Clf(ℝ^{n+1}, Σ x²)` (`v² = -|v|²`). -/
abbrev stdQ : QuadraticForm ℝ (Fin (p + 2) → ℝ) := -(sumSq (Fin (p + 2)))

variable (p) in
/-- `Spin_{n+1}(ℝ)` in the workspace: `glgSpin` of the standard form (paper's
`Spin(ℝ^{n+1}, Σ x²)`, `defn:spin`), `n = p + 1`. -/
abbrev stdSpin : Set (CliffordAlgebra (stdQ p)) := glgSpin (stdQ p)

local notation "P" => perp (glgQ (sumSq (Fin p))) (u0 p)

variable (p) in
/-- `ℝ^{p+2} → u₀^⊥`, `v ↦ ((v₀,…,v_{p-1}), (v_p, -v_p)), v_{p+1})`: the images of the standard
basis are `e₁,…,e_p`, `f - g`, `e`. -/
noncomputable def fromStd : (Fin (p + 2) → ℝ) →ₗ[ℝ] P where
  toFun v := ⟨((fun i => v (Fin.castAdd 2 i), (v (Fin.natAdd p 0), -v (Fin.natAdd p 0))),
    v (Fin.natAdd p 1)), (mem_perp_u0_iff _).2 rfl⟩
  map_add' v w := by ext <;> simp; ring
  map_smul' c v := by ext <;> simp

variable (p) in
/-- `u₀^⊥ → ℝ^{p+2}`, `((w,(y,-y)),x) ↦ (w, y, x)`. -/
noncomputable def toStd : P →ₗ[ℝ] (Fin (p + 2) → ℝ) where
  toFun m := Fin.append m.1.1.1 ![m.1.1.2.1, m.1.2]
  map_add' m m' := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · fin_cases j <;> simp [Fin.append_right]
  map_smul' c m := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · fin_cases j <;> simp [Fin.append_right]

variable (p) in
/-- The linear equivalence `ℝ^{p+2} ≃ u₀^⊥`. -/
noncomputable def stdEquivPerp : (Fin (p + 2) → ℝ) ≃ₗ[ℝ] P :=
  LinearEquiv.ofLinearMap (fromStd p) (toStd p)
    (by
      ext m : 1
      have hm := (mem_perp_u0_iff _).1 m.2
      apply Subtype.ext
      ext <;> simp [fromStd, toStd, Fin.append_left, Fin.append_right, hm])
    (by
      ext v i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp [fromStd, toStd, Fin.append_left]
      · fin_cases j <;> simp [fromStd, toStd, Fin.append_right])

theorem Qp_fromStd (v : Fin (p + 2) → ℝ) :
    Qp (glgQ (sumSq (Fin p))) (u0 p) (fromStd p v) = stdQ p v := by
  show glgQ (sumSq (Fin p)) (fromStd p v : ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ) = _
  rw [glgQ_apply]
  simp [fromStd, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  ring

variable (p) in
/-- **The explicit isometry `(ℝ^{n+1}, Σ x²) ≅ (u₀^⊥, Q|_{u₀^⊥})`** (in Mathlib's sign
convention: `stdQ p = -Σ x²` and `Qp = glgQ|_{u₀^⊥} = -Q|_{u₀^⊥}`), `n + 1 = p + 2`. The
standard basis goes to the orthonormal basis `e₁,…,e_p, f - g, e` of `u₀^⊥`. -/
noncomputable def stdIsoPerp : (stdQ p).IsometryEquiv (Qp (glgQ (sumSq (Fin p))) (u0 p)) where
  toLinearEquiv := stdEquivPerp p
  map_app' v := Qp_fromStd v

variable (p) in
/-- `j : Clf(ℝ^{n+1}) ≅ Clf(u₀^⊥) → Clf(Q)`. -/
noncomputable def jStd : CliffordAlgebra (stdQ p) →ₐ[ℝ] CliffordAlgebra (glgQ (sumSq (Fin p))) :=
  (incl (glgQ (sumSq (Fin p))) (u0 p)).comp (equivOfIsometry (stdIsoPerp p)).toAlgHom

theorem jStd_apply (s : CliffordAlgebra (stdQ p)) :
    jStd p s = incl _ (u0 p) (equivOfIsometry (stdIsoPerp p) s) := rfl

theorem jStd_injective : Function.Injective (jStd p) :=
  (incl_injective polar_u0).comp (equivOfIsometry (stdIsoPerp p)).injective

/-- `s ∈ Spin_{n+1}(ℝ)` iff `j s ∈ Spin(Q)` and `j s` commutes with `u₀`. -/
theorem mem_stdSpin_iff (s : CliffordAlgebra (stdQ p)) :
    s ∈ stdSpin p ↔ jStd p s ∈ glgSpin (glgQ (sumSq (Fin p))) ∧
      jStd p s * ι _ (u0 p) = ι _ (u0 p) * jStd p s := by
  rw [mem_glgSpin_comm_iff polar_u0, stdSpin, ← mem_glgSpin_equiv_iff (stdIsoPerp p)]
  constructor
  · exact fun h => ⟨_, h, rfl⟩
  · rintro ⟨a, ha, h⟩
    rw [jStd_apply] at h
    rwa [← incl_injective polar_u0 h]

/-- **`K = Spin_{n+1}(ℝ)` as sets** (`thm:h-as-sym-space`): `z ∈ K = ψ(SU_2(CC_n))` iff `z` is
the image of an element of `Spin_{n+1}(ℝ) = glgSpin (stdQ p)` under the injective algebra map
`jStd`. -/
theorem mem_Kspin_iff_std (z : Spin p) :
    z ∈ Kspin p ↔ ∃ s ∈ stdSpin p, jStd p s = (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) := by
  rw [mem_Kspin_iff_perp]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨equivOfIsometry (stdIsoPerp p).symm a, ?_, ?_⟩
    · rw [stdSpin, ← mem_glgSpin_equiv_iff (stdIsoPerp p), equiv_apply_symm]; exact ha
    · rw [jStd_apply, equiv_apply_symm, h]
  · rintro ⟨s, hs, h⟩
    exact ⟨_, (mem_glgSpin_equiv_iff (stdIsoPerp p) s).2 hs, h⟩

variable (p) in
/-- `Spin_{n+1}(ℝ)` as a submonoid of `Clf(ℝ^{n+1})` (closure transported along `jStd`). -/
noncomputable def stdSpinSubmonoid : Submonoid (CliffordAlgebra (stdQ p)) where
  carrier := stdSpin p
  one_mem' := (mem_stdSpin_iff 1).2 ⟨by rw [map_one]; exact (glgSpinSubmonoid _).one_mem,
    by rw [map_one, one_mul, mul_one]⟩
  mul_mem' {s t} hs ht := by
    obtain ⟨hs1, hs2⟩ := (mem_stdSpin_iff s).1 hs
    obtain ⟨ht1, ht2⟩ := (mem_stdSpin_iff t).1 ht
    refine (mem_stdSpin_iff _).2 ⟨?_, ?_⟩
    · rw [map_mul]; exact (glgSpinSubmonoid _).mul_mem hs1 ht1
    · rw [map_mul, mul_assoc, ht2, ← mul_assoc, hs2, mul_assoc]

variable (p) in
/-- `jStd` as a monoid hom `Spin_{n+1}(ℝ) → K`. -/
noncomputable def stdSpinToK : stdSpinSubmonoid p →* Kspin p where
  toFun s := ⟨⟨jStd p s, ((mem_stdSpin_iff (s : CliffordAlgebra (stdQ p))).1 s.2).1⟩,
    (mem_Kspin_iff_std _).2 ⟨s, s.2, rfl⟩⟩
  map_one' := by ext; exact map_one _
  map_mul' s t := by ext; exact map_mul _ _ _

variable (p) in
/-- **`Spin_{n+1}(ℝ) ≃* K`** (`thm:h-as-sym-space`, `K = Spin_{n+1}(ℝ)`): the group
isomorphism induced by `jStd`, from `glgSpin` of the standard form `Σ x²` on `ℝ^{n+1}` onto
`K = ψ(SU_2(CC_n)) ⊆ Spin(Q)`. -/
noncomputable def stdSpinEquivK : stdSpinSubmonoid p ≃* Kspin p :=
  MulEquiv.ofBijective (stdSpinToK p)
    ⟨fun s t h => Subtype.ext (jStd_injective (congrArg (fun z : Kspin p =>
        ((z : Spin p) : CliffordAlgebra (glgQ (sumSq (Fin p))))) h)),
      fun z => by
        obtain ⟨s, hs, h⟩ := (mem_Kspin_iff_std (z : Spin p)).1 z.2
        exact ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext h)⟩⟩

theorem stdSpinEquivK_apply (s : stdSpinSubmonoid p) :
    (((stdSpinEquivK p s : Kspin p) : Spin p) : CliffordAlgebra (glgQ (sumSq (Fin p)))) =
      jStd p s := rfl

/-- **`thm:h-as-sym-space`, `K = Spin_{n+1}(ℝ)`** (auto tex, label `thm:h-as-sym-space`,
line 3999):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K=Spin_{n+1}(ℝ)` is a maximal compact subgroup.

PARTIAL. For `Q = q - yz + x²` (`q = Σ_{i<p} xᵢ²`, `n = p + 1`, Mathlib form `glgQ = -Q`),
`u₀ = f + g`, and `K = ψ(SU_2(CC_n)) = Stab(i_n)` (`Kspin`, `stabilizer_spin`):
1. `stdIsoPerp`: an explicit isometry `(ℝ^{n+1}, Σ x²) ≅ (u₀^⊥, Q|_{u₀^⊥})`;
2. `jStd : Clf(ℝ^{n+1}) → Clf(Q)` is an injective algebra map;
3. `K = jStd '' Spin_{n+1}(ℝ)`, with `Spin_{n+1}(ℝ) := glgSpin (stdQ p)` (`defn:spin` for
   `Σ x²` on `ℝ^{n+1}`);
4. `stdSpinEquivK : Spin_{n+1}(ℝ) ≃* K`.

Divergences / what remains:
* `Spin_{n+1}(ℝ)` is read as `Spin(ℝ^{n+1}, Σ x²)` of `defn:spin`; the manuscript does not
  define it separately, and its agreement with the classical compact spin group is not proved.
* "Maximal compact" and the diffeomorphism `ℋ^{n+1} ≅ G/K` are not formalized (no topology or
  Lie structure on `Spin(Q)`), as in `thm_h_as_sym_space`.
* The printed proof goes through `O_{1,n+1}(ℝ)°`; this proof is Clifford-algebraic. -/
theorem thm_h_as_sym_space_K_std :
    (∀ v, Qp (glgQ (sumSq (Fin p))) (u0 p) (stdIsoPerp p v) = stdQ p v) ∧
    Function.Injective (jStd p) ∧
    (∀ z : Spin p, z ∈ Kspin p ↔
      ∃ s ∈ stdSpin p, jStd p s = (z : CliffordAlgebra (glgQ (sumSq (Fin p))))) ∧
    Nonempty (stdSpinSubmonoid p ≃* Kspin p) :=
  ⟨fun v => (stdIsoPerp p).map_app v, jStd_injective, mem_Kspin_iff_std,
    ⟨stdSpinEquivK p⟩⟩

end CliffAuto.Representability.SymSpace
