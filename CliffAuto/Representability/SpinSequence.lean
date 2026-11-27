import CliffAuto.Representability.GroupSchemes

/-!
# `thm:short-exact-sequence`: `1 → μ₂ → Spin_q → PSpin_q → 1`, on `R`-points

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Theorem
`thm:short-exact-sequence` (line 3784) and Remark `rem:spin-sequence-at-2` (line 3805, not
formalized here). Main declarations: `thm_short_exact_sequence_points`,
`thm_short_exact_sequence_int`.

Built on `GroupSchemes.lean` (`CliffFamily`, `spinSub`, coordinates `coord`, base change `Fm`)
and `GLGroup.lean` (`glgGSpin`, `glg_gspin_iff`, `glgGL2EquivGSpin`).

* `muTwo`: `μ₂(R) → Spin(R)`; `gspinSub`: the group `GSpin(R)`; `scalars`: `R^× ⊆ GSpin(R)`;
  `PGSpin R = GSpin(R)/R^×`; `spinToPGSpin`, `pspinToPGSpin : Spin(R)/μ₂(R) → GSpin(R)/R^×`.
* `SqrtAlg c = R[t]/(t² - c)`, the fppf cover of the surjectivity step, and `exists_spin_lift`.
* `gl2ModSignEquivPGSpinInt : GL₂(Clf(q_ℤ))/{±1} ≃* GSpin_Q(ℤ)/ℤ^×`.

STATUS: PARTIAL. Everything here is proved without `sorry`, but the fppf-sheaf statements of the
theorem (representability of `PSpin_q`, exactness as fppf sheaves, `PSpin ≅ GSpin/𝔾_m` as
sheaves, `PSpin_q(R) = GSpin_q(R)/R^×` for `Pic R = 0`) are not formalized; see the docstring of
`thm_short_exact_sequence_points` for the missing infrastructure.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

open CategoryTheory CliffordAlgebra CliffAuto.Clifford

noncomputable section

namespace CliffAuto.Representability

universe u

namespace CliffFamily

variable (CF : CliffFamily.{u})

instance instFreeV (R : Type u) [CommRing R] : Module.Free R (CF.V R) := .of_basis (CF.b R)
instance instFiniteV (R : Type u) [CommRing R] : Module.Finite R (CF.V R) := .of_basis (CF.b R)

section Scalars

variable {R : Type u} [CommRing R]

theorem algebraMap_injective' : Function.Injective (algebraMap R (CF.C R)) := fun r s h => by
  have := congrArg (fun x => CF.coord R x ∅) h
  simpa [CF.coord_algebraMap] using this

theorem scalar_conj (r : R) (v : CF.C R) :
    algebraMap R _ r * v * reverse (algebraMap R (CF.C R) r) = algebraMap R _ (r * r) * v := by
  rw [reverse.commutes, mul_assoc, ← Algebra.commutes r v, ← mul_assoc, ← map_mul]

theorem smul_conj (s : R) (x v : CF.C R) :
    (s • x) * v * reverse (s • x) = (s * s) • (x * v * reverse x) := by
  rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- A scalar `r` lies in `Spin(R)` exactly when `r² = 1`. -/
theorem scalar_mem_glgSpin_iff (r : R) :
    algebraMap R (CF.C R) r ∈ glgSpin (CF.Q R) ↔ r * r = 1 := by
  constructor
  · rintro ⟨-, -, h, -⟩
    apply CF.algebraMap_injective'
    rw [map_mul, map_one]
    rwa [reverse.commutes] at h
  · intro h
    have hc : ∀ v : CF.C R, algebraMap R _ r * v * reverse (algebraMap R (CF.C R) r) = v := by
      intro v; rw [CF.scalar_conj, h, map_one, one_mul]
    refine ⟨one_le_evenOdd_zero _ (Submodule.algebraMap_mem r), ⟨?_, fun v hv => by rwa [hc]⟩,
      ?_, fun w hw => by rwa [hc]⟩
    · rw [reverse.commutes, AlgHom.commutes, ← map_mul]
      exact Submodule.algebraMap_mem _
    · rw [reverse.commutes, ← map_mul, h, map_one]

theorem val_mul_self_of_mem {ζ : Rˣ} (hζ : ζ ∈ rootsOfUnity 2 R) : (ζ : R) * ζ = 1 := by
  have := congrArg Units.val ((mem_rootsOfUnity _ _).1 hζ)
  simpa [pow_two] using this

theorem mem_rootsOfUnity_two {ζ : Rˣ} (h : (ζ : R) * ζ = 1) : ζ ∈ rootsOfUnity 2 R := by
  rw [mem_rootsOfUnity]
  ext
  simp [pow_two, h]

variable (R) in
/-- `μ₂(R) → Spin(R)`, `ζ ↦ ζ · 1`. -/
def muTwo : rootsOfUnity 2 R →* CF.spinSub R where
  toFun ζ := ⟨algebraMap R _ ((ζ : Rˣ) : R),
    (CF.scalar_mem_glgSpin_iff _).2 (val_mul_self_of_mem ζ.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

theorem muTwo_injective : Function.Injective (CF.muTwo R) := fun _ _ h =>
  Subtype.ext (Units.ext (CF.algebraMap_injective' (congrArg Subtype.val h)))

theorem muTwo_central (ζ : rootsOfUnity 2 R) (x : CF.spinSub R) :
    CF.muTwo R ζ * x = x * CF.muTwo R ζ := Subtype.ext (Algebra.commutes _ _)

theorem muTwo_natural {S : Type u} [CommRing S] (f : R →+* S) (ζ : rootsOfUnity 2 R) :
    (CF.spinMap f (CF.muTwo R ζ) : CF.C S) = algebraMap S _ (f ((ζ : Rˣ) : R)) :=
  CF.Fm_algebraMap f _

theorem mem_range_muTwo_iff (x : CF.spinSub R) :
    x ∈ (CF.muTwo R).range ↔ ∀ s, s ≠ ∅ → CF.coord R x s = 0 := by
  constructor
  · rintro ⟨ζ, rfl⟩ s hs
    change CF.coord R (algebraMap R _ _) s = 0
    simp [CF.coord_algebraMap, hs]
  · intro h
    set r := CF.coord R x ∅
    have hx : (x : CF.C R) = algebraMap R _ r := CF.coord_injective R (funext fun s => by
      rw [CF.coord_algebraMap]
      split_ifs with hs
      · subst hs; rfl
      · exact h s hs)
    have hr : r * r = 1 := (CF.scalar_mem_glgSpin_iff r).1 (by rw [← hx]; exact x.2)
    exact ⟨⟨Units.mkOfMulEqOne r r hr, mem_rootsOfUnity_two hr⟩, Subtype.ext hx.symm⟩

instance muTwo_range_normal : (CF.muTwo R).range.Normal :=
  ⟨fun n hn g => by
    obtain ⟨ζ, rfl⟩ := hn
    rw [← CF.muTwo_central, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨ζ, rfl⟩⟩

theorem conj_muTwo (ζ : rootsOfUnity 2 R) (x : CF.spinSub R) (v : CF.C R) :
    ((CF.muTwo R ζ * x : CF.spinSub R) : CF.C R) * v *
        reverse ((CF.muTwo R ζ * x : CF.spinSub R) : CF.C R) =
      (x : CF.C R) * v * reverse (x : CF.C R) := by
  change algebraMap R (CF.C R) ((ζ : Rˣ) : R) * (x : CF.C R) * v *
    reverse (algebraMap R (CF.C R) ((ζ : Rˣ) : R) * (x : CF.C R)) = _
  rw [reverse.map_mul, show ∀ a b c d e : CF.C R, a * b * c * (d * e) = a * (b * c * d) * e by
    intro _ _ _ _ _; simp only [mul_assoc], CF.scalar_conj, val_mul_self_of_mem ζ.2, map_one, one_mul]

/-! ### `GSpin` -/

theorem mem_glgGSpin_iff' (x : CF.C R) : x ∈ glgGSpin (CF.Q R) ↔
    x ∈ evenOdd (CF.Q R) 0 ∧ x ∈ glgMon (CF.Q R) ∧
    (∃ c : Rˣ, x * reverse x = algebraMap R _ (c : R)) ∧
    ∀ w ∈ glgBigW (CF.Q R), x * w * reverse x ∈ glgBigW (CF.Q R) := by
  rw [glg_gspin_iff]
  constructor
  · rintro ⟨h0, hm, ⟨c, hc⟩, hw⟩
    exact ⟨h0, hm, ⟨c, by rwa [glg_even_bar h0] at hc⟩, hw⟩
  · rintro ⟨h0, hm, ⟨c, hc⟩, hw⟩
    exact ⟨h0, hm, ⟨c, by rwa [glg_even_bar h0]⟩, hw⟩

theorem glgGSpin_mul {x y : CF.C R} (hx : x ∈ glgGSpin (CF.Q R)) (hy : y ∈ glgGSpin (CF.Q R)) :
    x * y ∈ glgGSpin (CF.Q R) := by
  obtain ⟨hx0, hxm, ⟨c, hc⟩, hxw⟩ := (CF.mem_glgGSpin_iff' x).1 hx
  obtain ⟨hy0, hym, ⟨d, hd⟩, hyw⟩ := (CF.mem_glgGSpin_iff' y).1 hy
  refine (CF.mem_glgGSpin_iff' _).2 ⟨by simpa using SetLike.mul_mem_graded hx0 hy0,
    CF.glgMon_mul hxm hym, ⟨d * c, ?_⟩, fun w hw => ?_⟩
  · rw [reverse.map_mul, show x * y * (reverse y * reverse x) = x * (y * reverse y) * reverse x by
      simp only [mul_assoc], hd, ← Algebra.commutes (d : R) x, mul_assoc, hc, ← map_mul,
      Units.val_mul]
  · rw [reverse.map_mul]
    have := hxw _ (hyw w hw)
    simpa only [mul_assoc] using this

theorem glgGSpin_inv {x : CF.C R} (hx : x ∈ glgGSpin (CF.Q R)) :
    ∃ y, x * y = 1 ∧ y * x = 1 ∧ y ∈ glgGSpin (CF.Q R) := by
  obtain ⟨hx0, hxm, ⟨c, hc⟩, hxw⟩ := (CF.mem_glgGSpin_iff' x).1 hx
  have h1 : x * (((c⁻¹ : Rˣ) : R) • reverse x) = 1 := by
    rw [mul_smul_comm, hc, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  have h2 : (((c⁻¹ : Rˣ) : R) • reverse x) * x = 1 := mul_eq_one_symm_of_finite (R := R) h1
  have hrx : reverse x * x = algebraMap R _ (c : R) := by
    rw [smul_mul_assoc, Algebra.smul_def] at h2
    calc reverse x * x
        = algebraMap R _ (c : R) * (algebraMap R _ ((c⁻¹ : Rˣ) : R) * (reverse x * x)) := by
          rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      _ = _ := by rw [h2, mul_one]
  refine ⟨_, h1, h2, (CF.mem_glgGSpin_iff' _).2 ⟨?_, CF.glgMon_inv hxm h1 h2, ⟨c⁻¹, ?_⟩,
    CF.conj_inv_mem _ h1 h2 hxw⟩⟩
  · exact Submodule.smul_mem _ _ ((reverse_mem_evenOdd_iff _).2 hx0)
  · rw [map_smul, reverse_reverse, smul_mul_smul_comm, hrx, Algebra.smul_def, ← map_mul,
      mul_assoc, Units.inv_mul, mul_one]

variable (R) in
/-- `GSpin(V_R, Q_R)` (`glgGSpin`, defined after `defn:spin`) as a submonoid. -/
def gspinSub : Submonoid (CF.C R) where
  carrier := glgGSpin (CF.Q R)
  one_mem' := (CF.mem_glgGSpin_iff' 1).2 ⟨SetLike.one_mem_graded _, CF.glgMon_one,
    ⟨1, by simp⟩, fun w hw => by simpa using hw⟩
  mul_mem' := CF.glgGSpin_mul

/-- `GSpin(V_R, Q_R)` is a group. -/
instance gspinSub.group : Group (CF.gspinSub R) :=
  { (CF.gspinSub R).toMonoid with
    inv := fun x => ⟨Classical.choose (CF.glgGSpin_inv x.2),
      (Classical.choose_spec (CF.glgGSpin_inv x.2)).2.2⟩
    inv_mul_cancel := fun x => Subtype.ext (Classical.choose_spec (CF.glgGSpin_inv x.2)).2.1 }

theorem glgSpin_sub_glgGSpin {x : CF.C R} (hx : x ∈ glgSpin (CF.Q R)) :
    x ∈ glgGSpin (CF.Q R) :=
  (CF.mem_glgGSpin_iff' x).2 ⟨hx.1, hx.2.1, ⟨1, by rw [hx.2.2.1, Units.val_one, map_one]⟩,
    hx.2.2.2⟩

variable (R) in
/-- The inclusion `Spin(R) ⊆ GSpin(R)`. -/
def spinToGSpin : CF.spinSub R →* CF.gspinSub R where
  toFun x := ⟨x, CF.glgSpin_sub_glgGSpin x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem scalar_mem_glgGSpin (c : Rˣ) : algebraMap R (CF.C R) (c : R) ∈ glgGSpin (CF.Q R) := by
  have hc := CF.scalar_conj (c : R)
  refine (CF.mem_glgGSpin_iff' _).2 ⟨one_le_evenOdd_zero _ (Submodule.algebraMap_mem _),
    ⟨?_, fun v hv => ?_⟩, ⟨c * c, ?_⟩, fun w hw => ?_⟩
  · rw [reverse.commutes, AlgHom.commutes, ← map_mul]
    exact Submodule.algebraMap_mem _
  · rw [hc, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hv
  · rw [reverse.commutes, ← map_mul, Units.val_mul]
  · rw [hc, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hw

variable (R) in
/-- `R^× → GSpin(R)`, `c ↦ c · 1`. -/
def scalarHom : Rˣ →* CF.gspinSub R where
  toFun c := ⟨algebraMap R _ (c : R), CF.scalar_mem_glgGSpin c⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

variable (R) in
/-- The central subgroup `R^× ⊆ GSpin(R)`. -/
def scalars : Subgroup (CF.gspinSub R) := (CF.scalarHom R).range

instance scalars_normal : (CF.scalars R).Normal :=
  ⟨fun n hn g => by
    obtain ⟨c, rfl⟩ := hn
    have : g * CF.scalarHom R c = CF.scalarHom R c * g := Subtype.ext (Algebra.commutes _ _).symm
    rw [this, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨c, rfl⟩⟩

variable (R) in
/-- The presheaf quotient `(GSpin/𝔾_m)^{pre}(R) = GSpin(R)/R^×`. -/
abbrev PGSpin := CF.gspinSub R ⧸ CF.scalars R

variable (R) in
/-- `Spin(R) → GSpin(R)/R^×`. -/
def spinToPGSpin : CF.spinSub R →* CF.PGSpin R := (QuotientGroup.mk' _).comp (CF.spinToGSpin R)

/-- The kernel of `Spin(R) → GSpin(R)/R^×` is `μ₂(R)`. -/
theorem ker_spinToPGSpin : (CF.spinToPGSpin R).ker = (CF.muTwo R).range := by
  ext x
  rw [MonoidHom.mem_ker, spinToPGSpin, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hx : (x : CF.C R) = algebraMap R _ (c : R) := (congrArg Subtype.val hc).symm
    have hr : (c : R) * c = 1 := (CF.scalar_mem_glgSpin_iff _).1 (by rw [← hx]; exact x.2)
    exact ⟨⟨c, mem_rootsOfUnity_two hr⟩, Subtype.ext hx.symm⟩
  · rintro ⟨ζ, rfl⟩
    exact ⟨(ζ : Rˣ), rfl⟩

variable (R) in
/-- The induced map `Spin(R)/μ₂(R) → GSpin(R)/R^×`. -/
def pspinToPGSpin : CF.spinSub R ⧸ (CF.muTwo R).range →* CF.PGSpin R :=
  QuotientGroup.lift _ (CF.spinToPGSpin R) (by rw [CF.ker_spinToPGSpin])

theorem pspinToPGSpin_injective : Function.Injective (CF.pspinToPGSpin R) := by
  intro a b h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq, ← CF.ker_spinToPGSpin, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one]
  exact h

/-! ### Base change and local surjectivity -/

theorem Fm_mem_span {S : Type u} [CommRing S] (f : R →+* S) (T : Set (Finset (Fin CF.n)))
    {x : CF.C R} (hx : x ∈ Submodule.span R (CF.γ R '' T)) :
    CF.Fm f x ∈ Submodule.span S (CF.γ S '' T) := by
  rw [CF.mem_span_γ_iff] at hx ⊢
  intro s hs
  rw [CF.coord_Fm, Function.comp_apply, hx s hs, map_zero]

theorem Fm_mem_glgGSpin {S : Type u} [CommRing S] (f : R →+* S) {x : CF.C R}
    (hx : x ∈ glgGSpin (CF.Q R)) : CF.Fm f x ∈ glgGSpin (CF.Q S) := by
  obtain ⟨hx0, hxm, ⟨c, hc⟩, hxw⟩ := (CF.mem_glgGSpin_iff' x).1 hx
  refine (CF.mem_glgGSpin_iff' _).2 ⟨?_, CF.Fm_mem_glgMon f hxm, ⟨Units.map f.toMonoidHom c, ?_⟩,
    ?_⟩
  · rw [CF.even_eq] at hx0 ⊢; exact CF.Fm_mem_span f _ hx0
  · rw [← CF.Fm_reverse, ← map_mul, hc, CF.Fm_algebraMap]; rfl
  · rw [CF.bigW_eq, CF.conj_forall_iff]
    rintro ⟨s, hs⟩
    have := hxw _ (by rw [CF.bigW_eq]; exact Submodule.subset_span ⟨s, hs, rfl⟩)
    rw [CF.bigW_eq] at this
    have := CF.Fm_mem_span f _ this
    rwa [map_mul, map_mul, CF.Fm_reverse, CF.Fm_γ] at this

/-- `GSpin(R) → GSpin(S)`. -/
def gspinMap {S : Type u} [CommRing S] (f : R →+* S) : CF.gspinSub R →* CF.gspinSub S where
  toFun x := ⟨CF.Fm f x, CF.Fm_mem_glgGSpin f x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem smul_mem_glgSpin {x : CF.C R} (hx : x ∈ glgGSpin (CF.Q R)) {s c : R}
    (hc : x * reverse x = algebraMap R _ c) (hs : s * s * c = 1) : s • x ∈ glgSpin (CF.Q R) := by
  obtain ⟨hx0, ⟨hm1, hm2⟩, -, hxw⟩ := (CF.mem_glgGSpin_iff' x).1 hx
  refine ⟨Submodule.smul_mem _ _ hx0, ⟨?_, fun v hv => ?_⟩, ?_, fun w hw => ?_⟩
  · rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact Submodule.smul_mem _ _ hm1
  · rw [CF.smul_conj]; exact Submodule.smul_mem _ _ (hm2 v hv)
  · have := CF.smul_conj s x 1
    rw [mul_one, mul_one] at this
    rw [this, hc, Algebra.smul_def, ← map_mul, hs, map_one]
  · rw [CF.smul_conj]; exact Submodule.smul_mem _ _ (hxw w hw)

end Scalars

/-- The cover `R → R[t]/(t² - c)`. -/
abbrev SqrtAlg {R : Type u} [CommRing R] (c : R) : Type u :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C c)

section Cover

variable {R : Type u} [CommRing R]

theorem sqrtAlg_monic (c : R) : (Polynomial.X ^ 2 - Polynomial.C c).Monic :=
  Polynomial.monic_X_pow_sub_C c two_ne_zero

theorem sqrtAlg_root_sq (c : R) :
    AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C c) ^ 2 = algebraMap R (SqrtAlg c) c := by
  have := AdjoinRoot.mk_self (f := Polynomial.X ^ 2 - Polynomial.C c)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

/-- `R[t]/(t² - c)` is free of finite rank `2` (finite locally free), faithfully flat and of
finite presentation over `R`: `Spec` of it is an fppf covering of `Spec R`. -/
theorem sqrtAlg_fppf [Nontrivial R] (c : R) :
    Module.Free R (SqrtAlg c) ∧ Module.Finite R (SqrtAlg c) ∧
      (AdjoinRoot.powerBasis' (sqrtAlg_monic c)).dim = 2 ∧
      Module.FaithfullyFlat R (SqrtAlg c) ∧ Algebra.FinitePresentation R (SqrtAlg c) := by
  have hd : (AdjoinRoot.powerBasis' (sqrtAlg_monic c)).dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨(sqrtAlg_monic c).free_adjoinRoot, (sqrtAlg_monic c).finite_adjoinRoot, hd, ?_, ?_⟩
  · have : Nonempty (Fin (AdjoinRoot.powerBasis' (sqrtAlg_monic c)).dim) := ⟨⟨0, by omega⟩⟩
    exact .of_linearEquiv (e := (AdjoinRoot.powerBasis' (sqrtAlg_monic c)).basis.repr)
  · exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)

end Cover

section Local

variable {R : Type u} [CommRing R]

/-- Local surjectivity of `Spin → GSpin/𝔾_m`: for `g ∈ GSpin(R)` with `Ns(g) = c`, the element
`t^{-1} g` lies in `Spin(R[t]/(t²-c))`, and it maps to the image of `g` in
`GSpin(S)/S^×`. -/
theorem exists_spin_lift (g : CF.gspinSub R) (c : Rˣ)
    (hc : (g : CF.C R) * reverse (g : CF.C R) = algebraMap R _ (c : R)) :
    ∃ (t : (SqrtAlg (c : R))ˣ) (x : CF.spinSub (SqrtAlg (c : R))),
      (t : SqrtAlg (c : R)) ^ 2 = algebraMap R _ (c : R) ∧
      (CF.gspinMap (algebraMap R (SqrtAlg (c : R))) g : CF.C (SqrtAlg (c : R))) =
        algebraMap _ _ (t : SqrtAlg (c : R)) * x ∧
      CF.spinToPGSpin _ x = QuotientGroup.mk (CF.gspinMap (algebraMap R (SqrtAlg (c : R))) g) := by
  set S := SqrtAlg (c : R)
  set τ := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (c : R))
  have hτ : τ ^ 2 = algebraMap R S c := sqrtAlg_root_sq _
  have hτi : τ * (τ * algebraMap R S ((c⁻¹ : Rˣ) : R)) = 1 := by
    rw [← mul_assoc, ← pow_two, hτ, ← map_mul, Units.mul_inv, map_one]
  set t : Sˣ := Units.mkOfMulEqOne τ _ hτi
  set g' := CF.gspinMap (algebraMap R S) g
  have hg' : (g' : CF.C S) * reverse (g' : CF.C S) = algebraMap S _ (τ ^ 2) := by
    change CF.Fm _ _ * reverse (CF.Fm _ _) = _
    rw [← CF.Fm_reverse, ← map_mul, hc, CF.Fm_algebraMap, hτ]
  have hs : ((t⁻¹ : Sˣ) : S) * ((t⁻¹ : Sˣ) : S) * τ ^ 2 = 1 := by
    have : ((t⁻¹ : Sˣ) : S) * τ = 1 := Units.inv_mul t
    calc ((t⁻¹ : Sˣ) : S) * ((t⁻¹ : Sˣ) : S) * τ ^ 2
        = (((t⁻¹ : Sˣ) : S) * τ) * (((t⁻¹ : Sˣ) : S) * τ) := by ring
      _ = 1 := by rw [this, one_mul]
  set x : CF.spinSub S := ⟨((t⁻¹ : Sˣ) : S) • (g' : CF.C S), CF.smul_mem_glgSpin g'.2 hg' hs⟩
  have hgx : (g' : CF.C S) = algebraMap _ _ (t : S) * x := by
    change _ = _ * (((t⁻¹ : Sˣ) : S) • (g' : CF.C S))
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  refine ⟨t, x, hτ, hgx, ?_⟩
  have : g' = CF.scalarHom S t * CF.spinToGSpin S x := Subtype.ext hgx
  have h1 : ((CF.scalarHom S t : CF.gspinSub S) : CF.PGSpin S) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨t, rfl⟩
  rw [this, QuotientGroup.mk_mul, h1, one_mul]
  rfl

end Local

section IntPoints

variable (CF : CliffFamily.{0})

/-- `μ₂(ℤ) = ℤ^× = {±1}`. -/
theorem rootsOfUnity_two_int (ζ : ℤˣ) : ζ ∈ rootsOfUnity 2 ℤ :=
  (mem_rootsOfUnity _ _).2 (Int.units_sq ζ)

/-- The scalars of `GSpin(ℤ)` are `ℤ^× = {±1}`. -/
theorem mem_scalars_int_iff (g : CF.gspinSub ℤ) :
    g ∈ CF.scalars ℤ ↔ (g : CF.C ℤ) = 1 ∨ (g : CF.C ℤ) = -1 := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases Int.units_eq_one_or c with rfl | rfl
    · left; simp [scalarHom]
    · right; simp [scalarHom]
  · rintro (h | h)
    · exact ⟨1, Subtype.ext (by simp [scalarHom, h])⟩
    · exact ⟨-1, Subtype.ext (by simp [scalarHom, h])⟩

end IntPoints

end CliffFamily

section GL2

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The group `GSpin_Q(ℤ)` (the generic instance is not found through the reducible `CFQ`). -/
instance gspinQGroup : Group ((CFQ.{0} M).gspinSub ℤ) := CliffFamily.gspinSub.group (CFQ.{0} M)

instance scalarsQ_normal : ((CFQ.{0} M).scalars ℤ).Normal := CliffFamily.scalars_normal _

/-- `ψ : GL₂(Clf(q_ℤ)) ≅ GSpin_Q(ℤ)` (`lem:gl-is-group`), with target `gspinSub`. -/
def gl2EquivGSpinInt : glgGL2Submonoid (qR M ℤ) ≃* (CFQ.{0} M).gspinSub ℤ :=
  (glgGL2EquivGSpin (qR M ℤ)).trans (MulEquiv.submonoidCongr (Submonoid.ext fun _ => Iff.rfl))

/-- The subgroup `{±1} ⊆ GL₂(Clf(q_ℤ))`, as the preimage of the scalars of `GSpin_Q(ℤ)`. -/
def gl2Scalars : Subgroup (glgGL2Submonoid (qR M ℤ)) :=
  ((CFQ.{0} M).scalars ℤ).comap (gl2EquivGSpinInt M : glgGL2Submonoid (qR M ℤ) →* _)

theorem mem_gl2Scalars_iff (A : glgGL2Submonoid (qR M ℤ)) :
    A ∈ gl2Scalars M ↔ A.1 = 1 ∨ A.1 = -1 := by
  rw [gl2Scalars, Subgroup.mem_comap, CliffFamily.mem_scalars_int_iff]
  change glgPsiC _ A.1 = 1 ∨ glgPsiC _ A.1 = -1 ↔ _
  have h1 : glgPsiC (qR M ℤ) 1 = 1 := glgPsiC_one
  have hm : glgPsiC (qR M ℤ) (-1) = -1 := by
    have := glgPsiC_algebraMap (q := qR M ℤ) (-1)
    simpa using this
  rw [← hm, ← h1, glgPsiC_injective.eq_iff, glgPsiC_injective.eq_iff]

instance gl2Scalars_normal : (gl2Scalars M).Normal := Subgroup.normal_comap _

/-- `GL₂(Λ)/{±1} ≅ GSpin_Q(ℤ)/ℤ^×`, `Λ = Clf(q_ℤ)`. -/
def gl2ModSignEquivPGSpinInt :
    glgGL2Submonoid (qR M ℤ) ⧸ gl2Scalars M ≃* (CFQ.{0} M).PGSpin ℤ :=
  QuotientGroup.congr _ _ (gl2EquivGSpinInt M)
    (Subgroup.map_comap_eq_self_of_surjective (gl2EquivGSpinInt M).surjective _)

end GL2

section Main

/-- `thm:short-exact-sequence` (theorem at line 3784 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`), the part that holds on
`R`-points, for every commutative ring `R`:

  "The scalars `μ₂ ⊂ Spin_q` form a central closed subgroup scheme, the fppf quotient sheaf
  `PSpin_q = Spin_q/μ₂` is represented by an affine group scheme over `ℤ`, and we have the
  following exact sequence of sheaves of groups on the big fppf site of `Spec(ℤ)`.
  `1 → μ₂ → Spin_q → PSpin_q → 1`. The morphism `π : Spin_q → O_q`, `u ↦ π_u`, where
  `π_u(x) = uxu^*` on imaginary Clifford vectors `x`, factors through a morphism of
  `ℤ`-group schemes `π̄ : PSpin_q → O_q`. Moreover, the inclusion `Spin_q ⊂ GSpin_q` induces
  an isomorphism `PSpin_q ≅ GSpin_q/𝔾_m`, and `PSpin_q(R) = GSpin_q(R)/R^×` for every
  commutative ring `R` with `Pic(R) = 0`. In particular `PSpin_q(ℤ) = GSpin_q(ℤ)/{±1}`."

Conjuncts, for a family `CF` of free quadratic spaces (for `q` itself take `CF = CFq M`, which
covers every form over `ℤ` on `ℤ^m`; `CFQ M` is the big form `Q`):
1. `μ₂(R) → Spin(R)`, `ζ ↦ ζ·1`, is injective (`μ₂ → Spin_q` is a monomorphism);
2. its image is central;
3. its image is cut out of `Spin(R)` by the vanishing of all non-scalar coordinates `x_S`,
   `S ≠ ∅` (closed subscheme);
4. a scalar `r` lies in `Spin(R)` iff `r² = 1` (proof, second paragraph);
5. the kernel of `Spin(R) → GSpin(R)/R^×` is `μ₂(R)`;
6. the induced map `Spin(R)/μ₂(R) → GSpin(R)/R^×` is injective;
7. `π_{ζu} = π_u` for `ζ ∈ μ₂(R)`: `π` is constant on `μ₂`-cosets;
8. local surjectivity of `Spin → GSpin/𝔾_m`: for `g ∈ GSpin(R)` with `Ns(g) = gg^* = c`,
   there are a unit `t` of `S = R[t]/(t²-c)` with `t² = c` and `u = t^{-1} g ∈ Spin(S)` with
   the same image as `g` in `GSpin(S)/S^×` (`sqrtAlg_fppf`: `S` is free of rank 2, faithfully
   flat and finitely presented over `R`, so `Spec S → Spec R` is an fppf covering).

Divergences / not formalized (PARTIAL). The sheaf-level statements are not formalized:
`PSpin_q` here is the *presheaf* quotient `R ↦ Spin(R)/μ₂(R)`, and `GSpin/𝔾_m` the presheaf
`R ↦ GSpin(R)/R^×` (`PGSpin`). Missing infrastructure: (a) the big fppf site of `Spec ℤ` as a
site on affine schemes / `CommRingCatᵒᵖ` with fppf sheafification of group presheaves (Mathlib
has only `AlgebraicGeometry.Scheme.fppfTopology` on `Scheme`); (b) the quotient of an affine
scheme by a finite locally free equivalence relation (Stacks Tag 03BM), for representability of
`PSpin_q` and the identity `Spin ×_{PSpin} Spin = μ₂ × Spin`; (c) `H¹_fppf(X, 𝔾_m) = Pic X`
(Stacks Tag 03P8) and `𝔾_m`-torsors, for `PSpin_q(R) = GSpin_q(R)/R^×` when `Pic R = 0`.
Conjuncts 6 and 8 are exactly the presheaf inputs of the paper's proof that
`Spin_q/μ₂ → GSpin_q/𝔾_m` is injective and surjective as fppf sheaves. For `π̄` only the
constancy on cosets is proved; that `π_u ∈ O_q` and the factorization as a morphism of
schemes are not. Sign convention: the paper's `Clf(q)` is `CliffordAlgebra (-q)`. -/
theorem thm_short_exact_sequence_points (CF : CliffFamily.{u}) (R : Type u) [CommRing R] :
    Function.Injective (CF.muTwo R) ∧
    (∀ ζ x, CF.muTwo R ζ * x = x * CF.muTwo R ζ) ∧
    (∀ x : CF.spinSub R, x ∈ (CF.muTwo R).range ↔ ∀ s, s ≠ ∅ → CF.coord R x s = 0) ∧
    (∀ r : R, algebraMap R (CF.C R) r ∈ glgSpin (CF.Q R) ↔ r * r = 1) ∧
    (CF.spinToPGSpin R).ker = (CF.muTwo R).range ∧
    Function.Injective (CF.pspinToPGSpin R) ∧
    (∀ ζ (x : CF.spinSub R) (v : CF.C R),
      ((CF.muTwo R ζ * x : CF.spinSub R) : CF.C R) * v *
          reverse ((CF.muTwo R ζ * x : CF.spinSub R) : CF.C R) =
        (x : CF.C R) * v * reverse (x : CF.C R)) ∧
    (∀ (g : CF.gspinSub R) (c : Rˣ),
      (g : CF.C R) * reverse (g : CF.C R) = algebraMap R _ (c : R) →
      ∃ (t : (CliffFamily.SqrtAlg (c : R))ˣ) (x : CF.spinSub (CliffFamily.SqrtAlg (c : R))),
        (t : CliffFamily.SqrtAlg (c : R)) ^ 2 = algebraMap R _ (c : R) ∧
        (CF.gspinMap (algebraMap R (CliffFamily.SqrtAlg (c : R))) g :
            CF.C (CliffFamily.SqrtAlg (c : R))) =
          algebraMap _ _ (t : CliffFamily.SqrtAlg (c : R)) * x ∧
        CF.spinToPGSpin _ x =
          QuotientGroup.mk (CF.gspinMap (algebraMap R (CliffFamily.SqrtAlg (c : R))) g)) :=
  ⟨CF.muTwo_injective, CF.muTwo_central, CF.mem_range_muTwo_iff, CF.scalar_mem_glgSpin_iff,
    CF.ker_spinToPGSpin, CF.pspinToPGSpin_injective, CF.conj_muTwo,
    fun g c hc => CF.exists_spin_lift g c hc⟩

/-- `thm:short-exact-sequence`, last sentence, and the identification
`GSpin_Q(ℤ)/{±1} ≅ GL₂(Λ)/{±1}` (`Λ = Clf(q_ℤ)`) used with it in `sec:arithmeticity`
(line 4539): `μ₂(ℤ) = ℤ^×`, the scalars of `GSpin_Q(ℤ)` are `{±1}`, those of `GL₂(Λ)` (the
preimage under `ψ`) are `{±1}`, and `ψ` induces `GL₂(Λ)/{±1} ≅ GSpin_Q(ℤ)/{±1}`.

Divergence: `PSpin_Q(ℤ)` itself (the value of the fppf quotient sheaf) is not available (see
`thm_short_exact_sequence_points`); the identification `PSpin_Q(ℤ) = GSpin_Q(ℤ)/{±1}`, which
uses `Pic(ℤ) = 0` and Stacks Tag 03P8, is not formalized. What is proved is the right-hand side
`GSpin_Q(ℤ)/ℤ^×` and its isomorphism with `GL₂(Λ)/{±1}`. -/
theorem thm_short_exact_sequence_int {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (∀ ζ : ℤˣ, ζ ∈ rootsOfUnity 2 ℤ) ∧
    (∀ g : (CFQ.{0} M).gspinSub ℤ, g ∈ (CFQ.{0} M).scalars ℤ ↔
      (g : (CFQ.{0} M).C ℤ) = 1 ∨ (g : (CFQ.{0} M).C ℤ) = -1) ∧
    (∀ A : glgGL2Submonoid (qR M ℤ), A ∈ gl2Scalars M ↔ A.1 = 1 ∨ A.1 = -1) ∧
    Nonempty (glgGL2Submonoid (qR M ℤ) ⧸ gl2Scalars M ≃* (CFQ.{0} M).PGSpin ℤ) :=
  ⟨CliffFamily.rootsOfUnity_two_int, (CFQ.{0} M).mem_scalars_int_iff, mem_gl2Scalars_iff M,
    ⟨gl2ModSignEquivPGSpinInt M⟩⟩

end Main

end CliffAuto.Representability

