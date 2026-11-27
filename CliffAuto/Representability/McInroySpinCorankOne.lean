import CliffAuto.Representability.McInroySpinDegenerate
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# `thm:mcinroy-correction`, Conrad clause, corank 1: a normal unipotent subgroup of `Spin_Q`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (label line 788, statement lines 789-790):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

**This file is a PROXY. It does not formalize Conrad's definition and does not prove the
blocked row.** Conrad's spin group of a non-degenerate quadratic space is not in Mathlib. What
is proved is the structural reason, in the generic case where the polar radical of
`Q_{𝔽_p}` is a single line `⟨r⟩` (corank 1), that `Spin_Q(𝔽_p)` does not look like the spin
group of a non-degenerate space: the elements `g_w = 1 + ι(r)ι(w)` (`w ∈ V`) form a
nontrivial unipotent subgroup that is normalized by all of `Spin_Q(𝔽_p)`. Its counterpart
on the group-scheme side (the functor `R ↦ {g_w : w ∈ V_R}` is a normal unipotent subgroup
scheme, so `Spin_Q ⊗ 𝔽_p` is not reductive) is NOT formalized here, nor is any finite group
theory statement saying that the abstract group `Spin_Q(𝔽_p)` is not isomorphic to the
`𝔽_p`-points of a spin group of a non-degenerate space.

Item 27 (`McInroySpinDegenerate`) records that in corank 1 the kernel of the vector action is
expected to be exactly `{±1}`, so the kernel is not the distinguishing feature there; this file
supplies the corank 1 replacement (task option (B)). Option (A) (the kernel is `{±1}` in
corank 1) is NOT formalized.

Conventions: as in `McInroySpinDegenerate`, `Q = bigQ M = x^2 - yz + q_M`, the paper's
`Clf(Q_{𝔽_p})` is `CliffordAlgebra (Qp M p)` with `Qp M p = -Q_{𝔽_p}`, `Spin_Q(𝔽_p)` is
`glgSpin (Qp M p)` (`defn:spin`), and `d_1⋯d_{n-1}` is read as `det(M + Mᵀ)`. The adjoint
`a^*` is `reverse a`.

## Results

General (field `K`, `2` invertible, `V` finite-dimensional, `r` a radical vector of the polar
form, and every radical vector a multiple of `r`):
* `reverse_mul_self_of_mem_glgSpin`: `h^* h = 1` for `h ∈ glgSpin`, so `h^{-1} = h^*`.
* `exists_vecAction`: `h ∈ glgSpin` acts on `V` by a bijective linear `φ_h`,
  `h ι(v) h^* = ι(φ_h v)`.
* `conj_gElt`: for `h ∈ glgSpin`, `h g_w h^* = g_{c • φ_h w}`, where `φ_h r = c • r`
  (`φ_h` preserves the polar form, hence the radical line).
* `gElt_eq_one_iff`: `g_w = 1 ↔ w ∈ K ∙ r`, so `w ↦ g_w` induces `V/⟨r⟩ ≅ {g_w}`.
* `unipotentSubgroup` (the image of `gUnitHom : Multiplicative V →* (Clf)ˣ`), with
  `unipotentSubgroup_normalized`: `u U u⁻¹ ⊆ U` for every unit `u` with `↑u ∈ glgSpin`.

For `Q_{𝔽_p}`, `p` odd, `(M + Mᵀ) mod p` of corank exactly 1 with null vector `u`
(`r = ((u,(0,0)),0)`):
* `radical_Qp_iff`: the polar radical of `Qp M p` is exactly `𝔽_p ∙ r`.
* `mcinroy_spin_corank_one`: the elementwise statement (homomorphism, membership in
  `Spin_Q(𝔽_p)`, kernel `𝔽_p ∙ r`, a nontrivial element, `(g_w - 1)^2 = 0`, and normality).
* `mcinroy_spin_corank_one_subgroup`: the subgroup statement: `U ≠ ⊥`, `U ⊆ Spin_Q(𝔽_p)`,
  `U` unipotent, `U` normalized by `Spin_Q(𝔽_p)`.

## Divergences

* Proxy only; see above. Conrad's notion is not formalized.
* "Corank 1" is the hypothesis `hcorank`: every null vector of `(M + Mᵀ) mod p` is a multiple of
  `u`. Higher corank is covered by `McInroySpinDegenerate.mcinroy_spin_kernel`.
* `p = 2` is excluded (`2` must be invertible).
* `Spin_Q(𝔽_p)` is not packaged as a group here; normality is stated as "normalized by every
  unit lying in `glgSpin`", which is the same thing because every element of `glgSpin` is a unit
  with inverse `reverse h` (`reverse_mul_self_of_mem_glgSpin`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 33) on 2026-11-13, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.McInroySpinCorankOne

open CliffAuto.Representability.McInroySpinDegenerate

section Units

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {r : V}
  (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)

-- `gUnit`, `gUnitHom`, `unipotentSubgroup` follow the uncompiled draft
-- `CliffAuto/Representability/McInroyUnipotentSubgroup.lean.pending`.

/-- The unipotent `g_w` is a unit with inverse `g_{-w}`. -/
noncomputable def gUnit (w : V) : (CliffordAlgebra Q)ˣ where
  val := gElt Q r w
  inv := gElt Q r (-w)
  val_inv := by rw [gElt_mul hr h0, add_neg_cancel, gElt_zero]
  inv_val := by rw [gElt_mul hr h0, neg_add_cancel, gElt_zero]

/-- `w ↦ g_w` is a homomorphism from `(V, +)`. -/
noncomputable def gUnitHom : Multiplicative V →* (CliffordAlgebra Q)ˣ where
  toFun w := gUnit hr h0 (Multiplicative.toAdd w)
  map_one' := Units.ext (gElt_zero (Q := Q) r)
  map_mul' w w' := Units.ext (gElt_mul hr h0 (Multiplicative.toAdd w)
    (Multiplicative.toAdd w')).symm

/-- The subgroup `{g_w : w ∈ V}` of the units of the Clifford algebra. -/
noncomputable def unipotentSubgroup : Subgroup (CliffordAlgebra Q)ˣ :=
  (gUnitHom hr h0).range

theorem mem_unipotentSubgroup {x : (CliffordAlgebra Q)ˣ} :
    x ∈ unipotentSubgroup hr h0 ↔ ∃ w, (x : CliffordAlgebra Q) = gElt Q r w := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨Multiplicative.toAdd w, rfl⟩
  · rintro ⟨w, hw⟩; exact ⟨Multiplicative.ofAdd w, Units.ext hw.symm⟩

theorem unipotentSubgroup_unipotent {x : (CliffordAlgebra Q)ˣ}
    (hx : x ∈ unipotentSubgroup hr h0) :
    ((x : CliffordAlgebra Q) - 1) * ((x : CliffordAlgebra Q) - 1) = 0 := by
  obtain ⟨w, hw⟩ := (mem_unipotentSubgroup hr h0).1 hx
  rw [hw]; simp only [gElt, add_sub_cancel_left]; exact z_mul_z hr h0 _ _

theorem unipotentSubgroup_subset_glgSpin {x : (CliffordAlgebra Q)ˣ}
    (hx : x ∈ unipotentSubgroup hr h0) : (x : CliffordAlgebra Q) ∈ glgSpin Q := by
  obtain ⟨w, hw⟩ := (mem_unipotentSubgroup hr h0).1 hx
  rw [hw]; exact gElt_mem_glgSpin hr h0 w

end Units

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- Kernel of `w ↦ g_w`: `g_w = 1` iff `w ∈ K ∙ r`. -/
theorem gElt_eq_one_iff {r : V} (hr0 : r ≠ 0) (h0 : Q r = 0) (w : V) :
    gElt Q r w = 1 ↔ w ∈ K ∙ r := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨f, hf2, hf1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have hf1' : f r = 0 := by
      have : f r ∈ (K ∙ r).map f :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self r)
      rwa [hf1, Submodule.mem_bot] at this
    obtain ⟨d, hd⟩ : ∃ d : Module.Dual K V, d r ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hr0 ((Module.forall_dual_apply_eq_zero_iff K r).1 hcon)
    exact (gElt_ne_one_and_ne_neg_one (Q := Q) d f hd hf1' hf2).1 h
  · intro hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [gElt, map_smul, mul_smul_comm, ι_radical_sq h0, smul_zero, add_zero]

variable [FiniteDimensional K V]

omit [Invertible (2 : K)] in
/-- Every `h ∈ glgSpin` is a unit with inverse `h^* = reverse h`. -/
theorem reverse_mul_self_of_mem_glgSpin {h : CliffordAlgebra Q} (hh : h ∈ glgSpin Q) :
    reverse h * h = 1 := by
  have := glg_cliffordAlgebra_finite (Qm := Q)
  exact mul_eq_one_symm_of_finite (R := K) hh.2.2.1

omit [Invertible (2 : K)] in
theorem conj_mul_conj {h : CliffordAlgebra Q} (hh : h ∈ glgSpin Q) (x y : CliffordAlgebra Q) :
    h * x * reverse h * (h * y * reverse h) = h * (x * y) * reverse h := by
  have h2 := reverse_mul_self_of_mem_glgSpin hh
  calc h * x * reverse h * (h * y * reverse h) = h * x * (reverse h * h) * y * reverse h := by
        simp only [mul_assoc]
    _ = h * (x * y) * reverse h := by rw [h2, mul_one, mul_assoc h x y]

/-- The vector action of `h ∈ glgSpin`: a bijective linear `φ` with `h ι(v) h^* = ι(φ v)`. -/
theorem exists_vecAction {h : CliffordAlgebra Q} (hh : h ∈ glgSpin Q) :
    ∃ φ : V →ₗ[K] V, Function.Bijective φ ∧ ∀ v, h * ι Q v * reverse h = ι Q (φ v) := by
  have hW := hh.2.2.2
  have h2 := reverse_mul_self_of_mem_glgSpin hh
  let T : V →ₗ[K] CliffordAlgebra Q :=
    (LinearMap.mulRight K (reverse h)) ∘ₗ (LinearMap.mulLeft K h) ∘ₗ ι Q
  have hT : ∀ v, T v ∈ LinearMap.range (ι Q) := fun v => hW _ ⟨v, rfl⟩
  let e := LinearEquiv.ofInjective (ι Q) (ι_injective Q)
  let φ : V →ₗ[K] V := e.symm.toLinearMap ∘ₗ T.codRestrict _ hT
  have hφ : ∀ v, ι Q (φ v) = h * ι Q v * reverse h := by
    intro v
    have h3 : e (φ v) = ⟨T v, hT v⟩ := e.apply_symm_apply _
    have h4 := congrArg Subtype.val h3
    rw [LinearEquiv.ofInjective_apply] at h4
    exact h4
  have hinj : Function.Injective φ := by
    intro a b hab
    have hc : ∀ x : V, reverse h * ι Q (φ x) * h = ι Q x := by
      intro x
      rw [hφ]
      calc reverse h * (h * ι Q x * reverse h) * h
          = (reverse h * h) * ι Q x * (reverse h * h) := by simp only [mul_assoc]
        _ = ι Q x := by rw [h2, one_mul, mul_one]
    apply ι_injective Q
    rw [← hc a, ← hc b, hab]
  exact ⟨φ, ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, fun v => (hφ v).symm⟩

/-- **Normality**: if every radical vector is a multiple of `r`, then conjugation by
`h ∈ glgSpin` maps `g_w` to some `g_{w'}`. -/
theorem conj_gElt {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r)
    {h : CliffordAlgebra Q} (hh : h ∈ glgSpin Q) (w : V) :
    ∃ w', h * gElt Q r w * reverse h = gElt Q r w' := by
  obtain ⟨φ, ⟨-, hsurj⟩, hφ⟩ := exists_vecAction hh
  have h1 := hh.2.2.1
  have hrad : ∀ m, QuadraticMap.polar Q (φ r) m = 0 := by
    intro m
    obtain ⟨m', rfl⟩ := hsurj m
    apply algebraMap_injective Q
    rw [map_zero, ← ι_mul_ι_add_swap, ← hφ, ← hφ, conj_mul_conj hh, conj_mul_conj hh,
      ← add_mul, ← mul_add, ι_mul_ι_add_swap, hr, map_zero, mul_zero, zero_mul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hline _ hrad)
  refine ⟨c • φ w, ?_⟩
  rw [gElt, mul_add, add_mul, mul_one, h1, ← conj_mul_conj hh, hφ, hφ, ← hc, gElt, map_smul,
    map_smul, smul_mul_assoc, mul_smul_comm]

/-- The subgroup `{g_w}` is normalized by every unit lying in `glgSpin`. -/
theorem unipotentSubgroup_normalized {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (h0 : Q r = 0) (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r)
    (u : (CliffordAlgebra Q)ˣ) (hu : (u : CliffordAlgebra Q) ∈ glgSpin Q)
    {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ unipotentSubgroup hr h0) :
    u * x * u⁻¹ ∈ unipotentSubgroup hr h0 := by
  obtain ⟨w, hw⟩ := (mem_unipotentSubgroup hr h0).1 hx
  have hinv : ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = reverse (u : _) :=
    Units.inv_eq_of_mul_eq_one_right hu.2.2.1
  obtain ⟨w', hw'⟩ := conj_gElt hr hline hu w
  refine (mem_unipotentSubgroup hr h0).2 ⟨w', ?_⟩
  rw [Units.val_mul, Units.val_mul, hinv, hw, hw']

end Field

section BigQ

open CliffAuto.Intro CliffAuto.Representability.McInroyDegenerate Matrix

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (p : ℕ) [Fact p.Prime]

/-- For `p` odd and `(M + Mᵀ) mod p` of corank 1 with null vector `u`, the polar radical of
`Qp M p` is exactly the line spanned by `r = ((u, (0, 0)), 0)`. -/
theorem radical_Qp_iff (hp2 : p ≠ 2) {u : Fin m → ZMod p}
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0)
    (hcorank : ∀ v, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 → v ∈ ZMod p ∙ u)
    (s : Wp (m := m) p) :
    (∀ v, QuadraticMap.polar (Qp M p) s v = 0) ↔ s ∈ ZMod p ∙ rVec p u := by
  constructor
  · intro hs
    obtain ⟨⟨x, y, z⟩, t⟩ := s
    have e1 := hs ((0, (0, 0)), 1)
    have e2 := hs ((0, (1, 0)), 0)
    have e3 := hs ((0, (0, 1)), 0)
    simp only [polar_Qp, polar_bigQ, polar_qR, neg_eq_zero] at e1 e2 e3
    simp at e1 e2 e3
    have ht : t = 0 := e1.resolve_left (two_ne_zero_zmod p hp2)
    have hx : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ x = 0 := by
      funext j
      have e4 := hs ((Pi.single j 1, (0, 0)), 0)
      simp only [polar_Qp, polar_bigQ, polar_qR, neg_eq_zero] at e4
      simpa using e4
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hcorank x hx)
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    subst ht; subst e2; subst e3
    simp [rVec]
  · intro hs v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [QuadraticMap.polar_smul_left, rVec_radical M p hu, smul_zero]

/-- **`thm:mcinroy-correction`, proxy for the Conrad clause, corank 1 (elementwise form).**
For `p` odd and `(M + Mᵀ) mod p` of corank exactly 1 with null vector `u`, put
`r = ((u,(0,0)),0)`. Then the radical of `Q_{𝔽_p}` is `𝔽_p ∙ r`, and the elements
`g_w = 1 + ι(r)ι(w)` of `Spin_Q(𝔽_p)` satisfy `g_w g_{w'} = g_{w+w'}`, `g_w = 1 ↔ w ∈ 𝔽_p ∙ r`,
`(g_w - 1)^2 = 0`, some `g_w ≠ 1`, and every `h ∈ Spin_Q(𝔽_p)` is invertible with inverse
`h^*` and conjugates each `g_w` to some `g_{w'}`. This is a proxy, NOT Conrad's definition. -/
theorem mcinroy_spin_corank_one (hp2 : p ≠ 2) {u : Fin m → ZMod p} (hu0 : u ≠ 0)
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0)
    (hcorank : ∀ v, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 → v ∈ ZMod p ∙ u) :
    (∀ s, (∀ v, QuadraticMap.polar (Qp M p) s v = 0) ↔ s ∈ ZMod p ∙ rVec p u) ∧
    (∀ w w', gElt (Qp M p) (rVec p u) w * gElt (Qp M p) (rVec p u) w' =
      gElt (Qp M p) (rVec p u) (w + w')) ∧
    (∀ w, gElt (Qp M p) (rVec p u) w ∈ glgSpin (Qp M p)) ∧
    (∀ w, gElt (Qp M p) (rVec p u) w = 1 ↔ w ∈ ZMod p ∙ rVec p u) ∧
    gElt (Qp M p) (rVec p u) (wVec p) ≠ 1 ∧
    (∀ w, (gElt (Qp M p) (rVec p u) w - 1) * (gElt (Qp M p) (rVec p u) w - 1) = 0) ∧
    (∀ h ∈ glgSpin (Qp M p), reverse h * h = 1 ∧
      ∀ w, ∃ w', h * gElt (Qp M p) (rVec p u) w * reverse h = gElt (Qp M p) (rVec p u) w') := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  have hr := rVec_radical M p hu
  have h0 := Qp_rVec M p hp2 hu
  have hr0 : rVec p u ≠ 0 := fun h => hu0 (congrArg (fun v => v.1.1) h)
  have hline := radical_Qp_iff M p hp2 hu hcorank
  refine ⟨hline, gElt_mul hr h0, gElt_mem_glgSpin hr h0, gElt_eq_one_iff hr0 h0, ?_, ?_, ?_⟩
  · intro h
    have hw := (gElt_eq_one_iff hr0 h0 _).1 h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    have := congrArg (fun v : Wp (m := m) p => v.2) hc
    simp [rVec, wVec] at this
  · intro w; simp only [gElt, add_sub_cancel_left]; exact z_mul_z hr h0 _ _
  · intro h hh
    exact ⟨reverse_mul_self_of_mem_glgSpin hh,
      fun w => conj_gElt hr (fun s hs => (hline s).1 hs) hh w⟩

/-- **`thm:mcinroy-correction`, proxy for the Conrad clause, corank 1 (subgroup form).**
Under the hypotheses of `mcinroy_spin_corank_one`, `U = {g_w : w ∈ V}` is a nontrivial
subgroup of the units of `Clf(Q_{𝔽_p})`, contained in `Spin_Q(𝔽_p)`, consisting of unipotent
elements, and normalized by every element of `Spin_Q(𝔽_p)`. A normal unipotent subgroup of this
kind does not occur for the spin group of a non-degenerate space (which is reductive); the
reductivity comparison itself is NOT formalized. -/
theorem mcinroy_spin_corank_one_subgroup (hp2 : p ≠ 2) {u : Fin m → ZMod p} (hu0 : u ≠ 0)
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0)
    (hcorank : ∀ v, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 → v ∈ ZMod p ∙ u) :
    ∃ U : Subgroup (CliffordAlgebra (Qp M p))ˣ, U ≠ ⊥ ∧
      (∀ x ∈ U, (x : CliffordAlgebra (Qp M p)) ∈ glgSpin (Qp M p)) ∧
      (∀ x ∈ U, ((x : CliffordAlgebra (Qp M p)) - 1) * ((x : CliffordAlgebra (Qp M p)) - 1) = 0) ∧
      (∀ g : (CliffordAlgebra (Qp M p))ˣ, (g : CliffordAlgebra (Qp M p)) ∈ glgSpin (Qp M p) →
        ∀ x ∈ U, g * x * g⁻¹ ∈ U) := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  have hr := rVec_radical M p hu
  have h0 := Qp_rVec M p hp2 hu
  obtain ⟨-, -, -, -, hne, -, -⟩ := mcinroy_spin_corank_one M p hp2 hu0 hu hcorank
  have hline := radical_Qp_iff M p hp2 hu hcorank
  refine ⟨unipotentSubgroup hr h0, ?_, fun x hx => unipotentSubgroup_subset_glgSpin hr h0 hx,
    fun x hx => unipotentSubgroup_unipotent hr h0 hx,
    fun g hg x hx => unipotentSubgroup_normalized hr h0 (fun s hs => (hline s).1 hs) g hg hx⟩
  intro hbot
  have hmem : gUnit hr h0 (wVec p) ∈ unipotentSubgroup hr h0 :=
    (mem_unipotentSubgroup hr h0).2 ⟨wVec p, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hne (congrArg Units.val hmem)

end BigQ

end CliffAuto.Representability.McInroySpinCorankOne
