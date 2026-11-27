import CliffAuto.BlackBox.HomogeneousSpace
import CliffAuto.Mobius.IsometriesRiemannian
import CliffAuto.Representability.SpinKCompact
import TauCeti.Geometry.Lie.Subgroup.Embedded
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# `T:symmetric-space-clifford`, `thm:h-as-sym-space`: `ℋ^{n+1} ≅ G/K` as manifolds

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`: `T:symmetric-space-clifford` (line 3973, "As symmetric spaces we have
`ℋ^{n+1} ≅ SL_2(C_n)/SU_2(C_n)`") and `thm:h-as-sym-space` (line 3999,
"`ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup").
`Representability/SymSpace.lean` proved the algebraic content (transitivity, stabilizers,
equivariant bijections of `G`-sets). This file adds the Lie-theoretic and topological content.

## Proved unconditionally

* `sl2U`, `spinU`: `SL_2(C_n)` and `Spin_Q(ℝ)` as subgroups of the unit groups of the
  finite-dimensional normed algebras `M_2(C_n)` and `Clf(Q)` (`mem_sl2U`, `mem_spinU`: they are
  exactly the manuscript's groups `glgSL2`, `glgSpinSubmonoid`); both are closed
  (`isClosed_sl2U`, `isClosed_spinU`), hence embedded Lie subgroups by Tau Ceti's closed-subgroup
  theorem (`sl2U_isEmbeddedLieSubgroup`, `spinU_isEmbeddedLieSubgroup`); `sl2Data`, `spinData`
  install the resulting Lie group structures (`instLieGroupSL2`, `instLieGroupSpin`).
* `actF`, `smul_val`: the action `g · x = Φ(g Φ^{-1}(x) g^†)` in coordinates, and
  `contDiffAt_actF`: it is smooth on an open set containing all relevant points.
* `contMDiff_sl2U_smul`, `contMDiff_spinU_smul`: the actions on Tau Ceti's
  `UpperHalfSpace ℝⁿ` (`= ℋ^{n+1}` via `IsometriesRiemannian.hypHomeo`) are smooth, jointly in
  `(g, x)`; they are transitive, with stabilizers of `i_n` equal to `su2U` (`= SU_2(C_n)`) and
  `KU` (`= ψ(SU_2(C_n))`, the centralizer of `u`, `mem_KU_iff`); `smul_eq_sl2Hom`: the action
  is the Möbius isometry action of `IsometriesRiemannian`.
* `sl2_quotient_homeomorph`, `spin_quotient_homeomorph`: the orbit maps induce
  equivariant homeomorphisms `SL_2(C_n)/SU_2(C_n) ≃ₜ ℋ^{n+1}` and `Spin_Q(ℝ)/K ≃ₜ ℋ^{n+1}`
  (quotient topology of the subspace topology), via the continuous section
  `x ↦ (√ζ, z/√ζ; 0, 1/√ζ)` (`homeoOfSection`).

## Proved from black boxes (`BlackBox/HomogeneousSpace.lean`)

* `T_symmetric_space_clifford_manifold`, `thm_h_as_sym_space_manifold` (from
  `HomogeneousSpaceManifold` and `OrbitTheorem`): the quotients are smooth manifolds with smooth
  projection, and the orbit maps are diffeomorphisms onto `UpperHalfSpace ℝⁿ`.
* `symmetric_space_isometric_action` (from `UpperHalfSpaceSymmetric`): `ℋ^{n+1}` is a
  Riemannian symmetric space on which both groups act transitively by isometries with the stated
  stabilizers.

## Divergences / not formalized

* The printed proofs go through `E:symmetric-space-classic` and `O_{1,n+1}(ℝ)°`; here the
  action of `SL_2(C_n)` (and of `Spin_Q(ℝ)` through `ψ^{-1}`) is used directly.
* `G/K` is not given its own Riemannian metric; "as symmetric spaces" is read as: `ℋ^{n+1}` is a
  symmetric space and `G` acts transitively by isometries with stabilizer `K` at `i_n`, so the
  diffeomorphism `G/K ≅ ℋ^{n+1}` transports the structure.
* Maximal compactness of `SU_2(C_n)` and `K` is proved in `SymSpaceMaxCompact`/`SpinKCompact` for
  the module topology of `M_2(C_n)`, `Clf(Q)`; this file uses the norm topology (equal to it, cf.
  `topC_eq`), and the transfer of maximal compactness to `sl2U`, `spinU` is not written out.
* `K = Spin_{n+1}(ℝ)` is identified only as the centralizer of `u` (as in `SymSpace`).
* Conventions: `n = p + 1`; `C_n = C p`; the norm on `C_n` is `normedRingC`, on `M_2(C_n)` the
  `L^∞` operator norm, on `Clf(Q)` the left-regular-representation norm (all norms agree up to
  equivalence; only the topology and smooth structure are used).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 67) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Representability.SymSpaceManifold

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Representability.SymSpace
open CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684
open scoped Manifold ContDiff

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)

/-! ### Comparison of the module topology `topC` with the norm topology on `C_n` -/

theorem topC_eq (p : ℕ) :
    SymSpaceMaxCompact.topC p = (normedRingC p).toUniformSpace.toTopologicalSpace := by
  let _ : NormedRing (C p) := normedRingC p
  let _ : NormedAlgebra ℝ (C p) := normedAlgebraC p
  have : IsModuleTopology ℝ (C p) := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ)
  exact (eq_moduleTopology ℝ (C p)).symm

theorem isClosed_glgSL2_norm :
    @IsClosed M₂ (@instTopologicalSpaceMatrix (Fin 2) (Fin 2) (C p)
      (normedRingC p).toUniformSpace.toTopologicalSpace) (glgSL2 (Q p)) := by
  have h := SymSpaceMaxCompact.isClosed_glgSL2 (p := p)
  rw [topC_eq] at h
  exact h

attribute [local instance] normedRingC normedAlgebraC completeSpaceC

/-- The normed ring structure on `M_2(C_n)`: the `L^∞` operator norm over `normedRingC`. Its
topology is (definitionally) the product topology. -/
@[instance_reducible] def normedRingM (p : ℕ) : NormedRing (Matrix (Fin 2) (Fin 2) (C p)) :=
  Matrix.linftyOpNormedRing
attribute [local instance] normedRingM
@[instance_reducible] def normedAlgebraM (p : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) (C p)) :=
  Matrix.linftyOpNormedAlgebra
attribute [local instance] normedAlgebraM

theorem completeSpaceM (p : ℕ) : CompleteSpace (Matrix (Fin 2) (Fin 2) (C p)) :=
  FiniteDimensional.complete ℝ _
attribute [local instance] completeSpaceM

-- Use the norm topology (definitionally the product topology) rather than the product instance,
-- so that the units `M_2(C_n)ˣ` get Mathlib's Lie group structure.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

theorem isClosed_glgSL2' : IsClosed (glgSL2 (Q p) : Set M₂) := isClosed_glgSL2_norm

/-! ### `SL_2(C_n)` as a closed subgroup of `M_2(C_n)ˣ` -/

variable (p) in
/-- `g ↦ mat g` as a homomorphism `SL_2(C_n) → M_2(C_n)ˣ`. -/
def toUnits : SL2 p →* M₂ˣ where
  toFun g := ⟨mat g, mat g⁻¹, by rw [← mat_mul, mul_inv_cancel]; rfl,
    by rw [← mat_mul, inv_mul_cancel]; rfl⟩
  map_one' := Units.ext rfl
  map_mul' g h := Units.ext rfl

@[simp] theorem coe_toUnits (g : SL2 p) : ((toUnits p g : M₂ˣ) : M₂) = mat g := rfl

theorem toUnits_injective : Function.Injective (toUnits p) := fun g h hgh => by
  have : mat g = mat h := congrArg Units.val hgh
  exact Subtype.ext (Subtype.ext this)

variable (p) in
/-- `SL_2(C_n) ⊂ M_2(C_n)ˣ`. -/
def sl2U : Subgroup M₂ˣ := (toUnits p).range

theorem mem_sl2U (u : M₂ˣ) : u ∈ sl2U p ↔ (u : M₂) ∈ glgSL2 (Q p) := by
  constructor
  · rintro ⟨g, rfl⟩; exact mat_mem g
  · intro h
    exact ⟨⟨⟨(u : M₂), h.1⟩, (glgSL2Subgroup_mem_iff _).2 h⟩, Units.ext rfl⟩

theorem isClosed_sl2U : IsClosed (sl2U p : Set M₂ˣ) := by
  have : (sl2U p : Set M₂ˣ) = Units.val ⁻¹' glgSL2 (Q p) := by
    ext u; exact mem_sl2U u
  rw [this]
  exact isClosed_glgSL2'.preimage Units.continuous_val

/-- **`SL_2(C_n)` is an embedded Lie subgroup of `M_2(C_n)ˣ`** (Tau Ceti's closed-subgroup
theorem). -/
theorem sl2U_isEmbeddedLieSubgroup :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, M₂)) (sl2U p) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed isClosed_sl2U

/-! ### The action of `SL_2(C_n)` on `ℋ^{n+1}` in coordinates -/

variable (p) in
/-- A linear left inverse of `vec : V_n → C_n`. -/
def vI : C p →ₗ[ℝ] E p :=
  Classical.choose ((vec p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (CliffAuto.Domains.BubbleDomain.vec_injective p)))

theorem vI_vec (y : E p) : vI p (vec p y) = y :=
  LinearMap.congr_fun (Classical.choose_spec ((vec p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (CliffAuto.Domains.BubbleDomain.vec_injective p)))) y

theorem snoc_add (a b : Fin p → ℝ) (s t : ℝ) :
    (Fin.snoc (α := fun _ => ℝ) (a + b) (s + t) : Fin (p + 1) → ℝ) =
      Fin.snoc (α := fun _ => ℝ) a s + Fin.snoc (α := fun _ => ℝ) b t := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snoc_smul (c : ℝ) (a : Fin p → ℝ) (s : ℝ) :
    (Fin.snoc (α := fun _ => ℝ) (c • a) (c • s) : Fin (p + 1) → ℝ) =
      c • Fin.snoc (α := fun _ => ℝ) a s := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

variable (p) in
/-- `(z, ζ) ↦ z + i_n ζ`, linearly (`mkPt` on `V_n × ℝ`). -/
def mkL : C p × ℝ →ₗ[ℝ] E (p + 1) where
  toFun q := ((vI p q.1).1, Fin.snoc (α := fun _ => ℝ) (vI p q.1).2 q.2)
  map_add' q r := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, snoc_add]
  map_smul' c q := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, RingHom.id_apply,
      smul_eq_mul]
    rw [← smul_eq_mul c q.2, snoc_smul]

theorem mkPt_eq {z : C p} (hz : z ∈ Vec (Q p)) (ζ : ℝ) : mkPt z ζ = mkL p (z, ζ) := by
  have h : vI p z = vcoord z := by rw [← vec_vcoord hz, vI_vec, vec_vcoord hz]
  simp only [mkPt, mkL, LinearMap.coe_mk, AddHom.coe_mk, h]

variable (p) in
/-- The Clifford adjoint `A ↦ A^†` as an `ℝ`-linear map. -/
def daggerL : M₂ →ₗ[ℝ] M₂ where
  toFun := dagger (Q p)
  map_add' A B := by ext i j; simp [dagger]
  map_smul' c A := by ext i j; simp [dagger]

variable (p) in
/-- The off-diagonal part `z ↦ (0 z; z̄ 0)`. -/
def offL : C p →ₗ[ℝ] M₂ where
  toFun z := !![0, z; bar (Q p) z, 0]
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c z := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hermMat_eq (a : ℝ) (b : C p) (c : ℝ) :
    hermMat (ι := Fin p) a b c =
      a • (!![1, 0; 0, 0] : M₂) + offL p b + c • (!![0, 0; 0, 1] : M₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMat, offL, Algebra.algebraMap_eq_smul_one] <;>
    rfl

/-- The point `Φ(B)` of a Hermitian matrix `B = (a b; b̄ c)`, `Φ(B) = b/c + i_n √(ac - |b|²)/c`,
written with linear maps (agrees with `phiPt` on positive definite Hermitian matrices). -/
def phiF (B : M₂) : E (p + 1) :=
  mkL p ((re (ι := Fin p) (B 1 1))⁻¹ • B 0 1,
    Real.sqrt (re (ι := Fin p) (B 0 0) * re (ι := Fin p) (B 1 1) - normSq (ι := Fin p) (B 0 1)) /
      re (ι := Fin p) (B 1 1))

/-- `g · x` in coordinates: `Φ(g Φ^{-1}(x) g^†)`. -/
def actF (q : M₂ × E (p + 1)) : E (p + 1) := phiF (q.1 * hermX q.2 * dagger (Q p) q.1)

/-- The open set where `phiF` is given by smooth operations. -/
def goodSet (p : ℕ) : Set (Matrix (Fin 2) (Fin 2) (C p)) :=
  {B | 0 < re (ι := Fin p) (B 1 1) ∧
    0 < re (ι := Fin p) (B 0 0) * re (ι := Fin p) (B 1 1) - normSq (ι := Fin p) (B 0 1)}

theorem smul_val (g : SL2 p) (x : Hyp p) : ((g • x : Hyp p) : E (p + 1)) = actF (mat g, x.1) := by
  set A : PosDefHerm (Fin p) := g • psiPt x
  have hA : A.1 = mat g * hermX x.1 * dagger (Q p) (mat g) := rfl
  change phiPt A = _
  obtain ⟨hb, -, -, -, -⟩ := pd_data A
  rw [phiPt, mkPt_eq ((Vec (Q p)).smul_mem _ hb)]
  simp only [actF, phiF, ← hA, aOf, bOf, cOf]

theorem mem_goodSet (g : SL2 p) (x : Hyp p) :
    mat g * hermX x.1 * dagger (Q p) (mat g) ∈ goodSet p := by
  set A : PosDefHerm (Fin p) := g • psiPt x
  have hA : A.1 = mat g * hermX x.1 * dagger (Q p) (mat g) := rfl
  obtain ⟨-, -, hc, hd, -⟩ := pd_data A
  rw [← hA]; exact ⟨hc, hd⟩

/-! ### Smoothness of the coordinate formula -/

section Smooth

variable {n : WithTop ℕ∞}

theorem contDiff_lin {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →ₗ[ℝ] W) : ContDiff ℝ n f :=
  (LinearMap.toContinuousLinearMap f).contDiff

variable (p) in
/-- The `i_S`-coordinate of `C_n`, as a linear map on `C_n`. -/
def coordL (S : Finset (Fin p)) : C p →ₗ[ℝ] ℝ := (iBasis (Fin p)).coord S

variable (p) in
/-- `Re : C_n → ℝ` as a linear map. -/
def reL : C p →ₗ[ℝ] ℝ := rho (sumSq (Fin p)) (Pi.basisFun ℝ (Fin p))

theorem contDiff_normSq : ContDiff ℝ n (fun x : C p => normSq (ι := Fin p) x) := by
  have : (fun x : C p => normSq (ι := Fin p) x) = fun x => ∑ S, (coordL p S x) ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun S _ => (contDiff_lin (coordL p S)).pow 2

theorem contDiff_re : ContDiff ℝ n (fun x : C p => re (ι := Fin p) x) := by
  have : (fun x : C p => re (ι := Fin p) x) = reL p := rfl
  rw [this]; exact contDiff_lin (reL p)

theorem contDiff_entry (i j : Fin 2) : ContDiff ℝ n (fun B : M₂ => B i j) :=
  contDiff_lin (Matrix.entryLinearMap ℝ (C p) i j)

theorem isOpen_goodSet : IsOpen (goodSet p) := by
  have h1 : Continuous fun B : M₂ => re (ι := Fin p) (B 1 1) :=
    (contDiff_re.comp (contDiff_entry 1 1)).continuous (n := 0)
  have h0 : Continuous fun B : M₂ => re (ι := Fin p) (B 0 0) :=
    (contDiff_re.comp (contDiff_entry 0 0)).continuous (n := 0)
  have h2 : Continuous fun B : M₂ => normSq (ι := Fin p) (B 0 1) :=
    (contDiff_normSq.comp (contDiff_entry 0 1)).continuous (n := 0)
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const ((h0.mul h1).sub h2))

theorem contDiffAt_phiF {B : M₂} (hB : B ∈ goodSet p) : ContDiffAt ℝ n phiF B := by
  have h1 : ContDiff ℝ n fun B : M₂ => re (ι := Fin p) (B 1 1) :=
    contDiff_re.comp (contDiff_entry 1 1)
  have h0 : ContDiff ℝ n fun B : M₂ => re (ι := Fin p) (B 0 0) :=
    contDiff_re.comp (contDiff_entry 0 0)
  have h2 : ContDiff ℝ n fun B : M₂ => normSq (ι := Fin p) (B 0 1) :=
    contDiff_normSq.comp (contDiff_entry 0 1)
  have hinv : ContDiffAt ℝ n (fun B : M₂ => (re (ι := Fin p) (B 1 1))⁻¹) B :=
    h1.contDiffAt.inv hB.1.ne'
  have hsq : ContDiffAt ℝ n (fun B : M₂ => Real.sqrt (re (ι := Fin p) (B 0 0) *
      re (ι := Fin p) (B 1 1) - normSq (ι := Fin p) (B 0 1))) B :=
    ((h0.mul h1).sub h2).contDiffAt.sqrt hB.2.ne'
  have hz : ContDiffAt ℝ n (fun B : M₂ => (re (ι := Fin p) (B 1 1))⁻¹ • B 0 1) B :=
    hinv.smul (contDiff_entry 0 1).contDiffAt
  have hζ : ContDiffAt ℝ n (fun B : M₂ => Real.sqrt (re (ι := Fin p) (B 0 0) *
      re (ι := Fin p) (B 1 1) - normSq (ι := Fin p) (B 0 1)) / re (ι := Fin p) (B 1 1)) B :=
    hsq.div h1.contDiffAt hB.1.ne'
  exact (contDiff_lin (mkL p)).contDiffAt.comp B (hz.prodMk hζ)

theorem contDiff_ht : ContDiff ℝ n (fun y : E (p + 1) => ht y) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 1) => ℝ) (Fin.last p)).comp
    (ContinuousLinearMap.snd ℝ ℝ (W (p + 1)))).contDiff

theorem contDiff_hermX : ContDiff ℝ n (fun y : E (p + 1) => hermX y) := by
  have hz : ContDiff ℝ n (fun y : E (p + 1) => zpart y) := contDiff_lin (zpartL p)
  have : (fun y : E (p + 1) => hermX y) = fun y =>
      (ht y ^ 2 + normSq (ι := Fin p) (zpart y)) • (!![1, 0; 0, 0] : M₂) + offL p (zpart y) +
        (1 : ℝ) • (!![0, 0; 0, 1] : M₂) := by
    funext y; exact hermMat_eq _ _ _
  rw [this]
  exact (((contDiff_ht.pow 2).add (contDiff_normSq.comp hz)).smul contDiff_const).add
    ((contDiff_lin (offL p)).comp hz) |>.add contDiff_const

theorem contDiff_conj :
    ContDiff ℝ n (fun q : M₂ × E (p + 1) => q.1 * hermX q.2 * dagger (Q p) q.1) :=
  (contDiff_fst.mul (contDiff_hermX.comp contDiff_snd)).mul
    ((contDiff_lin (daggerL p)).comp contDiff_fst)

variable (p) in
/-- The open set of `M_2(C_n) × V_{n+1}` on which `actF` is smooth. -/
def actU : Set (M₂ × E (p + 1)) := {q | q.1 * hermX q.2 * dagger (Q p) q.1 ∈ goodSet p}

theorem isOpen_actU : IsOpen (actU p) :=
  isOpen_goodSet.preimage (contDiff_conj (n := 0)).continuous

theorem contDiffAt_actF {q : M₂ × E (p + 1)} (hq : q ∈ actU p) : ContDiffAt ℝ n actF q :=
  (contDiffAt_phiF hq).comp q contDiff_conj.contDiffAt

theorem mem_actU (g : SL2 p) (x : Hyp p) : (mat g, x.1) ∈ actU p := mem_goodSet g x

end Smooth

/-! ### The Lie group `SL_2(C_n)` and its smooth action on `UpperHalfSpace ℝⁿ` -/

variable (p) in
/-- The model space of `SL_2(C_n)`: its Lie algebra, as produced by the closed-subgroup
theorem. -/
abbrev Esl := ↥(TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, M₂)) (sl2U p)).toSubmodule

variable (p) in
/-- The embedded-Lie-subgroup structure of `SL_2(C_n) ⊂ M_2(C_n)ˣ` (closed-subgroup theorem). -/
def sl2Data : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, M₂) (sl2U p) (Esl p) :=
  Classical.choice (by
    exact TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := 𝓘(ℝ, M₂)) isClosed_sl2U)

instance instChartedSpaceSL2 : ChartedSpace (Esl p) (sl2U p) := (sl2Data p).chartedSpace

instance instLieGroupSL2 : LieGroup 𝓘(ℝ, Esl p) ∞ (sl2U p) := (sl2Data p).lieGroup

theorem contMDiff_val_sl2 :
    ContMDiff 𝓘(ℝ, Esl p) 𝓘(ℝ, M₂) ∞ (fun g : sl2U p => ((g : M₂ˣ) : M₂)) :=
  Units.contMDiff_val.comp (sl2Data p).contMDiff_subtypeVal


/-! ### Orbit maps with a continuous section are quotient homeomorphisms -/

section General

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]

/-- If the orbit map `g ↦ g • x₀` is continuous and has a continuous section `s`
(`s x • x₀ = x`), then `[g] ↦ g • x₀` is a homeomorphism `G ⧸ Stab(x₀) ≃ₜ X` (quotient
topology). -/
def homeoOfSection (x₀ : X) (hc : Continuous fun g : G => g • x₀) (s : X → G)
    (hs : Continuous s) (hsx : ∀ x, s x • x₀ = x) :
    G ⧸ MulAction.stabilizer G x₀ ≃ₜ X where
  toFun := Quotient.lift (fun g : G => g • x₀) fun g h hgh => by
    have : g⁻¹ * h ∈ MulAction.stabilizer G x₀ := QuotientGroup.leftRel_apply.1 hgh
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
    exact this.symm
  invFun x := (s x : G ⧸ MulAction.stabilizer G x₀)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine QuotientGroup.eq.2 ?_
      change (s (g • x₀))⁻¹ * g ∈ MulAction.stabilizer G x₀
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hsx]
  right_inv x := hsx x
  continuous_toFun := hc.quotient_lift _
  continuous_invFun := continuous_quot_mk.comp hs

theorem homeoOfSection_mk (x₀ : X) (hc : Continuous fun g : G => g • x₀) (s : X → G)
    (hs : Continuous s) (hsx : ∀ x, s x • x₀ = x) (g : G) :
    homeoOfSection x₀ hc s hs hsx (g : G ⧸ MulAction.stabilizer G x₀) = g • x₀ := rfl

theorem homeoOfSection_smul (x₀ : X) (hc : Continuous fun g : G => g • x₀) (s : X → G)
    (hs : Continuous s) (hsx : ∀ x, s x • x₀ = x) (g : G) (y : G ⧸ MulAction.stabilizer G x₀) :
    homeoOfSection x₀ hc s hs hsx (g • y) = g • homeoOfSection x₀ hc s hs hsx y := by
  induction y using QuotientGroup.induction_on with
  | H h => exact mul_smul g h x₀

end General

/-! ### The action of `SL_2(C_n) ⊂ M_2(C_n)ˣ` on `UpperHalfSpace ℝⁿ` -/

variable (p) in
/-- `ℋ^{n+1} ≅ UpperHalfSpace ℝⁿ` (`hypHomeo`), with domain written as `Hyp p`. -/
def hypE : Hyp p ≃ₜ UH p := hypHomeo p

theorem coe_hypE (x : Hyp p) : (hypE p x : Amb p) = toAmb x.1 := rfl

theorem coe_hypE_symm (z : UH p) : ((hypE p).symm z).1 = toAmb.symm (z : Amb p) := rfl

variable (p) in
/-- `SL_2(C_n) ≃* sl2U`. -/
def sl2E : SL2 p ≃* sl2U p := MonoidHom.ofInjective toUnits_injective

theorem coe_sl2E (g : SL2 p) : (((sl2E p g : sl2U p) : M₂ˣ) : M₂) = mat g := rfl

theorem mat_sl2E_symm (g : sl2U p) : mat ((sl2E p).symm g) = ((g : M₂ˣ) : M₂) := by
  conv_rhs => rw [← (sl2E p).apply_symm_apply g]
  rfl

/-- `SL_2(C_n)` acts on `UpperHalfSpace ℝⁿ` by Möbius transformations, transported along
`hypE`. -/
instance instMulActionSL2UH : MulAction (SL2 p) (UH p) where
  smul g x := hypE p (g • (hypE p).symm x)
  one_smul x := by
    change hypE p ((1 : SL2 p) • (hypE p).symm x) = x
    rw [one_smul, Homeomorph.apply_symm_apply]
  mul_smul g h x := by
    change hypE p ((g * h) • (hypE p).symm x) =
      hypE p (g • (hypE p).symm (hypE p (h • (hypE p).symm x)))
    rw [Homeomorph.symm_apply_apply, mul_smul]

theorem smul_UH_def (g : SL2 p) (x : UH p) : g • x = hypE p (g • (hypE p).symm x) := rfl

instance instMulActionSL2U : MulAction (sl2U p) (UH p) :=
  MulAction.compHom _ (sl2E p).symm.toMonoidHom

theorem sl2U_smul_def (g : sl2U p) (x : UH p) : g • x = (sl2E p).symm g • x := rfl

/-- **The action in coordinates**: `g · x = toAmb (actF (g, toAmb⁻¹ x))`. -/
theorem coe_sl2U_smul (g : sl2U p) (x : UH p) :
    ((g • x : UH p) : Amb p) = toAmb (actF (((g : M₂ˣ) : M₂), toAmb.symm (x : Amb p))) := by
  rw [sl2U_smul_def, smul_UH_def, coe_hypE, smul_val, mat_sl2E_symm, coe_hypE_symm]

theorem mem_actU_sl2U (g : sl2U p) (x : UH p) :
    ((((g : M₂ˣ) : M₂), toAmb.symm (x : Amb p)) : M₂ × E (p + 1)) ∈ actU p := by
  have := mem_actU ((sl2E p).symm g) ((hypE p).symm x)
  rwa [mat_sl2E_symm, coe_hypE_symm] at this

/-- A Lie group acting on `UpperHalfSpace ℝⁿ` through a continuous linear map `Λ` into
`M_2(C_n)` by the coordinate formula `actF` acts smoothly. -/
theorem contMDiff_smul_of_coord {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {G : Type} [TopologicalSpace G] [ChartedSpace EG G] [Monoid G] [MulAction G (UH p)]
    (Λ : G → M₂) (hΛ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, M₂) ∞ Λ)
    (hcoord : ∀ (g : G) (x : UH p),
      ((g • x : UH p) : Amb p) = toAmb (actF (Λ g, toAmb.symm (x : Amb p))))
    (hmem : ∀ (g : G) (x : UH p), (Λ g, toAmb.symm (x : Amb p)) ∈ actU p) :
    ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, Amb p) ∞ (fun q : G × UH p => q.1 • q.2) := by
  refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.1 ?_
  have hin : ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, M₂ × E (p + 1)) ∞
      (fun q : G × UH p => (Λ q.1, toAmb.symm (q.2 : Amb p))) :=
    (hΛ.comp contMDiff_fst).prodMk_space
      ((toAmbL (p := p)).symm.contDiff.contMDiff.comp
        ((TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_snd))
  have heq : (TauCeti.UpperHalfSpace.coe ∘ fun q : G × UH p => q.1 • q.2) =
      (fun q => toAmbL (actF q)) ∘ (fun q : G × UH p => (Λ q.1, toAmb.symm (q.2 : Amb p))) := by
    funext q; exact hcoord q.1 q.2
  rw [heq]
  intro q
  have h1 : ContDiffAt ℝ ∞ (fun q => toAmbL (actF q)) (Λ q.1, toAmb.symm (q.2 : Amb p)) :=
    (toAmbL (p := p)).contDiff.contDiffAt.comp _ (contDiffAt_actF (hmem q.1 q.2))
  exact h1.contMDiffAt.comp q (hin q)

/-- **The action of `SL_2(C_n)` on `ℋ^{n+1}` is smooth** (for the Lie group structure of the
closed-subgroup theorem). -/
theorem contMDiff_sl2U_smul :
    ContMDiff (𝓘(ℝ, Esl p).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, Amb p) ∞
      (fun q : sl2U p × UH p => q.1 • q.2) :=
  contMDiff_smul_of_coord _ contMDiff_val_sl2 coe_sl2U_smul mem_actU_sl2U

variable (p) in
/-- The base point `i_n` of `UpperHalfSpace ℝⁿ`. -/
def base : UH p := hypE p iN

instance : MulAction.IsPretransitive (sl2U p) (UH p) :=
  ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL2 p) ((hypE p).symm x) ((hypE p).symm y)
    refine ⟨sl2E p g, ?_⟩
    rw [sl2U_smul_def, MulEquiv.symm_apply_apply, smul_UH_def, hg, Homeomorph.apply_symm_apply]⟩

theorem sl2U_smul_base (g : sl2U p) : g • base p = hypE p ((sl2E p).symm g • iN) := by
  rw [sl2U_smul_def, smul_UH_def, base, Homeomorph.symm_apply_apply]

variable (p) in
/-- `SU_2(C_n) ⊂ sl2U`, the image of `SU2`. -/
def su2U : Subgroup (sl2U p) := (SU2 p).map (sl2E p).toMonoidHom

theorem stabilizer_sl2U : MulAction.stabilizer (sl2U p) (base p) = su2U p := by
  ext g
  rw [MulAction.mem_stabilizer_iff, su2U, Subgroup.mem_map_equiv, sl2U_smul_base, ← stabilizer_iN,
    MulAction.mem_stabilizer_iff, base, (hypE p).injective.eq_iff]

/-! ### `SL_2(C_n)/SU_2(C_n) ≃ₜ ℋ^{n+1}` (unconditional, topological) -/

variable (p) in
/-- `z ↦ (0 z; 0 0)`. -/
def upL : C p →ₗ[ℝ] M₂ where
  toFun z := !![0, z; 0, 0]
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c z := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem mat_upper (x : Hyp p) : mat (upper x) =
    Real.sqrt (ht x.1) • (!![1, 0; 0, 0] : M₂) + (Real.sqrt (ht x.1))⁻¹ • upL p (zpart x.1) +
      (Real.sqrt (ht x.1))⁻¹ • (!![0, 0; 0, 1] : M₂) := by
  change (!![algebraMap ℝ (C p) (Real.sqrt (ht x.1)), (Real.sqrt (ht x.1))⁻¹ • zpart x.1; 0,
    algebraMap ℝ (C p) (Real.sqrt (ht x.1))⁻¹] : M₂) = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [upL, Algebra.algebraMap_eq_smul_one]

/-- `x ↦ (√ζ, z/√ζ; 0, 1/√ζ)` is continuous `ℋ^{n+1} → M_2(C_n)`. -/
theorem continuous_mat_upper : Continuous fun x : Hyp p => mat (upper x) := by
  have hht : Continuous fun x : Hyp p => ht x.1 := continuous_ht.comp continuous_subtype_val
  have hs : Continuous fun x : Hyp p => Real.sqrt (ht x.1) := hht.sqrt
  have hsi : Continuous fun x : Hyp p => (Real.sqrt (ht x.1))⁻¹ :=
    hs.inv₀ fun x => (Real.sqrt_pos.2 x.2).ne'
  have hz : Continuous fun x : Hyp p => zpart x.1 :=
    ((contDiff_lin (zpartL p)).continuous (n := 0)).comp continuous_subtype_val
  have hup : Continuous fun x : Hyp p => upL p (zpart x.1) :=
    ((contDiff_lin (upL p)).continuous (n := 0)).comp hz
  simp only [mat_upper]
  exact ((hs.smul continuous_const).add (hsi.smul hup)).add (hsi.smul continuous_const)

/-- Continuity into `M_2(C_n)ˣ` is continuity of the underlying matrix. -/
theorem continuous_units_iff {X : Type*} [TopologicalSpace X] {f : X → M₂ˣ} :
    Continuous f ↔ Continuous fun x => (f x : M₂) :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff

variable (p) in
/-- The continuous section `x ↦ (√ζ, z/√ζ; 0, 1/√ζ)` of the orbit map. -/
def sectSL2 (x : UH p) : sl2U p := sl2E p (upper ((hypE p).symm x))

theorem continuous_sectSL2 : Continuous (sectSL2 p) := by
  refine Continuous.subtype_mk (continuous_units_iff.2 ?_) _
  exact continuous_mat_upper.comp (hypE p).symm.continuous

theorem sectSL2_smul (x : UH p) : sectSL2 p x • base p = x := by
  rw [sectSL2, sl2U_smul_base, MulEquiv.symm_apply_apply, upper_smul, Homeomorph.apply_symm_apply]

theorem continuous_orbit_sl2U : Continuous fun g : sl2U p => g • base p := by
  have h := contMDiff_sl2U_smul (p := p)
  have h2 : ContMDiff 𝓘(ℝ, Esl p) (𝓘(ℝ, Esl p).prod 𝓘(ℝ, Amb p)) ∞
      (fun g : sl2U p => (g, base p)) := contMDiff_id.prodMk contMDiff_const
  exact (h.comp h2).continuous

/-- **`SL_2(C_n)/SU_2(C_n) ≃ₜ ℋ^{n+1}`**, the orbit map `[g] ↦ g · i_n`, for the quotient
topology of the subspace topology `SL_2(C_n) ⊂ M_2(C_n)ˣ`; it is `SL_2(C_n)`-equivariant. -/
theorem sl2_quotient_homeomorph :
    ∃ e : sl2U p ⧸ su2U p ≃ₜ UH p, (∀ g : sl2U p, e (g : sl2U p ⧸ su2U p) = g • base p) ∧
      ∀ (g : sl2U p) (y : sl2U p ⧸ su2U p), e (g • y) = g • e y := by
  rw [← stabilizer_sl2U]
  exact ⟨homeoOfSection (base p) continuous_orbit_sl2U (sectSL2 p) continuous_sectSL2
    sectSL2_smul, fun g => rfl, homeoOfSection_smul _ _ _ _ _⟩

/-! ### `Spin_Q(ℝ)` as a closed subgroup of `Clf(Q)ˣ` -/

local notation "CQ" => CliffordAlgebra (glgQ (sumSq (Fin p)))

attribute [local instance] SpinKCompact.finCQ

variable (p) in
/-- A normed ring structure on `Clf(Q)` (left regular representation, `L^∞` operator norm). -/
@[instance_reducible] def normedRingCQ : NormedRing CQ :=
  letI : NormedRing (Matrix (Fin (Module.finrank ℝ CQ)) (Fin (Module.finrank ℝ CQ)) ℝ) :=
    Matrix.linftyOpNormedRing
  NormedRing.induced CQ _ (Algebra.leftMulMatrix (Module.finBasis ℝ CQ))
    (Algebra.leftMulMatrix_injective (Module.finBasis ℝ CQ))
attribute [local instance] normedRingCQ

variable (p) in
@[instance_reducible] def normedAlgebraCQ : NormedAlgebra ℝ CQ :=
  letI : NormedRing (Matrix (Fin (Module.finrank ℝ CQ)) (Fin (Module.finrank ℝ CQ)) ℝ) :=
    Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin (Module.finrank ℝ CQ)) (Fin (Module.finrank ℝ CQ)) ℝ) :=
    Matrix.linftyOpNormedAlgebra
  NormedAlgebra.induced ℝ CQ _ (Algebra.leftMulMatrix (Module.finBasis ℝ CQ))
attribute [local instance] normedAlgebraCQ

theorem completeSpaceCQ : CompleteSpace CQ := FiniteDimensional.complete ℝ CQ
attribute [local instance] completeSpaceCQ

open SpinKCompact in
theorem psiLin_mul (g h : SL2 p) : psiLin p (mat (g * h)) = psiLin p (mat g) * psiLin p (mat h) := by
  rw [← coe_psiE, ← coe_psiE, ← coe_psiE, map_mul]; rfl

open SpinKCompact in
theorem psiLin_one : psiLin p (mat (1 : SL2 p)) = 1 := by
  rw [← coe_psiE, map_one]; rfl

open SpinKCompact in
variable (p) in
/-- `g ↦ ψ(g)` as a homomorphism `SL_2(C_n) → Clf(Q)ˣ`. -/
def toUnitsS : SL2 p →* CQˣ where
  toFun g := ⟨psiLin p (mat g), psiLin p (mat g⁻¹),
    by rw [← psiLin_mul, mul_inv_cancel, psiLin_one],
    by rw [← psiLin_mul, inv_mul_cancel, psiLin_one]⟩
  map_one' := Units.ext psiLin_one
  map_mul' g h := Units.ext (psiLin_mul g h)

open SpinKCompact in
theorem coe_toUnitsS (g : SL2 p) : ((toUnitsS p g : CQˣ) : CQ) = psiLin p (mat g) := rfl

open SpinKCompact in
theorem toUnitsS_injective : Function.Injective (toUnitsS p) := fun g h hgh => by
  have h1 : psiLin p (mat g) = psiLin p (mat h) := congrArg Units.val hgh
  have h2 : mat g = mat h := glgPsiC_injective h1
  exact Subtype.ext (Subtype.ext h2)

variable (p) in
/-- `Spin_Q(ℝ) ⊂ Clf(Q)ˣ`. -/
def spinU : Subgroup CQˣ := (toUnitsS p).range

open SpinKCompact in
/-- `spinU` is exactly `Spin_Q(ℝ)` (`glgSpinSubmonoid`, `defn:spin`) inside `Clf(Q)ˣ`. -/
theorem mem_spinU (u : CQˣ) : u ∈ spinU p ↔ (u : CQ) ∈ (Spin p : Submonoid CQ) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [coe_toUnitsS, ← coe_psiE]; exact (psiE g).2
  · intro h
    refine ⟨(psiE (p := p)).symm ⟨u, h⟩, Units.ext ?_⟩
    rw [coe_toUnitsS, ← coe_psiE, MulEquiv.apply_symm_apply]

open SpinKCompact in
theorem isClosed_spinU : IsClosed (spinU p : Set CQˣ) := by
  have : (spinU p : Set CQˣ) = Units.val ⁻¹' (psiLin p '' glgSL2 (Q p)) := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨mat g, mat_mem g, rfl⟩
    · rintro ⟨A, hA, e⟩
      exact ⟨⟨⟨A, hA.1⟩, (glgSL2Subgroup_mem_iff _).2 hA⟩, Units.ext e⟩
  rw [this]
  have hce : Topology.IsClosedEmbedding (psiLin p) :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 glgPsiC_injective)
  exact (hce.isClosedMap _ isClosed_glgSL2').preimage Units.continuous_val

/-- **`Spin_Q(ℝ)` is an embedded Lie subgroup of `Clf(Q)ˣ`** (closed-subgroup theorem). -/
theorem spinU_isEmbeddedLieSubgroup :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, CQ)) (spinU p) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed isClosed_spinU

variable (p) in
/-- The model space (Lie algebra) of `Spin_Q(ℝ)`. -/
abbrev Espin := ↥(TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CQ)) (spinU p)).toSubmodule

variable (p) in
/-- The embedded-Lie-subgroup structure of `Spin_Q(ℝ) ⊂ Clf(Q)ˣ`. -/
def spinData : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, CQ) (spinU p) (Espin p) :=
  Classical.choice (by
    exact TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := 𝓘(ℝ, CQ)) isClosed_spinU)

instance instChartedSpaceSpin : ChartedSpace (Espin p) (spinU p) := (spinData p).chartedSpace

instance instLieGroupSpin : LieGroup 𝓘(ℝ, Espin p) ∞ (spinU p) := (spinData p).lieGroup

/-! ### The action of `Spin_Q(ℝ)` on `UpperHalfSpace ℝⁿ` -/

variable (p) in
/-- A linear left inverse `Λ` of `ψ : M_2(C_n) → Clf(Q)`. -/
def psiInvL : CQ →ₗ[ℝ] M₂ :=
  Classical.choose ((SpinKCompact.psiLin p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 glgPsiC_injective))

theorem psiInvL_psiLin (A : M₂) : psiInvL p (SpinKCompact.psiLin p A) = A :=
  LinearMap.congr_fun (Classical.choose_spec ((SpinKCompact.psiLin p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 glgPsiC_injective))) A

variable (p) in
/-- `SL_2(C_n) ≃* spinU` (`ψ`). -/
def spinE : SL2 p ≃* spinU p := MonoidHom.ofInjective toUnitsS_injective

theorem coe_spinE (g : SL2 p) :
    (((spinE p g : spinU p) : CQˣ) : CQ) = SpinKCompact.psiLin p (mat g) := rfl

theorem mat_spinE_symm (z : spinU p) : mat ((spinE p).symm z) = psiInvL p ((z : CQˣ) : CQ) := by
  conv_rhs => rw [← (spinE p).apply_symm_apply z, coe_spinE, psiInvL_psiLin]

/-- `Spin_Q(ℝ)` acts on `UpperHalfSpace ℝⁿ` through `ψ^{-1}`. -/
instance instMulActionSpinU : MulAction (spinU p) (UH p) :=
  MulAction.compHom _ (spinE p).symm.toMonoidHom

theorem spinU_smul_def (z : spinU p) (x : UH p) : z • x = (spinE p).symm z • x := rfl

theorem coe_SL2_smul_UH (g : SL2 p) (x : UH p) :
    ((g • x : UH p) : Amb p) = toAmb (actF (mat g, toAmb.symm (x : Amb p))) := by
  rw [smul_UH_def, coe_hypE, smul_val, coe_hypE_symm]

theorem coe_spinU_smul (z : spinU p) (x : UH p) :
    ((z • x : UH p) : Amb p) =
      toAmb (actF (psiInvL p ((z : CQˣ) : CQ), toAmb.symm (x : Amb p))) := by
  rw [spinU_smul_def, coe_SL2_smul_UH, mat_spinE_symm]

theorem mem_actU_spinU (z : spinU p) (x : UH p) :
    ((psiInvL p ((z : CQˣ) : CQ), toAmb.symm (x : Amb p)) : M₂ × E (p + 1)) ∈ actU p := by
  have := mem_actU ((spinE p).symm z) ((hypE p).symm x)
  rwa [mat_spinE_symm, coe_hypE_symm] at this

theorem contMDiff_psiInv_spin :
    ContMDiff 𝓘(ℝ, Espin p) 𝓘(ℝ, M₂) ∞ (fun z : spinU p => psiInvL p ((z : CQˣ) : CQ)) :=
  (contDiff_lin (psiInvL p)).contMDiff.comp
    (Units.contMDiff_val.comp (spinData p).contMDiff_subtypeVal)

/-- **The action of `Spin_Q(ℝ)` on `ℋ^{n+1}` is smooth.** -/
theorem contMDiff_spinU_smul :
    ContMDiff (𝓘(ℝ, Espin p).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, Amb p) ∞
      (fun q : spinU p × UH p => q.1 • q.2) :=
  contMDiff_smul_of_coord _ contMDiff_psiInv_spin coe_spinU_smul mem_actU_spinU

instance : MulAction.IsPretransitive (spinU p) (UH p) :=
  ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (sl2U p) x y
    refine ⟨spinE p ((sl2E p).symm g), ?_⟩
    rw [spinU_smul_def, MulEquiv.symm_apply_apply, ← hg]; rfl⟩

theorem spinU_smul_base (z : spinU p) : z • base p = hypE p ((spinE p).symm z • iN) := by
  rw [spinU_smul_def, smul_UH_def, base, Homeomorph.symm_apply_apply]

variable (p) in
/-- `K = ψ(SU_2(C_n)) ⊂ Spin_Q(ℝ)`. -/
def KU : Subgroup (spinU p) := (SU2 p).map (spinE p).toMonoidHom

theorem stabilizer_spinU : MulAction.stabilizer (spinU p) (base p) = KU p := by
  ext z
  rw [MulAction.mem_stabilizer_iff, KU, Subgroup.mem_map_equiv, spinU_smul_base, ← stabilizer_iN,
    MulAction.mem_stabilizer_iff, base, (hypE p).injective.eq_iff]

open SpinKCompact in
/-- `K` is the centralizer of `u = e ψ(J)` in `Spin_Q(ℝ)` (the description of
`SymSpace.mem_Kspin_iff`). -/
theorem mem_KU_iff (z : spinU p) :
    z ∈ KU p ↔ ((z : CQˣ) : CQ) * uElt p = uElt p * ((z : CQˣ) : CQ) := by
  have hc : (((psiE ((spinE p).symm z) : Spin p)) : CQ) = ((z : CQˣ) : CQ) := by
    rw [coe_psiE]; conv_rhs => rw [← (spinE p).apply_symm_apply z]
    rfl
  rw [KU, Subgroup.mem_map_equiv, ← hc, ← mem_Kspin_iff, Kspin, Subgroup.mem_map_equiv,
    MulEquiv.symm_apply_apply]

variable (p) in
/-- The continuous section of the `Spin_Q(ℝ)`-orbit map. -/
def sectSpin (x : UH p) : spinU p := spinE p (upper ((hypE p).symm x))

theorem continuous_sectSpin : Continuous (sectSpin p) := by
  refine Continuous.subtype_mk (Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 ?_) _
  exact ((contDiff_lin (SpinKCompact.psiLin p)).continuous (n := 0)).comp
    (continuous_mat_upper.comp (hypE p).symm.continuous)

theorem sectSpin_smul (x : UH p) : sectSpin p x • base p = x := by
  rw [sectSpin, spinU_smul_base, MulEquiv.symm_apply_apply, upper_smul,
    Homeomorph.apply_symm_apply]

theorem continuous_orbit_spinU : Continuous fun z : spinU p => z • base p := by
  have h := contMDiff_spinU_smul (p := p)
  have h2 : ContMDiff 𝓘(ℝ, Espin p) (𝓘(ℝ, Espin p).prod 𝓘(ℝ, Amb p)) ∞
      (fun z : spinU p => (z, base p)) := contMDiff_id.prodMk contMDiff_const
  exact (h.comp h2).continuous

/-- **`Spin_Q(ℝ)/K ≃ₜ ℋ^{n+1}`**, `[z] ↦ z · i_n`, equivariant. -/
theorem spin_quotient_homeomorph :
    ∃ e : spinU p ⧸ KU p ≃ₜ UH p, (∀ z : spinU p, e (z : spinU p ⧸ KU p) = z • base p) ∧
      ∀ (z : spinU p) (y : spinU p ⧸ KU p), e (z • y) = z • e y := by
  rw [← stabilizer_spinU]
  exact ⟨homeoOfSection (base p) continuous_orbit_spinU (sectSpin p) continuous_sectSpin
    sectSpin_smul, fun g => rfl, homeoOfSection_smul _ _ _ _ _⟩

set_option synthInstance.maxHeartbeats 200000 in
instance instFiniteDimensionalEsl : FiniteDimensional ℝ (Esl p) := by
  have := finiteDimensional_leftInvariantDerivation (I := 𝓘(ℝ, M₂)) (G := M₂ˣ)
    BoundarylessManifold.isInteriorPoint
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
instance instFiniteDimensionalEspin : FiniteDimensional ℝ (Espin p) := by
  have := finiteDimensional_leftInvariantDerivation (I := 𝓘(ℝ, CQ)) (G := CQˣ)
    BoundarylessManifold.isInteriorPoint
  infer_instance

instance instSecondCountableUnitsM : SecondCountableTopology M₂ˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isInducing.secondCountableTopology

instance instSecondCountableUnitsCQ : SecondCountableTopology CQˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isInducing.secondCountableTopology

instance instSecondCountableSL2 : SecondCountableTopology (sl2U p) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instSecondCountableSpin : SecondCountableTopology (spinU p) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

theorem isClosed_stabilizer_sl2U :
    IsClosed (MulAction.stabilizer (sl2U p) (base p) : Set (sl2U p)) :=
  isClosed_eq continuous_orbit_sl2U continuous_const

theorem isClosed_stabilizer_spinU :
    IsClosed (MulAction.stabilizer (spinU p) (base p) : Set (spinU p)) :=
  isClosed_eq continuous_orbit_spinU continuous_const

/-! ### The action is by Riemannian isometries -/

/-- The action of `SL_2(C_n)` on `UpperHalfSpace ℝⁿ` is the Möbius isometry action
`IsometriesRiemannian.sl2Hom` (`thm:isometries-and-mobius` item 1). -/
theorem smul_eq_sl2Hom (g : SL2 p) (z : UH p) : g • z = sl2Hom g z := by
  apply TauCeti.UpperHalfSpace.ext
  rw [sl2Hom_apply]
  have hz : z = hypHomeo p ((hypE p).symm z) := ((hypE p).apply_symm_apply z).symm
  conv_rhs => rw [hz]
  rw [mobMap_hypHomeo (ofSL2 g) ((hypE p).symm z) (vec_smul g ((hypE p).symm z))]
  rfl

/-! ### Derivation of the manuscript statements from the black boxes -/

open CliffAuto.BlackBox

/-- **`T:symmetric-space-clifford`, manifold form, from the black boxes** (auto tex, label
`T:symmetric-space-clifford`, line 3973):

> As symmetric spaces we have `ℋ^{n+1} ≅ SL_2(C_n)/SU_2(C_n)`.

Assuming `HomogeneousSpaceManifold` and `OrbitTheorem` (`BlackBox/HomogeneousSpace.lean`):
`SL_2(C_n)`, with the Lie group structure of the closed-subgroup theorem (`sl2Data`), has a
quotient `SL_2(C_n)/SU_2(C_n)` that is a smooth manifold with smooth projection, and the orbit
map `[g] ↦ g · i_n` is a diffeomorphism onto Tau Ceti's `UpperHalfSpace ℝⁿ = ℋ^{n+1}`.
Unconditional ingredients: the Lie structure (Cartan), smoothness and transitivity of the
action (`contMDiff_sl2U_smul`), `Stab(i_n) = SU_2(C_n)` (`stabilizer_sl2U`). -/
theorem T_symmetric_space_clifford_manifold (hA : HomogeneousSpaceManifold)
    (hB : OrbitTheorem) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (sl2U p ⧸ su2U p)),
      IsManifold 𝓘(ℝ, F) ∞ (sl2U p ⧸ su2U p) ∧
      ContMDiff 𝓘(ℝ, Esl p) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : sl2U p → sl2U p ⧸ su2U p) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Amb p) (sl2U p ⧸ su2U p) (UH p) ∞,
        ∀ g : sl2U p, Φ (g : sl2U p ⧸ su2U p) = g • base p := by
  rw [← stabilizer_sl2U]
  obtain ⟨F, i1, i2, i3, hman, hmk, hsub, -⟩ :=
    hA (Esl p) (sl2U p) _ isClosed_stabilizer_sl2U
  obtain ⟨Φ, hΦ⟩ := hB (Esl p) (sl2U p) (Amb p) (UH p) contMDiff_sl2U_smul inferInstance
    (base p) F hman hmk hsub
  exact ⟨F, i1, i2, i3, hman, hmk, Φ, hΦ⟩

/-- **`thm:h-as-sym-space`, manifold form, from the black boxes** (auto tex, label
`thm:h-as-sym-space`, line 3999):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup of
> `Spin_{1,n+1}(ℝ)`.

Assuming the two black boxes: `Spin_Q(ℝ) ⊂ Clf(Q)ˣ` (`spinU`, equal to `glgSpinSubmonoid` by
`mem_spinU`), a Lie group by the closed-subgroup theorem (`spinData`), has quotient
`Spin_Q(ℝ)/K` (`K = KU`, the centralizer of `u` by `mem_KU_iff`) a smooth manifold, and
`[z] ↦ z · i_n` is a diffeomorphism onto `UpperHalfSpace ℝⁿ`. -/
theorem thm_h_as_sym_space_manifold (hA : HomogeneousSpaceManifold) (hB : OrbitTheorem) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (spinU p ⧸ KU p)),
      IsManifold 𝓘(ℝ, F) ∞ (spinU p ⧸ KU p) ∧
      ContMDiff 𝓘(ℝ, Espin p) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : spinU p → spinU p ⧸ KU p) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Amb p) (spinU p ⧸ KU p) (UH p) ∞,
        ∀ z : spinU p, Φ (z : spinU p ⧸ KU p) = z • base p := by
  rw [← stabilizer_spinU]
  obtain ⟨F, i1, i2, i3, hman, hmk, hsub, -⟩ :=
    hA (Espin p) (spinU p) _ isClosed_stabilizer_spinU
  obtain ⟨Φ, hΦ⟩ := hB (Espin p) (spinU p) (Amb p) (UH p) contMDiff_spinU_smul inferInstance
    (base p) F hman hmk hsub
  exact ⟨F, i1, i2, i3, hman, hmk, Φ, hΦ⟩

/-- **"As symmetric spaces"**: assuming in addition `UpperHalfSpaceSymmetric`, `ℋ^{n+1}` is a
Riemannian symmetric space on which `SL_2(C_n)` and `Spin_Q(ℝ)` act transitively by
Riemannian isometries (`smul_eq_sl2Hom`), with stabilizers `SU_2(C_n)` and `K` of `i_n`. -/
theorem symmetric_space_isometric_action (hC : UpperHalfSpaceSymmetric) :
    IsRiemannianSymmetricSpace 𝓘(ℝ, Amb p) (UH p) ∧
    (∀ g : sl2U p, ∃ Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p), ∀ x, Φ x = g • x) ∧
    (∀ z : spinU p, ∃ Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p), ∀ x, Φ x = z • x) ∧
    MulAction.IsPretransitive (sl2U p) (UH p) ∧ MulAction.IsPretransitive (spinU p) (UH p) ∧
    MulAction.stabilizer (sl2U p) (base p) = su2U p ∧
    MulAction.stabilizer (spinU p) (base p) = KU p :=
  ⟨hC (p + 1), fun g => ⟨sl2Hom ((sl2E p).symm g), fun x => (smul_eq_sl2Hom _ x).symm⟩,
    fun z => ⟨sl2Hom ((spinE p).symm z), fun x => (smul_eq_sl2Hom _ x).symm⟩,
    inferInstance, inferInstance, stabilizer_sl2U, stabilizer_spinU⟩

end CliffAuto.Representability.SymSpaceManifold
