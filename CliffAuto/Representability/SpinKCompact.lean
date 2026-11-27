import CliffAuto.Representability.SymSpaceMaxCompact
import CliffAuto.Representability.SpinPerpStandard

/-!
# `thm:h-as-sym-space`: `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup of `Spin_{1,n+1}(ℝ)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`, `thm:h-as-sym-space` (label at line 3999), the clause "`K=Spin_{n+1}(ℝ)`
is a maximal compact subgroup of `Spin_{1,n+1}(ℝ)`".

Main declarations: `thm_h_as_sym_space_K_maximal_compact` (bundle), `isCompact_Kspin`,
`le_Kspin_of_isCompact`, `isCompact_stdSpin`, `isClosedEmbedding_jStd`; supporting: the local
topologies `topCQ` (on `Clf(Q)`) and `topCS` (on `Clf(ℝ^{n+1})`), `psiLin`,
`isClosedEmbedding_psiLin`, `coe_image_Kspin`, `jStd_image_stdSpin`.

Reused: `Spin`, `Kspin`, `psiE`, `stabilizer_spin` (`Representability/SymSpace.lean`);
`topC`, `isCompact_image_SU2`, `le_SU2_of_isCompact_image` and the topology conventions
(`Representability/SymSpaceMaxCompact.lean`); `stdSpin`, `jStd`, `mem_Kspin_iff_std`,
`stdSpinEquivK` (`Representability/SpinPerpStandard.lean`); `glgPsi`, `glgPsiC_injective`,
`glg_cliffordAlgebra_finite` (`Clifford/GLGroup.lean`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-15, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses
open CliffAuto.Domains CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684 CliffAuto.Representability.SymSpace
open CliffAuto.Representability.SymSpaceMaxCompact

noncomputable section

namespace CliffAuto.Representability.SpinKCompact

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)
local notation "CQ" => CliffordAlgebra (glgQ (sumSq (Fin p)))

attribute [local instance] topC isModuleTopology_C isTopologicalRing_C t2Space_C

theorem finCQ : Module.Finite ℝ CQ := glg_cliffordAlgebra_finite

attribute [local instance] finCQ

/-! ### The topology on `Clf(Q)` -/

variable (p) in
/-- The topology of `Clf(Q)`: the module topology of the finite-dimensional real vector space
`Clf(Q)` (the unique Hausdorff vector-space topology). -/
@[reducible] def topCQ : TopologicalSpace CQ := moduleTopology ℝ CQ

attribute [local instance] topCQ

theorem isModuleTopology_CQ : IsModuleTopology ℝ CQ := ⟨rfl⟩

attribute [local instance] isModuleTopology_CQ

theorem isTopologicalRing_CQ : IsTopologicalRing CQ :=
  IsModuleTopology.isTopologicalRing ℝ CQ

attribute [local instance] isTopologicalRing_CQ

variable (p) in
/-- `Clf(Q)` is homeomorphic to `ℝ^N` through coordinates. -/
def coordHomeoCQ : CQ ≃ₜ (Fin (Module.finrank ℝ CQ) → ℝ) where
  toEquiv := (Module.finBasis ℝ CQ).equivFun.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (Module.finBasis ℝ CQ).equivFun.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap
    (Module.finBasis ℝ CQ).equivFun.symm.toLinearMap

theorem t2Space_CQ : T2Space CQ := (coordHomeoCQ p).symm.t2Space

attribute [local instance] t2Space_CQ

/-! ### `ψ` is a closed embedding `M_2(CC_n) → Clf(Q)` -/

variable (p) in
/-- `ψ : M_2(CC_n) → Clf(Q)` as an `ℝ`-linear map. -/
def psiLin : M₂ →ₗ[ℝ] CQ :=
  (CliffordAlgebra.even (glgQ (sumSq (Fin p)))).val.toLinearMap.comp
    (glgPsi (sumSq (Fin p))).toLinearMap

theorem psiLin_apply (A : M₂) : psiLin p A = glgPsiC (sumSq (Fin p)) A := rfl

theorem coe_psiE (g : SL2 p) : ((psiE g : Spin p) : CQ) = psiLin p (mat g) := rfl

theorem isClosedEmbedding_psiLin : Topology.IsClosedEmbedding (psiLin p) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 glgPsiC_injective)

/-! ### The topology of `Spin(Q)`: the subspace topology from `Clf(Q)` -/

theorem coe_image_Kspin :
    ((↑) : Spin p → CQ) '' (Kspin p : Set (Spin p)) =
      psiLin p '' (mat '' (SU2 p : Set (SL2 p))) := by
  rw [Kspin, Subgroup.coe_map, Set.image_image, Set.image_image]
  rfl

/-- `K` is compact (subspace topology of `Spin(Q) ⊆ Clf(Q)`). -/
theorem isCompact_Kspin : IsCompact (Kspin p : Set (Spin p)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, coe_image_Kspin]
  exact isCompact_image_SU2.image (psiLin p).continuous_of_finiteDimensional

/-- A compact subgroup of `Spin(Q)` containing `K` is contained in `K`. -/
theorem le_Kspin_of_isCompact {K' : Subgroup (Spin p)} (hK : IsCompact (K' : Set (Spin p)))
    (hle : Kspin p ≤ K') : K' ≤ Kspin p := by
  let H : Subgroup (SL2 p) := K'.comap (psiE (p := p)).toMonoidHom
  have hSU : SU2 p ≤ H := fun g hg => hle (Subgroup.mem_map_of_mem _ hg)
  have himg : psiLin p '' (mat '' (H : Set (SL2 p))) = ((↑) : Spin p → CQ) '' (K' : Set (Spin p)) := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨psiE g, hg, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨g, rfl⟩ := (psiE (p := p)).surjective w
      exact ⟨g, hw, rfl⟩
  have hcH : IsCompact (mat '' (H : Set (SL2 p))) := by
    rw [isClosedEmbedding_psiLin.isCompact_iff, himg]
    exact hK.image continuous_subtype_val
  have hH := le_SU2_of_isCompact_image hcH hSU
  intro z hz
  obtain ⟨g, rfl⟩ := (psiE (p := p)).surjective z
  exact Subgroup.mem_map_of_mem _ (hH (show g ∈ H from hz))

/-! ### `Spin_{n+1}(ℝ)` is compact in `Clf(ℝ^{n+1})` -/

local notation "CS" => CliffordAlgebra (stdQ p)

theorem finCS : Module.Finite ℝ CS := glg_cliffordAlgebra_finite

attribute [local instance] finCS

variable (p) in
/-- The module topology of `Clf(ℝ^{n+1}, Σ x²)`. -/
@[reducible] def topCS : TopologicalSpace CS := moduleTopology ℝ CS

attribute [local instance] topCS

theorem isModuleTopology_CS : IsModuleTopology ℝ CS := ⟨rfl⟩

attribute [local instance] isModuleTopology_CS

theorem isTopologicalRing_CS : IsTopologicalRing CS :=
  IsModuleTopology.isTopologicalRing ℝ CS

attribute [local instance] isTopologicalRing_CS

theorem t2Space_CS : T2Space CS :=
  (show CS ≃ₜ (Fin (Module.finrank ℝ CS) → ℝ) from
    { toEquiv := (Module.finBasis ℝ CS).equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap
        (Module.finBasis ℝ CS).equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (Module.finBasis ℝ CS).equivFun.symm.toLinearMap }).symm.t2Space

attribute [local instance] t2Space_CS

theorem jStd_image_stdSpin :
    jStd p '' stdSpin p = ((↑) : Spin p → CQ) '' (Kspin p : Set (Spin p)) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hK := (mem_stdSpin_iff s).1 hs
    exact ⟨⟨jStd p s, hK.1⟩, (mem_Kspin_iff_std _).2 ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, hs, h⟩ := (mem_Kspin_iff_std w).1 hw
    exact ⟨s, hs, h⟩

/-- `Spin_{n+1}(ℝ) = glgSpin (stdQ p)` is a compact subset of `Clf(ℝ^{n+1})`. -/
theorem isCompact_stdSpin : IsCompact (stdSpin p) := by
  have hc : Topology.IsClosedEmbedding (jStd p).toLinearMap :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 jStd_injective)
  rw [hc.isCompact_iff]
  change IsCompact (jStd p '' stdSpin p)
  rw [jStd_image_stdSpin, ← Topology.IsInducing.subtypeVal.isCompact_iff]
  exact isCompact_Kspin

/-- `stdSpinEquivK` is a homeomorphism for the subspace topologies:
`jStd : Clf(ℝ^{n+1}) → Clf(Q)` is a closed embedding. -/
theorem isClosedEmbedding_jStd : Topology.IsClosedEmbedding (jStd p) :=
  LinearMap.isClosedEmbedding_of_injective (f := (jStd p).toLinearMap)
    (LinearMap.ker_eq_bot.2 jStd_injective)

/-- **`thm:h-as-sym-space`, maximal compactness of `K`** (auto tex, label
`thm:h-as-sym-space`, line 3999):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K=Spin_{n+1}(ℝ)` is a maximal compact subgroup of
> `Spin_{1,n+1}(ℝ)`.

Formalized clause: "`K` is a maximal compact subgroup". Conjuncts:
1. `K = ψ(SU_2(CC_n))` (`Kspin`) is compact;
2. every compact subgroup `K'` of `Spin(Q)` with `K ≤ K'` equals `K`;
3. `K` is the stabilizer of `i_n` (`stabilizer_spin`, recalled);
4. `K ≃* Spin_{n+1}(ℝ)` (`stdSpinEquivK`, recalled);
5. `Spin_{n+1}(ℝ) = glgSpin (stdQ p)` is compact in `Clf(ℝ^{n+1})`;
6. `jStd : Clf(ℝ^{n+1}) → Clf(Q)`, which induces `stdSpinEquivK`, is a closed embedding, so
   `stdSpinEquivK` is a homeomorphism for the subspace topologies.

Conventions: `Spin_{1,n+1}(ℝ)` is `Spin p = glgSpinSubmonoid (sumSq (Fin p))` for
`Q = q - yz + x²` (`n = p + 1`), as in `thm_h_as_sym_space`. `Clf(Q)` and `Clf(ℝ^{n+1})` carry
the module topology of a finite-dimensional real vector space (`topCQ`, `topCS`, the unique
Hausdorff vector-space topology); `Spin(Q)` and `Spin_{n+1}(ℝ)` carry the subspace topology.
These are local instances of this file. `CC_n` and `SL_2(CC_n)` carry the topologies of
`SymSpaceMaxCompact` (used only in the proof).

Divergences: no Lie group structure is used: "compact subgroup" means a subgroup that is a
compact subset, and maximality is among compact subgroups containing `K` (the standard meaning).
The topology is the one from the Clifford algebra rather than a matrix topology (the
`NIGHT-QUEUE` row says "induced from matrices"); the two agree, since `ψ` is a linear closed
embedding `M_2(CC_n) → Clf(Q)` (`isClosedEmbedding_psiLin`). The quotient `ℋ^{n+1} ≅ G/K`
remains as in `thm_h_as_sym_space` (a bijection of `G`-sets, not a diffeomorphism).

Proof (not the tex's, which passes through `O_{1,n+1}(ℝ)°` and maximal compactness of
`O_{n+1}(ℝ)°`): `ψ` is an injective linear map between finite-dimensional spaces, hence a closed
embedding carrying `SU_2(CC_n)` onto `K`; compactness and maximality then follow from
`SU2_maximal_compact` (`SymSpaceMaxCompact`). -/
theorem thm_h_as_sym_space_K_maximal_compact :
    IsCompact (Kspin p : Set (Spin p)) ∧
      (∀ K' : Subgroup (Spin p), IsCompact (K' : Set (Spin p)) → Kspin p ≤ K' → K' = Kspin p) ∧
      MulAction.stabilizer (Spin p) (iN : Hyp p) = Kspin p ∧
      Nonempty (stdSpinSubmonoid p ≃* Kspin p) ∧
      IsCompact (stdSpin p) ∧ Topology.IsClosedEmbedding (jStd p) :=
  ⟨isCompact_Kspin, fun _ hK hle => le_antisymm (le_Kspin_of_isCompact hK hle) hle,
    stabilizer_spin, ⟨stdSpinEquivK p⟩, isCompact_stdSpin, isClosedEmbedding_jStd⟩

end CliffAuto.Representability.SpinKCompact


