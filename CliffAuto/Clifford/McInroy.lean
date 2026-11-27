import CliffAuto.Clifford.GLGroup
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Category.Ring.Basic

/-!
# `thm:mcinroy` (Exceptional Isomorphism) of `cliff-revised-revision-01-auto.tex`

Theorem `thm:mcinroy` (L3767-3770 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`): for an `(n-1)`-ary
quadratic form `q` over `ℤ` and `Q = x^2 - yz + q`, there is an isomorphism
`SL_2(Clf_q) ≅ Spin_Q` of group schemes over `Spec ℤ`. Main declaration `thm_mcinroy`, with
the natural isomorphism `mcinroyIso : sl2Functor M ≅ spinFunctor M`.

The proof follows the paper (L3771-3775): `lem:pre-exceptional` and `lem:gl-is-group`
(`GLGroup.lean`) give the group isomorphisms `ψ_R = glgSL2EquivSpin (q_R)`; `ψ` commutes with
every ring homomorphism `R → S` (`glgPsiC_natural`), so the `ψ_R` form a natural isomorphism of
group functors (`mcinroyIso`); the Yoneda lemma (`Coyoneda.fullyFaithful`) turns it into an
isomorphism of representing schemes.

Auxiliary constructions: `cliffMap`, the ring map `Clf(V,Q) → Clf(V',Q')` over a ring map
`f : R → S` induced by an `f`-semilinear map of forms, with its compatibility with `*`, `'`,
the even part, and `Spin` (`cliffMap_mem_spin`); this makes `R ↦ SL_2(Clf(q_R))`
(`sl2Functor`) and `R ↦ Spin(Q_R)` (`spinFunctor`) functors. The functoriality of `SL_2` is
obtained from that of `Spin` through `ψ` and `glgPsiC_mem_spin_iff`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra CliffordAlgebra.EquivEven

section CliffMap

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
variable {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
variable (Q : QuadraticForm R V) (Q' : QuadraticForm S V')

/-- The ring map `Clf(V,Q) → Clf(V',Q')` over `f : R → S` induced by an `f`-semilinear
map `g : V → V'` with `Q'(g v) = f(Q v)`. -/
noncomputable def cliffMap (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v)) :
    CliffordAlgebra Q →+* CliffordAlgebra Q' := by
  letI : Algebra R (CliffordAlgebra Q') := ((algebraMap S (CliffordAlgebra Q')).comp f).toAlgebra'
    (fun c x => Algebra.commutes (f c) x)
  exact (CliffordAlgebra.lift Q ⟨
    { toFun := fun v => ι Q' (g v)
      map_add' := fun a b => by simp
      map_smul' := fun r v => by
        rw [g.map_smulₛₗ, map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra']
        rfl },
    fun v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ι_sq_scalar, hg, RingHom.algebraMap_toAlgebra']
      rfl⟩).toRingHom

variable {f Q Q'}

theorem cliffMap_ι (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v)) (v : V) :
    cliffMap f Q Q' g hg (ι Q v) = ι Q' (g v) := by
  simp [cliffMap]

theorem cliffMap_algebraMap (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v)) (r : R) :
    cliffMap f Q Q' g hg (algebraMap R _ r) = algebraMap S _ (f r) := by
  simp only [cliffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

theorem cliffMap_smul (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v)) (r : R)
    (x : CliffordAlgebra Q) :
    cliffMap f Q Q' g hg (r • x) = f r • cliffMap f Q Q' g hg x := by
  rw [Algebra.smul_def, map_mul, cliffMap_algebraMap, ← Algebra.smul_def]

omit [Module S V'] in
/-- Ring homomorphisms out of a Clifford algebra agreeing on scalars and vectors are equal. -/
theorem cliff_ringHom_ext {B : Type*} [Ring B] {F G : CliffordAlgebra Q →+* B}
    (h1 : ∀ r, F (algebraMap R _ r) = G (algebraMap R _ r)) (h2 : ∀ v, F (ι Q v) = G (ι Q v)) :
    F = G := by
  ext x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact h1 r
  | ι v => exact h2 v
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem cliffMap_unique (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (F : CliffordAlgebra Q →+* CliffordAlgebra Q')
    (h1 : ∀ r, F (algebraMap R _ r) = algebraMap S _ (f r)) (h2 : ∀ v, F (ι Q v) = ι Q' (g v)) :
    F = cliffMap f Q Q' g hg :=
  cliff_ringHom_ext (fun r => by rw [h1, cliffMap_algebraMap])
    (fun v => by rw [h2, cliffMap_ι])

theorem cliffMap_involute (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (x : CliffordAlgebra Q) :
    cliffMap f Q Q' g hg (involute x) = involute (cliffMap f Q Q' g hg x) := by
  have := cliff_ringHom_ext (F := (cliffMap f Q Q' g hg).comp (involute : CliffordAlgebra Q →ₐ[R] _).toRingHom)
    (G := (involute : CliffordAlgebra Q' →ₐ[S] _).toRingHom.comp (cliffMap f Q Q' g hg))
    (fun r => by simp [cliffMap_algebraMap]) (fun v => by simp [cliffMap_ι])
  exact congrArg (fun F => F x) this

theorem cliffMap_reverse (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (x : CliffordAlgebra Q) :
    cliffMap f Q Q' g hg (reverse x) = reverse (cliffMap f Q Q' g hg x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [cliffMap_algebraMap]
  | ι v => simp [cliffMap_ι]
  | mul a b ha hb => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem cliffMap_even (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    cliffMap f Q Q' g hg x ∈ evenOdd Q' 0 := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [cliffMap_algebraMap]; exact SetLike.algebraMap_mem_graded _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, cliffMap_ι, cliffMap_ι]
    exact zero_add (0 : ZMod 2) ▸ SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero Q' _ _) hx

theorem cliffMap_id_apply {Q₀ : QuadraticForm R V} (g : V →ₛₗ[RingHom.id R] V)
    (hg : ∀ v, Q₀ (g v) = RingHom.id R (Q₀ v)) (hid : ∀ v, g v = v) (x : CliffordAlgebra Q₀) :
    cliffMap (RingHom.id R) Q₀ Q₀ g hg x = x := by
  have := cliff_ringHom_ext (F := cliffMap (RingHom.id R) Q₀ Q₀ g hg) (G := RingHom.id _)
    (fun r => by rw [cliffMap_algebraMap]; rfl) (fun v => by rw [cliffMap_ι, hid]; rfl)
  exact congrArg (fun F => F x) this

theorem cliffMap_comp_apply {T : Type*} [CommRing T] (f₂ : S →+* T) {V'' : Type*}
    [AddCommGroup V''] [Module T V''] {Q'' : QuadraticForm T V''}
    (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (g₂ : V' →ₛₗ[f₂] V'') (hg₂ : ∀ v, Q'' (g₂ v) = f₂ (Q' v))
    (g₃ : V →ₛₗ[f₂.comp f] V'') (hg₃ : ∀ v, Q'' (g₃ v) = (f₂.comp f) (Q v))
    (h : ∀ v, g₃ v = g₂ (g v)) (x : CliffordAlgebra Q) :
    cliffMap (f₂.comp f) Q Q'' g₃ hg₃ x = cliffMap f₂ Q' Q'' g₂ hg₂ (cliffMap f Q Q' g hg x) := by
  have := cliff_ringHom_ext (F := cliffMap (f₂.comp f) Q Q'' g₃ hg₃)
    (G := (cliffMap f₂ Q' Q'' g₂ hg₂).comp (cliffMap f Q Q' g hg))
    (fun r => by simp [cliffMap_algebraMap]) (fun v => by simp [cliffMap_ι, h])
  exact congrArg (fun F => F x) this

/-- `F(span_R P) ⊆ span_S F(P)`. -/
theorem cliffMap_mem_span (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    {P : Set (CliffordAlgebra Q)} {x : CliffordAlgebra Q} (hx : x ∈ Submodule.span R P) :
    cliffMap f Q Q' g hg x ∈ Submodule.span S (cliffMap f Q Q' g hg '' P) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [cliffMap_smul]; exact Submodule.smul_mem _ _ hx

theorem cliffMap_mem_one (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    {x : CliffordAlgebra Q} (hx : x ∈ (1 : Submodule R (CliffordAlgebra Q))) :
    cliffMap f Q Q' g hg x ∈ (1 : Submodule S (CliffordAlgebra Q')) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  rw [cliffMap_algebraMap]
  exact Submodule.mem_one.2 ⟨_, rfl⟩

/-- An `S`-linear condition checked on the image of an `R`-spanning set holds on the
`S`-span. -/
theorem forall_mem_span_of {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N]
    [Module S N] {P : Set M} (L : M →ₗ[S] N) (T : Submodule S N) (h : ∀ p ∈ P, L p ∈ T) :
    ∀ x ∈ Submodule.span S P, L x ∈ T := by
  intro x hx
  have : Submodule.span S P ≤ T.comap L := Submodule.span_le.2 h
  exact this hx

end CliffMap

section Spin

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
variable {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
variable {Q : QuadraticForm R V} {Q' : QuadraticForm S V'}

theorem cliffMap_ι_mem_span (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (hspan : Submodule.span S (Set.range g) = ⊤) (w : V') :
    ι Q' w ∈ Submodule.span S (cliffMap f Q Q' g hg '' Set.range (ι Q)) := by
  have hw : w ∈ Submodule.span S (Set.range g) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact Submodule.subset_span ⟨ι Q v, ⟨v, rfl⟩, cliffMap_ι g hg v⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem cliffMap_mem_bigVec (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    {x : CliffordAlgebra Q} (hx : x ∈ glgBigVec Q) :
    cliffMap f Q Q' g hg x ∈ glgBigVec Q' := by
  refine Submodule.span_mono ?_ (cliffMap_mem_span g hg hx)
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | ⟨v, rfl⟩
  · rw [map_one]; exact Set.mem_insert _ _
  · rw [cliffMap_ι]; exact Set.mem_insert_of_mem _ ⟨_, rfl⟩

theorem cliffMap_mem_bigW (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    {x : CliffordAlgebra Q} (hx : x ∈ glgBigW Q) :
    cliffMap f Q Q' g hg x ∈ glgBigW Q' := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨g v, (cliffMap_ι g hg v).symm⟩

/-- `Spin` is functorial: `F(Spin(V,Q)) ⊆ Spin(V',Q')` when `g(V)` spans `V'`. -/
theorem cliffMap_mem_spin (g : V →ₛₗ[f] V') (hg : ∀ v, Q' (g v) = f (Q v))
    (hspan : Submodule.span S (Set.range g) = ⊤) {a : CliffordAlgebra Q}
    (ha : a ∈ glgSpin Q) : cliffMap f Q Q' g hg a ∈ glgSpin Q' := by
  obtain ⟨hev, ⟨hbar, hvec⟩, hns, hW⟩ := ha
  set F := cliffMap f Q Q' g hg
  let L : CliffordAlgebra Q' →ₗ[S] CliffordAlgebra Q' :=
    LinearMap.mulRight S (reverse (F a)) ∘ₗ LinearMap.mulLeft S (F a)
  have hL : ∀ x, L x = F a * x * reverse (F a) := fun x => rfl
  have hLF : ∀ x, L (F x) = F (a * x * reverse a) := fun x => by
    rw [hL, map_mul, map_mul, cliffMap_reverse]
  refine ⟨cliffMap_even g hg hev, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← cliffMap_reverse, ← cliffMap_involute, ← map_mul]
    exact cliffMap_mem_one g hg hbar
  · intro v hv
    rw [← hL]
    refine forall_mem_span_of L _ ?_ v hv
    rintro p (rfl | ⟨w, rfl⟩)
    · rw [← map_one F, hLF]
      exact cliffMap_mem_bigVec g hg (hvec 1 (Submodule.subset_span (Set.mem_insert _ _)))
    · refine forall_mem_span_of L _ ?_ _ (cliffMap_ι_mem_span g hg hspan w)
      rintro _ ⟨y, ⟨u, rfl⟩, rfl⟩
      rw [hLF]
      exact cliffMap_mem_bigVec g hg
        (hvec _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, rfl⟩)))
  · rw [← cliffMap_reverse, ← map_mul, hns, map_one]
  · rintro _ ⟨w, rfl⟩
    rw [← hL]
    refine forall_mem_span_of L _ ?_ _ (cliffMap_ι_mem_span g hg hspan w)
    rintro _ ⟨y, ⟨u, rfl⟩, rfl⟩
    rw [hLF]
    exact cliffMap_mem_bigW g hg (hW _ ⟨u, rfl⟩)

end Spin

/-! ### The forms `q_R` and `Q_R` and the maps induced by a ring homomorphism -/

section Concrete

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `q_R(x) = Σ_{i,j} M_{ij} x_i x_j` on `R^m`: the quadratic form over `ℤ` given by the
integer matrix `M`, base changed to `R`. -/
noncomputable def qR (R : Type*) [CommRing R] : QuadraticForm R (Fin m → R) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' R (M.map (Int.castRingHom R)))

/-- Every quadratic form over `ℤ` on `ℤ^m` is `q_ℤ` for some integer matrix, so `qR` covers
every `m`-ary quadratic form over `ℤ`. -/
theorem exists_matrix_qR (q : QuadraticForm ℤ (Fin m → ℤ)) : ∃ M : Matrix (Fin m) (Fin m) ℤ,
    qR M ℤ = q := by
  obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective q
  refine ⟨LinearMap.toMatrix₂' ℤ B, ?_⟩
  have : (LinearMap.toMatrix₂' ℤ B).map (Int.castRingHom ℤ) = LinearMap.toMatrix₂' ℤ B := by
    ext i j; simp
  rw [qR, this, Matrix.toLinearMap₂'_toMatrix']

theorem qR_apply (R : Type*) [CommRing R] (x : Fin m → R) :
    qR M R x = ∑ i, ∑ j, x i * (M i j : R) * x j := by
  simp only [qR, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply,
    Matrix.map_apply, eq_intCast, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem qR_map (x : Fin m → R) : qR M S (f ∘ x) = f (qR M R x) := by
  simp [qR_apply, map_sum, map_mul, map_intCast]

/-- `x ↦ f ∘ x : R^m → S^m`. -/
def gW : (Fin m → R) →ₛₗ[f] (Fin m → S) where
  toFun x := f ∘ x
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

/-- `f` on `W ⊕ Rf ⊕ Rg`. -/
def g1 : (Fin m → R) × (R × R) →ₛₗ[f] (Fin m → S) × (S × S) where
  toFun x := (f ∘ x.1, (f x.2.1, f x.2.2))
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- `f` on `W_Q = W ⊕ Rf ⊕ Rg ⊕ Re`. -/
def gQ : ((Fin m → R) × (R × R)) × R →ₛₗ[f] ((Fin m → S) × (S × S)) × S where
  toFun x := (g1 f x.1, f x.2)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem gW_apply (x : Fin m → R) : gW f x = f ∘ x := rfl
theorem g1_apply (x : (Fin m → R) × (R × R)) : g1 f x = (f ∘ x.1, (f x.2.1, f x.2.2)) := rfl
theorem gQ_apply (x : ((Fin m → R) × (R × R)) × R) : gQ f x = (g1 f x.1, f x.2) := rfl

theorem hgW (x : Fin m → R) : (-(qR M S)) (gW f x) = f ((-(qR M R)) x) := by
  simp [gW_apply, qR_map]

theorem hg1 (x : (Fin m → R) × (R × R)) :
    (-(bott1Form (qR M S))) (g1 f x) = f ((-(bott1Form (qR M R))) x) := by
  simp [g1_apply, qR_map]

theorem hgQ (x : ((Fin m → R) × (R × R)) × R) :
    glgQ (qR M S) (gQ f x) = f (glgQ (qR M R) x) := by
  simp only [glgQ, Q'_apply, gQ_apply, neg_apply, bott1Form_apply, g1_apply,
    map_sub, map_neg, map_mul]
  rw [qR_map]

/-- `Clf(q_R) → Clf(q_S)`. -/
noncomputable def FW : Clf (qR M R) →+* Clf (qR M S) := cliffMap f _ _ (gW f) (hgW M f)

/-- `Clf(q_R - yz) → Clf(q_S - yz)`. -/
noncomputable def F1 : BigClf1 (qR M R) →+* BigClf1 (qR M S) := cliffMap f _ _ (g1 f) (hg1 M f)

/-- `Clf(Q_R) → Clf(Q_S)`. -/
noncomputable def FQ : CliffordAlgebra (glgQ (qR M R)) →+* CliffordAlgebra (glgQ (qR M S)) :=
  cliffMap f _ _ (gQ f) (hgQ M f)

theorem span_range_gQ : Submodule.span S (Set.range (gQ (m := m) f)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨⟨w, y, z⟩, t⟩ -
  have hmem : ∀ v, gQ (m := m) f v ∈ Submodule.span S (Set.range (gQ (m := m) f)) :=
    fun v => Submodule.subset_span ⟨v, rfl⟩
  have e : (((w, y, z), t) : ((Fin m → S) × (S × S)) × S) =
      (∑ i, w i • gQ f ((Pi.single i 1, (0, 0)), 0)) + y • gQ f ((0, (1, 0)), 0) +
        z • gQ f ((0, (0, 1)), 0) + t • gQ f ((0, (0, 0)), 1) := by
    ext j <;> simp [gQ_apply, g1_apply, Finset.sum_apply, Pi.single_apply, Prod.fst_sum,
      Prod.snd_sum]
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem _)
  all_goals exact Submodule.smul_mem _ _ (hmem _)

end Concrete

/-! ### Naturality of `ψ` -/

section Natural

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem F1_incl (x : Clf (qR M R)) :
    F1 M f (bott1Incl (qR M R) x) = bott1Incl (qR M S) (FW M f x) := by
  have := cliff_ringHom_ext
    (F := (F1 M f).comp (bott1Incl (qR M R)).toRingHom)
    (G := (bott1Incl (qR M S)).toRingHom.comp (FW M f))
    (fun r => by simp [F1, FW, cliffMap_algebraMap])
    (fun w => by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Function.comp_apply, F1, FW, cliffMap_ι, bott1Incl_ι, g1_apply, gW_apply]
      simp
      rfl)
  exact congrArg (fun F => F x) this

theorem F1_bottF : F1 M f (bottF (qR M R)) = bottF (qR M S) := by
  simp [F1, cliffMap_ι, g1_apply]

theorem F1_bottG : F1 M f (bottG (qR M R)) = bottG (qR M S) := by
  simp [F1, cliffMap_ι, g1_apply]

theorem F1_iota (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    F1 M f (bott1Iota (qR M R) A) = bott1Iota (qR M S) ((FW M f).mapMatrix A) := by
  simp only [bott1Iota_apply, map_add, map_mul, F1_incl, F1_bottF, F1_bottG, parity,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [FW, cliffMap_involute]

theorem FQ_toEven (x : BigClf1 (qR M R)) :
    FQ M f (toEven (-(bott1Form (qR M R))) x : CliffordAlgebra (glgQ (qR M R))) =
      (toEven (-(bott1Form (qR M S))) (F1 M f x) : CliffordAlgebra (glgQ (qR M S))) := by
  have := cliff_ringHom_ext
    (F := (FQ M f).comp ((CliffordAlgebra.even (glgQ (qR M R))).val.toRingHom.comp
      (toEven (-(bott1Form (qR M R)))).toRingHom))
    (G := ((CliffordAlgebra.even (glgQ (qR M S))).val.toRingHom.comp
      (toEven (-(bott1Form (qR M S)))).toRingHom).comp (F1 M f))
    (fun r => by simp [F1, FQ, cliffMap_algebraMap])
    (fun w => by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Function.comp_apply, Subalgebra.coe_val, toEven_ι, F1, FQ, cliffMap_ι, map_mul]
      simp only [e0, v, LinearMap.comp_apply, LinearMap.inl_apply, cliffMap_ι, gQ_apply,
        map_zero, map_one])
  exact congrArg (fun F => F x) this

/-- `ψ` is natural in `R`: `ψ_S(f_* A) = f_*(ψ_R A)`. -/
theorem glgPsiC_natural (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    glgPsiC (qR M S) ((FW M f).mapMatrix A) = FQ M f (glgPsiC (qR M R) A) := by
  simp only [glgPsiC, glgPsi, AlgEquiv.trans_apply, bottPhi_coe]
  rw [FQ_toEven, F1, cliffMap_involute, ← F1, F1_iota]

end Natural

/-! ### The group functors `SL_2(Clf_q)` and `Spin_Q` and the natural isomorphism `ψ` -/

section Functors

open CategoryTheory

universe u

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

theorem FW_id {R : Type*} [CommRing R] (x : Clf (qR M R)) : FW M (RingHom.id R) x = x :=
  cliffMap_id_apply _ _ (fun _ => rfl) x

theorem FW_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (f₂ : S →+* T) (x : Clf (qR M R)) : FW M (f₂.comp f) x = FW M f₂ (FW M f x) :=
  cliffMap_comp_apply f₂ _ _ _ _ _ _ (fun _ => rfl) x

theorem FQ_id {R : Type*} [CommRing R] (x : CliffordAlgebra (glgQ (qR M R))) :
    FQ M (RingHom.id R) x = x :=
  cliffMap_id_apply _ _ (fun _ => rfl) x

theorem FQ_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (f₂ : S →+* T) (x : CliffordAlgebra (glgQ (qR M R))) :
    FQ M (f₂.comp f) x = FQ M f₂ (FQ M f x) :=
  cliffMap_comp_apply f₂ _ _ _ _ _ _ (fun _ => rfl) x

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem FQ_mem_spin {z : CliffordAlgebra (glgQ (qR M R))} (hz : z ∈ glgSpin (glgQ (qR M R))) :
    FQ M f z ∈ glgSpin (glgQ (qR M S)) :=
  cliffMap_mem_spin (gQ f) (hgQ M f) (span_range_gQ f) hz

theorem FW_mem_sl2 {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : A ∈ glgSL2 (qR M R)) :
    (FW M f).mapMatrix A ∈ glgSL2 (qR M S) := by
  rw [← glgPsiC_mem_spin_iff, glgPsiC_natural]
  exact FQ_mem_spin M f ((glgPsiC_mem_spin_iff A).2 hA)

/-- `SL_2(Clf(q_R)) → SL_2(Clf(q_S))`, entrywise. -/
noncomputable def sl2Map : glgSL2Subgroup (qR M R) →* glgSL2Subgroup (qR M S) where
  toFun g :=
    have h := FW_mem_sl2 M f ((glgSL2Subgroup_mem_iff _).1 g.2)
    ⟨⟨_, (glgGL2Submonoid_mem _).2 h.1⟩, (glgSL2Subgroup_mem_iff _).2 h⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (FW M f).mapMatrix))
  map_mul' g h := Subtype.ext (Subtype.ext (map_mul (FW M f).mapMatrix
    ((g : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) (Clf (qR M R)))
    ((h : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) (Clf (qR M R)))))

/-- `Spin(Q_R) → Spin(Q_S)`. -/
noncomputable def spinMap : glgSpinSubmonoid (qR M R) →* glgSpinSubmonoid (qR M S) where
  toFun z := ⟨FQ M f z, FQ_mem_spin M f z.2⟩
  map_one' := Subtype.ext (map_one (FQ M f))
  map_mul' z w := Subtype.ext (map_mul (FQ M f) (z : CliffordAlgebra (glgQ (qR M R))) w)

theorem sl2Map_coe (g : glgSL2Subgroup (qR M R)) :
    (((sl2Map M f g : glgSL2Subgroup (qR M S)) : glgGL2Submonoid (qR M S)) :
      Matrix (Fin 2) (Fin 2) (Clf (qR M S))) =
      (FW M f).mapMatrix ((g : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) _) := rfl

theorem spinMap_coe (z : glgSpinSubmonoid (qR M R)) :
    ((spinMap M f z : glgSpinSubmonoid (qR M S)) : CliffordAlgebra (glgQ (qR M S))) =
      FQ M f z := rfl

/-- The group functor `SL_2(Clf_q) : R ↦ SL_2(Clf(q_R))` on commutative rings. -/
noncomputable def sl2Functor : CommRingCat.{u} ⥤ MonCat.{u} where
  obj R := MonCat.of (glgSL2Subgroup (qR M R))
  map f := MonCat.ofHom (sl2Map M f.hom)
  map_id R := by
    apply MonCat.hom_ext; ext g : 1
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    exact FW_id M _
  map_comp f g := by
    apply MonCat.hom_ext; ext x : 1
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    exact FW_comp M f.hom g.hom _

/-- The group functor `Spin_Q : R ↦ Spin(Q_R)` on commutative rings. -/
noncomputable def spinFunctor : CommRingCat.{u} ⥤ MonCat.{u} where
  obj R := MonCat.of (glgSpinSubmonoid (qR M R))
  map f := MonCat.ofHom (spinMap M f.hom)
  map_id R := by
    apply MonCat.hom_ext; ext z : 1
    exact Subtype.ext (FQ_id M _)
  map_comp f g := by
    apply MonCat.hom_ext; ext z : 1
    exact Subtype.ext (FQ_comp M f.hom g.hom _)

/-- The natural isomorphism `ψ : SL_2(Clf_q) ≅ Spin_Q` of group functors. -/
noncomputable def mcinroyIso : sl2Functor.{u} M ≅ spinFunctor.{u} M :=
  NatIso.ofComponents (fun R => (glgSL2EquivSpin (qR M R)).toMonCatIso) (by
    intro R S f
    apply MonCat.hom_ext; ext g : 1
    exact Subtype.ext (glgPsiC_natural M f.hom _))

end Functors

section Main

open CategoryTheory Opposite AlgebraicGeometry

universe u

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

theorem mcinroyIso_hom_app (R : CommRingCat.{u}) (g : glgSL2Subgroup (qR M R)) :
    (((show glgSpinSubmonoid (qR M R) from ((mcinroyIso M).hom.app R).hom g) :
        CliffordAlgebra (glgQ (qR M R)))) =
      glgPsiC (qR M R) ((g : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) _) := rfl

/-- `thm:mcinroy` (theorem at L3767-3770 of `cliff-revised-revision-01-auto.tex`):

  "Let `q` be an `(n-1)`-ary quadratic form and let `Q = x^2-yz+q`. There is an isomorphism
  `SL_2(Clf_q) → Spin_Q` as group schemes over `Spec(ℤ)`."

Here `q = q_ℤ` is given by an integer matrix `M` on `ℤ^m`, `m = n - 1` (`qR`; every form
arises this way, `exists_matrix_qR`), `q_R(x) = Σ M_ij x_i x_j`. The group functors are
`sl2Functor M : R ↦ SL_2(Clf(q_R))` (`def:gl2`, `glgSL2Subgroup`) and
`spinFunctor M : R ↦ Spin(Q_R)` (`defn:spin`, `glgSpinSubmonoid`) on `CommRingCat`.

Conjuncts: (1) the natural isomorphism `mcinroyIso M : sl2Functor M ≅ spinFunctor M` has
components `ψ_R` (`glgPsiC`, the map of `lem:pre-exceptional`); (2) Yoneda: whenever affine
schemes `Spec A`, `Spec B` represent the two functors (`eA`, `eB`, points on affine test
schemes, i.e. `Hom(A, R)`), there is a ring isomorphism `φ : B ≅ A` such that `Spec φ` is an
isomorphism `Spec A ≅ Spec B` (over `Spec ℤ`, automatically) and on `R`-points it is `ψ_R`.
Since `ψ_R` is multiplicative, this isomorphism respects the group laws the representing
schemes carry from the functors.

Divergences:
1. Representability is not proved here: the existence of the representing affine group
   schemes is `thm:group-schemes` (a separate claim, not formalized), so it enters as the
   hypotheses `eA`, `eB` of conjunct (2). Schemes are compared through their points on affine
   test schemes, which suffices for the affine schemes of `thm:group-schemes`.
2. The functors take values in `MonCat`, not `Grp`; their values are groups
   (`glgSL2Subgroup` is a subgroup, and `Spin(Q_R)` is isomorphic to it), and a monoid
   isomorphism of groups is a group isomorphism.
3. Sign convention as in `GLGroup.lean`: the paper's `Clf(Q)` is Mathlib's
   `CliffordAlgebra (glgQ q)` with `glgQ q = -Q` on `W_Q = (ℤ^m × (R × R)) × R`, and the
   paper's `Clf(q)` is `CliffordAlgebra (-q)`.
4. `ψ` is `φ ∘ ι` (`glgPsi`); the formula `eqn:psi-map` is not restated. The naturality of `ψ`
   ("compatible with every ring homomorphism") is proved from that definition. -/
theorem thm_mcinroy :
    (∀ (R : CommRingCat.{u}) (g : glgSL2Subgroup (qR M R)),
      (((show glgSpinSubmonoid (qR M R) from ((mcinroyIso M).hom.app R).hom g) :
        CliffordAlgebra (glgQ (qR M R)))) =
        glgPsiC (qR M R) ((g : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) _)) ∧
    (∀ (A B : CommRingCat.{u})
      (eA : coyoneda.obj (op A) ≅ sl2Functor.{u} M ⋙ forget MonCat)
      (eB : coyoneda.obj (op B) ≅ spinFunctor.{u} M ⋙ forget MonCat),
      ∃ φ : B ≅ A,
        (∀ (R : CommRingCat.{u}) (x : A ⟶ R),
          eB.hom.app R (φ.hom ≫ x) = ((mcinroyIso M).hom.app R).hom (eA.hom.app R x)) ∧
        IsIso (Spec.map φ.hom)) := by
  refine ⟨mcinroyIso_hom_app M, fun A B eA eB => ?_⟩
  let N : coyoneda.obj (op A) ≅ coyoneda.obj (op B) :=
    eA ≪≫ Functor.isoWhiskerRight (mcinroyIso M) (forget MonCat) ≪≫ eB.symm
  let e : op A ≅ op B := Coyoneda.fullyFaithful.preimageIso N
  refine ⟨e.unop, fun R x => ?_, inferInstance⟩
  have h : coyoneda.map e.hom = N.hom := Coyoneda.fullyFaithful.map_preimage N.hom
  have h2 := congrArg (fun F => F.app R x) h
  change e.hom.unop ≫ x = _ at h2
  rw [Iso.unop_hom, h2]
  simp [N]

end Main

end CliffAuto.Clifford
