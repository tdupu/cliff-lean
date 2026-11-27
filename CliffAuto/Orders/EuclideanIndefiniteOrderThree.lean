import CliffAuto.Orders.EuclideanIndefiniteOrder
import CliffAuto.Orders.EuclideanBridgeFull

/-!
# All three copies of `def:clifford-euclidean` on one genuine order of `Clf(x² - y²)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`def:clifford-euclidean` (L2947-2960). The `R^mon` reading at L2944 ("`R^mon` denotes the
Clifford monoid of an order of a Clifford algebra `R` (Definition `defn:CliffordGroup`)") and
the reading `C^mon = C^× ∪ {0}` at L404. NIGHT-QUEUE item 30.

Item 28 (`Orders/EuclideanIndefiniteOrder.lean`) compared two copies on the order
`stdO = ℤ⟨e₁, e₂⟩` of `Clf(ℚ², x² - y²)`. This file adds the third copy,
`Orders.Clifford.IsRightCliffordEuclidean(With)`, on the same order.

## Setting

* `d₃ = ![1, -1]`. `Orders.Clifford.Clf d₃ = CliffordAlgebra (mathlibForm d₃)` has generators
  `i₁² = -1`, `i₂² = 1`, like `e₁, e₂` in `Clf qf` (`qf = x² - y²`, `Clf q = CliffordAlgebra (-q)`).
* `iso : -(wSumSq d₃) ≅ -qf` is the isometry `Fin 2 → ℚ ≃ ℚ × ℚ`, `v ↦ (v 0, v 1)`;
  `phi iso : Clf (wSumSq d₃) ≃ₐ Clf qf` (`CliffordAlgebra.equivOfIsometry`) sends basis vectors
  to basis vectors (`Phi_gen₀`, `Phi_gen₁` for the composite with `Units.clfEquiv d₃`).
* `stdO3 ⊆ Orders.Clifford.Clf d₃` is the pull-back of `stdO` along
  `phi iso ∘ Units.clfEquiv d₃`; its image `mapO d₃ stdO3 ⊆ Clf (wSumSq d₃)`
  (`EuclideanBridgeFull.mapO`) is the pull-back of `stdO` along `phi iso` (`mapO_stdO3`).
  `cliffordOrder_le_stdO3`: the Clifford order `ℤ[i₁, i₂]` of `Orders.Clifford` lies in `stdO3`.

## Results

* Transport (any isometry `e : -q₁ ≅ -q₂` of rational forms): `phi e` preserves `Vec`, the
  transpose, Clifford conjugation, `defn:CliffordGroup`'s `cliffordMonoid` (`phi_mem_monoid`)
  and the generated monoid `InMon` (`phi_inMon`); the `CoveringRadius` predicate pulls back
  (`covering_comap`), and so does the `WeakEuclidean` one (`weak_comap`), so
  `¬ WeakEuclidean` pulls back too (`not_weak_comap`). Orders pull back along algebra
  isomorphisms (`isOrder_comap`).
* On `stdO` the one-sided and two-sided zero-divisor readings agree (`zd_oneSided`), which is
  the hypothesis `hzd` of `EuclideanBridgeFull.ordersWith_iff_coveringWith`.
* `three_copies_stdO3` (main theorem): `stdO3` is an order (`IsOrder`), `*`-stable in the
  `Orders.Clifford` sense, and
  - `Orders.Clifford.IsRightCliffordEuclideanWith stdO3 N3` **holds**
    (`N3 = |nrd| ∘ phi iso ∘ Units.clfEquiv d₃`);
  - `CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₃) (mapO d₃ stdO3) (N3 ∘ e⁻¹)`
    **holds**, and is equivalent to the `Orders.Clifford` statement;
  - `¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₃ stdO3)`: the `C^× ∪ {0}` copy
    **fails for every norm**;
  - the same two verdicts on `stdO ⊆ Clf qf` itself (item 28).

So on this one order: `CoveringRadius` ✓, `Orders.Clifford` ✓, `WeakEuclidean` ✗. The two
`defn:CliffordGroup` copies agree (as expected); only the `C^× ∪ {0}` reading of `R^mon`
differs.

## Divergences

* The order is the transport of `stdO`; that `stdO3` *equals* `Orders.Clifford.cliffordOrder d₃`
  (rather than only containing it) is not proved here.
* Only the right-hand copies are compared; "weakly Clifford-Euclidean" (extra hypothesis
  `xR + yR = R`, L2959) is not formalized in any copy.
* `def:clifford-euclidean` says `N : R^mon → ℕ`; all copies take `N` on the whole algebra and
  only use its values on `R^mon`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.EuclideanIndefiniteOrderThree

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Orders.EuclideanIndefiniteOrder (qf qf_apply stdO eE IsIntQ nq cj mul_cj_self
  zd_iff covering_stdO not_weak_stdO isOrder_stdO e₁_mem e₂_mem)
open CliffAuto.Orders.EuclideanBridgeFull (mapO mem_mapO)

/-! ### Orders pull back along algebra isomorphisms -/

theorem isOrder_comap {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (f : A ≃ₐ[ℚ] B) {O : Subring B} (hO : IsOrder O) :
    IsOrder (O.comap f.toRingEquiv.toRingHom) := by
  obtain ⟨hfg, hadj⟩ := hO
  have hset : ((O.comap f.toRingEquiv.toRingHom : Subring A) : Set A) =
      f.symm '' (O : Set B) := by
    ext y
    constructor
    · intro hy
      exact ⟨f y, hy, f.symm_apply_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change f (f.symm x) ∈ O
      rwa [f.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · have : IsAddFG O.toAddSubgroup := hfg
    let g : O.toAddSubgroup →+ (O.comap f.toRingEquiv.toRingHom).toAddSubgroup :=
      { toFun := fun x => ⟨f.symm x, by
          change f (f.symm x) ∈ O
          rw [f.apply_symm_apply]; exact x.2⟩
        map_zero' := by ext; exact map_zero f.symm
        map_add' := fun a b => by ext; exact map_add f.symm (a : B) (b : B) }
    exact IsAddFG.of_surjective g fun y =>
      ⟨⟨f y, y.2⟩, by ext; exact f.symm_apply_apply (y : A)⟩
  · rw [hset, eq_top_iff]
    intro z _
    have h1 := Algebra.adjoin_image ℚ f.symm.toAlgHom (O : Set B)
    have h2 : z ∈ (Algebra.adjoin ℚ (O : Set B)).map f.symm.toAlgHom :=
      Subalgebra.mem_map.2 ⟨f z, by rw [hadj]; trivial, by simp⟩
    rw [← h1] at h2
    exact h2

/-! ### Transport along an isometry -/

section MapInvolutions

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
  {Q₁ : QuadraticForm ℚ V₁} {Q₂ : QuadraticForm ℚ V₂}

/-- Copied from `CliffAuto/Representability/SpinPerpStandard.lean` (`SpinTransport.map_reverse`),
specialized to `ℚ`. -/
theorem map_reverse' (f : Q₁ →qᵢ Q₂) (a : CliffordAlgebra Q₁) :
    map f (reverse a) = reverse (map f a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp only [reverse.commutes, AlgHom.commutes]
  | ι w => rw [reverse_ι, map_apply_ι, reverse_ι]
  | mul a b ha hb => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- Copied from `CliffAuto/Representability/SpinPerpStandard.lean`
(`SpinTransport.map_involute`), specialized to `ℚ`. -/
theorem map_involute' (f : Q₁ →qᵢ Q₂) (a : CliffordAlgebra Q₁) :
    map f (involute a) = involute (map f a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι w => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end MapInvolutions

section Transport

variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]
  {q₁ : QuadraticForm ℚ W₁} {q₂ : QuadraticForm ℚ W₂} (e : (-q₁).IsometryEquiv (-q₂))

/-- The algebra isomorphism `Clf q₁ ≃ Clf q₂` induced by an isometry `-q₁ ≅ -q₂`. -/
noncomputable abbrev phi : Clf q₁ ≃ₐ[ℚ] Clf q₂ := equivOfIsometry e

theorem phi_ι (w : W₁) : phi e (clfι q₁ w) = clfι q₂ (e w) := by
  rw [phi, equivOfIsometry_apply, map_apply_ι]; rfl

theorem phi_transpose (x : Clf q₁) : phi e (transpose q₁ x) = transpose q₂ (phi e x) := by
  simp only [phi, transpose, equivOfIsometry_apply]; exact map_reverse' _ x

theorem phi_bar (x : Clf q₁) : phi e (bar q₁ x) = bar q₂ (phi e x) := by
  simp only [bar_apply, phi, equivOfIsometry_apply, map_involute', map_reverse']

theorem phi_symm_apply (z : Clf q₂) : phi e (phi e.symm z) = z := by
  rw [phi, phi, ← equivOfIsometry_symm, AlgEquiv.apply_symm_apply]

theorem phi_mem_Vec (x : Clf q₁) : phi e x ∈ Vec q₂ ↔ x ∈ Vec q₁ := by
  rw [mem_Vec_iff, mem_Vec_iff]
  constructor
  · rintro ⟨r, w, h⟩
    refine ⟨r, e.symm w, (phi e).injective ?_⟩
    rw [h, map_add, AlgEquiv.commutes, phi_ι]
    congr 2
    exact (e.toLinearEquiv.apply_symm_apply w).symm
  · rintro ⟨r, w, rfl⟩
    exact ⟨r, e w, by rw [map_add, AlgEquiv.commutes, phi_ι]⟩

theorem phi_isScalar (y : Clf q₁) : IsScalar q₂ (phi e y) ↔ IsScalar q₁ y := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, (phi e).injective (by rw [hr, AlgEquiv.commutes])⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, AlgEquiv.commutes _ _⟩

theorem phi_nrd (x : Clf q₁) : phi e (nrd q₁ x) = nrd q₂ (phi e x) := by
  rw [nrd, nrd, map_mul, phi_bar]

/-- `phi e` matches the `defn:CliffordGroup` monoids. -/
theorem phi_mem_monoid (x : Clf q₁) :
    phi e x ∈ cliffordMonoid q₂ ↔ x ∈ cliffordMonoid q₁ := by
  change (IsScalar q₂ (nrd q₂ (phi e x)) ∧
      ∀ v ∈ Vec q₂, phi e x * v * transpose q₂ (phi e x) ∈ Vec q₂) ↔
    (IsScalar q₁ (nrd q₁ x) ∧ ∀ v ∈ Vec q₁, x * v * transpose q₁ x ∈ Vec q₁)
  rw [← phi_nrd, phi_isScalar]
  refine and_congr Iff.rfl ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [← phi_mem_Vec e, map_mul, map_mul, phi_transpose]
    exact h _ ((phi_mem_Vec e v).2 hv)
  · obtain ⟨u, rfl⟩ := (phi e).surjective v
    rw [← phi_transpose, ← map_mul, ← map_mul, phi_mem_Vec]
    exact h u ((phi_mem_Vec e u).1 hv)

/-- `phi e` maps the generated monoid `C^× ∪ {0}` (`InMon`, L404) into itself. -/
theorem phi_inMon {x : Clf q₁} (h : InMon q₁ x) : InMon q₂ (phi e x) := by
  rcases h with rfl | ⟨u, hu, rfl⟩
  · left; exact map_zero _
  · right
    refine ⟨Units.map (phi e).toRingEquiv.toMonoidHom u, ?_, rfl⟩
    have : (vecGroup q₁).map (Units.map (phi e).toRingEquiv.toMonoidHom) ≤ vecGroup q₂ := by
      rw [vecGroup, MonoidHom.map_closure]
      apply Subgroup.closure_mono
      rintro _ ⟨v, hv, rfl⟩
      exact (phi_mem_Vec e (v : Clf q₁)).2 hv
    exact this ⟨u, hu, rfl⟩

theorem phi_inMon_iff (x : Clf q₁) : InMon q₂ (phi e x) ↔ InMon q₁ x := by
  refine ⟨fun h => ?_, phi_inMon e⟩
  have := phi_inMon e.symm h
  rwa [phi, phi, ← equivOfIsometry_symm, AlgEquiv.symm_apply_apply] at this

/-- The pull-back of a subring of `Clf q₂` along `phi e`. -/
noncomputable def comapO (O : Subring (Clf q₂)) : Subring (Clf q₁) :=
  O.comap (phi e).toRingEquiv.toRingHom

theorem mem_comapO {O : Subring (Clf q₂)} {x : Clf q₁} : x ∈ comapO e O ↔ phi e x ∈ O :=
  Iff.rfl

theorem comapO_symm (O : Subring (Clf q₂)) : comapO e.symm (comapO e O) = O := by
  ext z
  change phi e (phi e.symm z) ∈ O ↔ z ∈ O
  rw [phi_symm_apply]

theorem zd_comap (O : Subring (Clf q₂)) (x : Clf q₁) :
    CoveringRadius.IsZeroDivisorIn q₁ (comapO e O) x ↔
      CoveringRadius.IsZeroDivisorIn q₂ O (phi e x) := by
  constructor
  · rintro ⟨y, hy, hy0, h⟩
    refine ⟨phi e y, hy, fun h0 => hy0 ((phi e).injective (by rw [h0, map_zero])), ?_⟩
    rcases h with h | h
    · left; rw [← map_mul, h, map_zero]
    · right; rw [← map_mul, h, map_zero]
  · rintro ⟨y, hy, hy0, h⟩
    obtain ⟨y, rfl⟩ := (phi e).surjective y
    refine ⟨y, hy, fun h0 => hy0 (by rw [h0, map_zero]), ?_⟩
    rcases h with h | h
    · left; apply (phi e).injective; rw [map_mul, h, map_zero]
    · right; apply (phi e).injective; rw [map_mul, h, map_zero]

theorem weak_zd_comap (O : Subring (Clf q₂)) (x : Clf q₁) :
    WeakEuclidean.IsZeroDivisorIn (comapO e O) x ↔
      WeakEuclidean.IsZeroDivisorIn O (phi e x) :=
  zd_comap e O x

theorem oneSided_comap (O : Subring (Clf q₂)) (x : Clf q₁) :
    (∃ y ∈ comapO e O, y ≠ 0 ∧ x * y = 0) ↔ (∃ y ∈ O, y ≠ 0 ∧ phi e x * y = 0) := by
  constructor
  · rintro ⟨y, hy, hy0, h⟩
    exact ⟨phi e y, hy, fun h0 => hy0 ((phi e).injective (by rw [h0, map_zero])),
      by rw [← map_mul, h, map_zero]⟩
  · rintro ⟨y, hy, hy0, h⟩
    obtain ⟨y, rfl⟩ := (phi e).surjective y
    exact ⟨y, hy, fun h0 => hy0 (by rw [h0, map_zero]),
      (phi e).injective (by rw [map_mul, h, map_zero])⟩

/-- The `CoveringRadius` copy (`defn:CliffordGroup` monoid) pulls back along `phi e`. -/
theorem covering_comap {O : Subring (Clf q₂)} {N : Clf q₂ → ℕ}
    (h : CoveringRadius.IsRightCliffordEuclideanWith q₂ O N) :
    CoveringRadius.IsRightCliffordEuclideanWith q₁ (comapO e O) (fun x => N (phi e x)) := by
  obtain ⟨hS, hZ, hD⟩ := h
  refine ⟨fun x hx => ?_, fun x hx hxm => ?_, fun x hx hxm y hy hym hpos hxy => ?_⟩
  · change phi e (transpose q₁ x) ∈ O
    rw [phi_transpose]; exact hS _ hx
  · rw [zd_comap]; exact hZ _ hx ((phi_mem_monoid e x).2 hxm)
  · obtain ⟨hxyO, hxyV⟩ := hxy
    have h1 : phi e x * transpose q₂ (phi e y) ∈ (O : Set (Clf q₂)) ∩ Vec q₂ := by
      rw [← phi_transpose, ← map_mul]
      exact ⟨hxyO, (phi_mem_Vec e _).2 hxyV⟩
    obtain ⟨c, ⟨hcO, hcV⟩, r, hrO, hrm, hyeq, hlt⟩ :=
      hD _ hx ((phi_mem_monoid e x).2 hxm) _ hy ((phi_mem_monoid e y).2 hym) hpos h1
    obtain ⟨c, rfl⟩ := (phi e).surjective c
    obtain ⟨r, rfl⟩ := (phi e).surjective r
    exact ⟨c, ⟨hcO, (phi_mem_Vec e c).1 hcV⟩, r, hrO, (phi_mem_monoid e r).1 hrm,
      (phi e).injective (by rw [map_add, map_mul]; exact hyeq), hlt⟩

variable [FiniteDimensional ℚ W₁] [FiniteDimensional ℚ W₂]

/-- The `WeakEuclidean` copy (`C^× ∪ {0}` monoid) pulls back along `phi e`. -/
theorem weak_comap {O : Subring (Clf q₂)} {N : Clf q₂ → ℕ}
    (h : WeakEuclidean.IsRightCliffordEuclideanWith O N) :
    WeakEuclidean.IsRightCliffordEuclideanWith (comapO e O) (fun x => N (phi e x)) := by
  obtain ⟨hS, hZ, hD⟩ := h
  refine ⟨?_, fun x hx hxm => ?_, fun x hx hxm y hy hym hpos hxyO hxyV => ?_⟩
  · rw [EuclideanBridgeFull.isStarStable_iff_starStable] at hS ⊢
    intro x hx
    change phi e (transpose q₁ x) ∈ O
    rw [phi_transpose]; exact hS _ hx
  · rw [weak_zd_comap]; exact hZ _ hx (phi_inMon e hxm)
  · have h1 : phi e x * transpose q₂ (phi e y) ∈ O := by
      rw [← phi_transpose, ← map_mul]; exact hxyO
    have h2 : phi e x * transpose q₂ (phi e y) ∈ Vec q₂ := by
      rw [← phi_transpose, ← map_mul, phi_mem_Vec]; exact hxyV
    obtain ⟨t, htO, htV, r, hrO, hrm, hyeq, hlt⟩ :=
      hD _ hx (phi_inMon e hxm) _ hy (phi_inMon e hym) hpos h1 h2
    obtain ⟨t, rfl⟩ := (phi e).surjective t
    obtain ⟨r, rfl⟩ := (phi e).surjective r
    exact ⟨t, htO, (phi_mem_Vec e t).1 htV, r, hrO, (phi_inMon_iff e r).1 hrm,
      (phi e).injective (by rw [map_add, map_mul]; exact hyeq), hlt⟩

/-- Failure of the `WeakEuclidean` copy pulls back along `phi e`. -/
theorem not_weak_comap {O : Subring (Clf q₂)}
    (h : ¬ WeakEuclidean.IsRightCliffordEuclidean O) :
    ¬ WeakEuclidean.IsRightCliffordEuclidean (comapO e O) := by
  rintro ⟨N, hN⟩
  have := weak_comap e.symm hN
  rw [comapO_symm] at this
  exact h ⟨_, this⟩

end Transport

/-! ### One-sided zero-divisors on `stdO` -/

/-- On `stdO`, the one-sided reading of "zero-divisor" (`Orders.Clifford`) agrees with the
two-sided one (`CoveringRadius`, `WeakEuclidean`). -/
theorem zd_oneSided {x : Clf qf} (hx : x ∈ stdO) :
    CoveringRadius.IsZeroDivisorIn qf stdO x ↔ ∃ y ∈ stdO, y ≠ 0 ∧ x * y = 0 := by
  refine ⟨fun h => ?_, fun ⟨y, hy, hy0, h⟩ => ⟨y, hy, hy0, Or.inl h⟩⟩
  have hn := (zd_iff hx).1 h
  by_cases hx0 : x = 0
  · exact ⟨1, one_mem _, one_ne_zero, by rw [hx0, zero_mul]⟩
  have hx' := hx
  obtain ⟨a, b, c, d, h'⟩ := hx'
  refine ⟨eE.symm (cj (eE x)), ?_, ?_, ?_⟩
  · change IsIntQ (eE (eE.symm (cj (eE x))))
    rw [eE.apply_symm_apply, h']
    exact ⟨a, -b, -c, -d, by simp [cj]⟩
  · intro h0
    apply hx0
    have h1 : cj (eE x) = 0 := by rw [← eE.apply_symm_apply (cj (eE x)), h0, map_zero]
    have h2 : eE x = 0 := by
      have := congrArg cj h1
      rw [show cj (cj (eE x)) = eE x by simp [cj]] at this
      rw [this]; ext <;> simp [cj]
    rw [← eE.symm_apply_apply x, h2, map_zero]
  · apply eE.injective
    rw [map_mul, eE.apply_symm_apply, mul_cj_self, hn, map_zero]; rfl

/-! ### The model `Orders.Clifford.Clf ![1, -1]` -/

/-- The weights `d₃ = (1, -1)`: `i₁² = -1`, `i₂² = 1`. -/
def d₃ : Fin 2 → ℚ := ![1, -1]

/-- The isometry `(Fin 2 → ℚ, -(y₁² - y₂²)) ≅ (ℚ × ℚ, -(x² - y²))`, `v ↦ (v 0, v 1)`. -/
def iso : (-(wSumSq d₃)).IsometryEquiv (-qf) where
  toLinearEquiv := LinearEquiv.piFinTwo ℚ (fun _ => ℚ)
  map_app' v := by
    change -(qf (v 0, v 1)) = -(wSumSq d₃ v)
    rw [qf_apply]
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, d₃]
    ring

/-- The composite `Orders.Clifford.Clf d₃ ≃ₐ Clf (wSumSq d₃) ≃ₐ Clf qf`. -/
noncomputable abbrev Φ : CliffAuto.Orders.Clifford.Clf d₃ ≃ₐ[ℚ] Clf qf :=
  (Units.clfEquiv d₃).trans (phi iso)

theorem Phi_gen₀ : Φ (CliffAuto.Orders.Clifford.gen d₃ 0) = clfι qf (1, 0) := by
  rw [AlgEquiv.trans_apply, CliffAuto.Orders.Clifford.gen, Units.clfEquiv_ι, ← clfι, phi_ι]
  rfl

theorem Phi_gen₁ : Φ (CliffAuto.Orders.Clifford.gen d₃ 1) = clfι qf (0, 1) := by
  rw [AlgEquiv.trans_apply, CliffAuto.Orders.Clifford.gen, Units.clfEquiv_ι, ← clfι, phi_ι]
  rfl

/-- The order `stdO` transported to `Orders.Clifford.Clf d₃`. -/
noncomputable def stdO3 : Subring (CliffAuto.Orders.Clifford.Clf d₃) :=
  (comapO iso stdO).comap (Units.clfEquiv d₃).toRingEquiv.toRingHom

theorem mem_stdO3 {x : CliffAuto.Orders.Clifford.Clf d₃} : x ∈ stdO3 ↔ Φ x ∈ stdO := Iff.rfl

theorem mapO_stdO3 : mapO d₃ stdO3 = comapO iso stdO := by
  ext y
  rw [mem_mapO]
  change phi iso (Units.clfEquiv d₃ ((Units.clfEquiv d₃).symm y)) ∈ stdO ↔ phi iso y ∈ stdO
  rw [AlgEquiv.apply_symm_apply]

theorem isOrder_stdO3 : IsOrder stdO3 :=
  isOrder_comap _ (isOrder_comap _ isOrder_stdO)

theorem cliffordOrder_le_stdO3 : CliffAuto.Orders.Clifford.cliffordOrder d₃ ≤ stdO3 := by
  rw [CliffAuto.Orders.Clifford.cliffordOrder, Subring.closure_le]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · show Φ (CliffAuto.Orders.Clifford.gen d₃ 0) ∈ stdO
    rw [Phi_gen₀]; exact e₁_mem
  · show Φ (CliffAuto.Orders.Clifford.gen d₃ 1) ∈ stdO
    rw [Phi_gen₁]; exact e₂_mem

/-- The norm `|nrd|` pulled back to `Orders.Clifford.Clf d₃`. -/
noncomputable def N3 (x : CliffAuto.Orders.Clifford.Clf d₃) : ℕ :=
  EuclideanIndefiniteOrder.N (Φ x)

theorem covering_mapO :
    CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₃) (mapO d₃ stdO3)
      (fun z => N3 ((Units.clfEquiv d₃).symm z)) := by
  have h := covering_comap iso covering_stdO
  rw [← mapO_stdO3] at h
  simpa only [N3, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using h

theorem hzd_stdO3 : ∀ x ∈ mapO d₃ stdO3, x ∈ cliffordMonoid (wSumSq d₃) →
    (CoveringRadius.IsZeroDivisorIn (wSumSq d₃) (mapO d₃ stdO3) x ↔
      ∃ y ∈ mapO d₃ stdO3, y ≠ 0 ∧ x * y = 0) := by
  intro x hx _
  rw [mapO_stdO3] at hx ⊢
  rw [zd_comap, oneSided_comap]
  exact zd_oneSided hx

/-- The `Orders.Clifford` copy holds on `stdO3`. -/
theorem orders_stdO3 : CliffAuto.Orders.Clifford.IsRightCliffordEuclideanWith stdO3 N3 :=
  (EuclideanBridgeFull.ordersWith_iff_coveringWith stdO3 N3 hzd_stdO3).2 covering_mapO

theorem not_weak_mapO : ¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₃ stdO3) := by
  rw [mapO_stdO3]
  exact not_weak_comap iso not_weak_stdO

/-! ### Main theorem -/

/-- **The three copies of `def:clifford-euclidean` (auto tex L2947-2960) on one genuine
order.** `stdO3 ⊆ Orders.Clifford.Clf ![1, -1]` (`i₁² = -1`, `i₂² = 1`) is the order
`ℤ⟨e₁, e₂⟩` of `Clf(ℚ², x² - y²)` transported along `Φ` (`Φ i₁ = e₁`, `Φ i₂ = e₂`). It is an
order and `*`-stable, and:

* `Orders.Clifford` copy (`defn:CliffordGroup` monoid, L2944; one-sided zero-divisors): holds
  with `N3 = |nrd| ∘ Φ`;
* `CoveringRadius` copy (`defn:CliffordGroup` monoid; two-sided zero-divisors) on the image
  `mapO d₃ stdO3 ⊆ Clf (wSumSq d₃)`: holds, with the transported norm (the two statements are
  equivalent by `ordersWith_iff_coveringWith`), and on `stdO ⊆ Clf qf` itself;
* `WeakEuclidean` copy (`R^mon = C^× ∪ {0}`, L404): fails for **every** norm, on
  `mapO d₃ stdO3` and on `stdO`.

Divergences: the order is the transport of `stdO` (it contains `ℤ[i₁, i₂]`; equality is not
proved); right-hand copies only; the "weakly" variant (L2959) is not treated. -/
theorem three_copies_stdO3 :
    IsOrder stdO3 ∧ CliffAuto.Orders.Clifford.StarStable stdO3 ∧
      CliffAuto.Orders.Clifford.cliffordOrder d₃ ≤ stdO3 ∧
      CliffAuto.Orders.Clifford.IsRightCliffordEuclideanWith stdO3 N3 ∧
      IsOrder (mapO d₃ stdO3) ∧
      CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₃) (mapO d₃ stdO3)
        (fun z => N3 ((Units.clfEquiv d₃).symm z)) ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₃ stdO3) ∧
      (∀ x, x ∈ stdO3 ↔ Φ x ∈ stdO) ∧
      CoveringRadius.IsRightCliffordEuclideanWith qf stdO EuclideanIndefiniteOrder.N ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean stdO :=
  ⟨isOrder_stdO3, orders_stdO3.1, cliffordOrder_le_stdO3, orders_stdO3,
    EuclideanBridgeFull.isOrder_mapO isOrder_stdO3, covering_mapO, not_weak_mapO,
    fun _ => Iff.rfl, covering_stdO, not_weak_stdO⟩

end CliffAuto.Orders.EuclideanIndefiniteOrderThree
