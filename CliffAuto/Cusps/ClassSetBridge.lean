import CliffAuto.Cusps.CuspClasses
import CliffAuto.Domains.L4810

/-!
# Bridge between the two ideal class quotients

NIGHT-QUEUE item 3 (b). The workspace has two versions of the left ideal class set `Cl(O)`
(`cliff-revised-revision-01-auto.tex`, L4801-4805):

* `CliffAuto.Domains.L4810.ClassSet O`: fractional ideals of `O` (finitely generated left
  `O`-submodules `I ⊆ K` with `ℚ I = K`) modulo `I ∼ J ⟺ I = J a`, `a ∈ U(K)`, taken with
  `Quot` (the relation is not proved there to be an equivalence).
* `CliffAuto.Cusps.Cl q`: all subsets of `K = Clf q` modulo the same relation
  (`Cusps.UnitEquiv`, proved to be an equivalence by `unitEquiv_equivalence`).

Here `K = Clf q` for a quadratic form `q` over `ℚ` and `O` is a subring of `K`.

## Results

* `toCl`: the map `ClassSet O → Cl q` sending the class of `I` to the class of its underlying
  set; `toCl_injective`: it is injective; `classSetEquiv`: it is a bijection onto
  `FracClasses O`, the classes in `Cl q` that contain a fractional ideal. So `ClassSet O` *is*
  the restriction of `Cl` to fractional ideals.
* `LxSub`, `coe_LxSub`: `L_x = O x + O` (and `L_∞ = O`) is the left `O`-submodule spanned by
  the two entries of `χ_x`; `LxFrac`: when `O` is an order (`Orders.IsOrder`, L2290), it is
  a fractional ideal.
* `cusp_map_mem_range`: every map `Γ\widehat V → Cl q`, `x ↦ [L_x]`, as in
  `thm_finitely_many_cusp_classes` (1), lands in the image of `toCl`.
* `cusp_map_factors`: under the hypotheses of `thm_finitely_many_cusp_classes` (with `F = ℚ`)
  and `IsOrder O`, the cusp map factors as `Γ\widehat V → ClassSet O → Cl q`, the first map
  sending the orbit of `x` to the class of the fractional ideal `L_x`.
* `finite_range_cusp_map`, `finite_range_cusp_map_of_jz`: so finiteness of `ClassSet O` (for
  example from the Jordan–Zassenhaus statement `JZStatement O` through the sorry-free
  `finite_classSet_of_jz`) gives a finite image of the cusp map in `Cl q`.

Divergence: `W : Type` (universe `0`), because `L4810` fixes `A : Type`. The cusp results in
`CuspClasses` are universe-polymorphic and are only used at this universe.

This file does not use `L4810.jz_statement` (the `sorry`): the Jordan–Zassenhaus statement is
an explicit hypothesis of `finite_range_cusp_map_of_jz`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-12, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; they have NOT
been reviewed by a human.
-/

namespace CliffAuto.Cusps.ClassSetBridge

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps CliffAuto.Domains CliffAuto.Orders
open CliffAuto.Domains.L4810 (ClassSet FracIdeal JZStatement)

variable {W : Type} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

/-! ### `ClassSet O` is the restriction of `Cl q` to fractional ideals -/

section ClassSets

variable (O : Subring (Clf q))

/-- The two relations are literally the same formula. -/
theorem unitEquiv_iff (I J : Set (Clf q)) : L4810.UnitEquiv I J ↔ Cusps.UnitEquiv q I J :=
  Iff.rfl

/-- `ClassSet O → Cl q`: the class of a fractional ideal goes to the class of its underlying
set. -/
def toCl : ClassSet O → Cl q :=
  Quot.lift (fun I : FracIdeal O => Quot.mk _ (I.1 : Set (Clf q))) fun _ _ h => Quot.sound h

@[simp] theorem toCl_mk (I : FracIdeal O) :
    toCl q O (Quot.mk _ I) = Quot.mk _ (I.1 : Set (Clf q)) := rfl

/-- `toCl` is injective. -/
theorem toCl_injective : Function.Injective (toCl q O) := by
  rintro ⟨I⟩ ⟨J⟩ h
  have h' : Cusps.UnitEquiv q (I.1 : Set (Clf q)) (J.1 : Set (Clf q)) :=
    (Equivalence.eqvGen_iff (unitEquiv_equivalence q)).1 (Quot.eqvGen_exact h)
  exact Quot.sound h'

/-- The classes of `Cl q` that contain a fractional ideal of `O`. -/
def FracClasses : Type _ :=
  {C : Cl q // ∃ I : FracIdeal O, C = Quot.mk _ (I.1 : Set (Clf q))}

/-- **`ClassSet O ≃` the restriction of `Cl q` to fractional ideals.** -/
noncomputable def classSetEquiv : ClassSet O ≃ FracClasses q O :=
  Equiv.ofBijective
    (fun c => ⟨toCl q O c, by
      induction c using Quot.ind with
      | mk I => exact ⟨I, rfl⟩⟩)
    ⟨fun c d h => toCl_injective q O (congrArg Subtype.val h), by
      rintro ⟨C, I, rfl⟩
      exact ⟨Quot.mk _ I, rfl⟩⟩

theorem classSetEquiv_apply (c : ClassSet O) : (classSetEquiv q O c).1 = toCl q O c := rfl

/-- The range of `toCl` is the set of classes containing a fractional ideal. -/
theorem range_toCl :
    Set.range (toCl q O) = {C | ∃ I : FracIdeal O, C = Quot.mk _ (I.1 : Set (Clf q))} := by
  ext C
  constructor
  · rintro ⟨c, rfl⟩
    induction c using Quot.ind with
    | mk I => exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨Quot.mk _ I, rfl⟩

end ClassSets

/-! ### `L_x` is a fractional ideal -/

section Lx

variable (O : Subring (Clf q))

/-- `L_x` as a left `O`-submodule: the span of the entries of `χ_x`. -/
def LxSub (x : Option (Clf q)) : Submodule O (Clf q) :=
  Submodule.span O {chi q x 0, chi q x 1}

theorem coe_LxSub (x : Option (Clf q)) : (LxSub q O x : Set (Clf q)) = Lx q O x := by
  ext z
  change z ∈ Submodule.span O {chi q x 0, chi q x 1} ↔ z ∈ Lcol q O (chi q x)
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, a.2, b, b.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

/-- `O ⊆ L_x`. -/
theorem le_Lx (x : Option (Clf q)) {o : Clf q} (ho : o ∈ O) : o ∈ Lx q O x := by
  cases x with
  | none => exact ⟨o, ho, 0, zero_mem _, by simp [chi]⟩
  | some x => exact ⟨0, zero_mem _, o, ho, by simp [chi]⟩

/-- **`L_x = O x + O` is a fractional ideal** when `O` is an order (L2290). -/
def LxFrac {O : Subring (Clf q)} (hO : IsOrder O) (x : Option (Clf q)) : FracIdeal O :=
  ⟨LxSub q O x, Submodule.fg_span (Set.toFinite _), by
    refine top_le_iff.1 ?_
    rw [← L4810.span_order_eq_top hO]
    refine Submodule.span_mono fun o ho => ?_
    rw [coe_LxSub]
    exact le_Lx q O x ho⟩

theorem coe_LxFrac {O : Subring (Clf q)} (hO : IsOrder O) (x : Option (Clf q)) :
    ((LxFrac q hO x).1 : Set (Clf q)) = Lx q O x := coe_LxSub q O x

theorem toCl_LxFrac {O : Subring (Clf q)} (hO : IsOrder O) (x : Option (Clf q)) :
    toCl q O (Quot.mk _ (LxFrac q hO x)) = Quot.mk _ (Lx q O x) := by
  rw [toCl_mk, coe_LxFrac]

/-- Every class `[L_x]` lies in the image of `ClassSet O`. -/
theorem Lx_mem_range {O : Subring (Clf q)} (hO : IsOrder O) (x : Option (Clf q)) :
    (Quot.mk _ (Lx q O x) : Cl q) ∈ Set.range (toCl q O) :=
  ⟨_, toCl_LxFrac q hO x⟩

/-- **The cusp map lands in `ClassSet O`.** Any map `g : Γ\widehat V → Cl q` with
`g [x] = [L_x]` (as provided by `thm_finitely_many_cusp_classes` (1)) takes values in the image
of `toCl`, i.e. in classes of fractional ideals. -/
theorem cusp_map_mem_range {O : Subring (Clf q)} (hO : IsOrder O)
    (g : Quot (GammaRel q O) → Cl q) (hg : ∀ x : Cusp q, g (Quot.mk _ x) = Quot.mk _ (Lx q O x.1))
    (X : Quot (GammaRel q O)) : g X ∈ Set.range (toCl q O) := by
  induction X using Quot.ind with
  | mk x => rw [hg]; exact Lx_mem_range q hO x.1

/-- **The cusp map factors through `ClassSet O`.** Under the hypotheses of
`thm_finitely_many_cusp_classes` (`F = ℚ`, strong anisotropy through `ρ`, `O` closed under
`*`) and `IsOrder O`, there is a map `h : Γ\widehat V → ClassSet O` with `h [x] = [L_x]`
(the fractional ideal `LxFrac`), and `toCl ∘ h` is the cusp map `g` of item (1). -/
theorem cusp_map_factors [Module.Finite ℚ (Clf q)] (ρ : Clf q →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    (hq : IsStronglyAnisotropic q ρ) {O : Subring (Clf q)} (hOrd : IsOrder O)
    (hOt : ∀ z ∈ O, transpose q z ∈ O) :
    ∃ h : Quot (GammaRel q O) → ClassSet O,
      (∀ x : Cusp q, h (Quot.mk _ x) = Quot.mk _ (LxFrac q hOrd x.1)) ∧
      ∀ g : Quot (GammaRel q O) → Cl q,
        (∀ x : Cusp q, g (Quot.mk _ x) = Quot.mk _ (Lx q O x.1)) → toCl q O ∘ h = g := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x := fun x hx hx0 =>
    isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0
  refine ⟨Quot.lift (fun x : Cusp q => Quot.mk _ (LxFrac q hOrd x.1)) (fun x y hxy => ?_),
    fun x => rfl, fun g hg => ?_⟩
  · apply Quot.sound
    have h1 := unitEquiv_of_cliffEquiv q (cliffEquiv_of_gammaRel q hU hOt hxy)
    change L4810.UnitEquiv ((LxFrac q hOrd x.1).1 : Set (Clf q)) ((LxFrac q hOrd y.1).1 : Set _)
    rw [coe_LxFrac, coe_LxFrac]
    exact h1
  · funext X
    induction X using Quot.ind with
    | mk x =>
      change toCl q O (Quot.mk _ (LxFrac q hOrd x.1)) = g (Quot.mk _ x)
      rw [toCl_LxFrac, hg]

/-- If `ClassSet O` is finite, the cusp map `Γ\widehat V → Cl q` has finite image. -/
theorem finite_range_cusp_map {O : Subring (Clf q)} (hO : IsOrder O) [Finite (ClassSet O)]
    (g : Quot (GammaRel q O) → Cl q)
    (hg : ∀ x : Cusp q, g (Quot.mk _ x) = Quot.mk _ (Lx q O x.1)) : (Set.range g).Finite :=
  (Set.finite_range (toCl q O)).subset (by
    rintro _ ⟨X, rfl⟩
    exact cusp_map_mem_range q hO g hg X)

/-- **Composition with L4810.** The Jordan–Zassenhaus statement for `O` (the first sentence
of the L4810 theorem, an explicit hypothesis here; `L4810.jz_statement` is a `sorry` and is
not used) gives, through `L4810.finite_classSet_of_jz`, a finite image of the cusp map in
`Cl q`. -/
theorem finite_range_cusp_map_of_jz [Module.Finite ℚ (Clf q)] {O : Subring (Clf q)}
    (hO : IsOrder O) (hJZ : JZStatement O) (g : Quot (GammaRel q O) → Cl q)
    (hg : ∀ x : Cusp q, g (Quot.mk _ x) = Quot.mk _ (Lx q O x.1)) : (Set.range g).Finite :=
  have := L4810.finite_classSet_of_jz hO hJZ
  finite_range_cusp_map q hO g hg

end Lx

end CliffAuto.Cusps.ClassSetBridge
