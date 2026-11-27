import CliffAuto.Representability.GroupSchemes

/-!
# `thm:group-schemes`, orders clause: the unit group scheme `R ↦ U(𝒪 ⊗ R)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:group-schemes` (line 3562), last sentence:

> A similar statement holds for `Clf_q` replaced by `\underline{𝒪}` if `𝒪 ⊂ Clf(q_ℚ)` is a
> Clifford-stable order (Definition `def:clifford-stable`).

`GroupSchemes.lean` (`thm_group_schemes_order`) proves only the algebra-scheme part for orders,
because the manuscript does not define `(𝒪 ⊗ R)^mon`, `(𝒪 ⊗ R)^×` or `Spin` for an order. This
file adds the next precisely defined piece: the full unit-group functor. In the notation of
`defn:CliffordGroup` ("we denote the full group of units … by `U(·)`"), it proves

* `unitsFunctor O`: the group functor `R ↦ U(𝒪 ⊗ R) = (R ⊗_ℤ 𝒪)ˣ` on commutative rings, for any
  ring `𝒪` that is a free `ℤ`-module of finite rank;
* `coord_mul`: multiplication in coordinates, through the structure constants of a `ℤ`-basis of
  `𝒪` (`sc`, `oc`);
* `unitsIso`: `R ↦ U(𝒪 ⊗ R)` is represented by
  `ℤ[x_i, y_i] / (coordinates of xy - 1 and yx - 1)`;
* `unitsGroupScheme`: the corresponding group-scheme structure on `Spec` of that ring;
* `thm_group_schemes_order_units` (main): for a Clifford-stable order `𝒪 ⊂ Clf(q_ℚ)`, the functor
  `R ↦ U(𝒪 ⊗ R)` is an affine group scheme over `ℤ`.

Divergences / remaining gap: the manuscript's `(𝒪 ⊗ R)^×` is the group of Clifford units, the
units that also lie in the Clifford monoid, read for `𝒪 ⊗ R` (as the manuscript says for `GL_2`)
with "`∈ R`" as "`∈ ℤ·1 ⊗ R`" and `Vec` as `(𝒪 ∩ Vec(q_ℚ)) ⊗ R`. This file proves
representability of the full unit group `U(𝒪 ⊗ R)` only. The Clifford-monoid conditions, and the
functors `(𝒪 ⊗ R)^mon`, `(𝒪 ⊗ R)^×`, `GL_2`, `SL_2` and `Spin` for orders, are NOT formalized
here. Clifford-stability is not used, since `U(𝒪 ⊗ R)` needs only that `𝒪` is finite free over `ℤ`
(`IsOrder.finite_free`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code, NIGHT-QUEUE item 7) on 2026-11-12, working for Taylor Dupuy. All Lean statements and
proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity of the
statements to the manuscript has NOT been reviewed by a human.
-/

open CategoryTheory Opposite TensorProduct

noncomputable section

namespace CliffAuto.Representability.OrderUnits

universe u

open CliffAuto.Representability

variable (O : Type u) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O]

/-- The rank of `𝒪` over `ℤ`. -/
abbrev rk : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ O)

/-- A `ℤ`-basis of `𝒪` indexed by `Fin (rk 𝒪)`. -/
def bF : Module.Basis (Fin (rk O)) ℤ O :=
  (Module.Free.chooseBasis ℤ O).reindex (Fintype.equivFin _)

/-- The structure constants `b_i b_j = Σ_k sc i j k · b_k`. -/
def sc (i j k : Fin (rk O)) : ℤ := (bF O).repr (bF O i * bF O j) k

/-- The coordinates of `1 = Σ_k oc k · b_k`. -/
def oc (k : Fin (rk O)) : ℤ := (bF O).repr 1 k

/-- The basis `1 ⊗ b_i` of `R ⊗ 𝒪`. -/
def B (R : Type u) [CommRing R] : Module.Basis (Fin (rk O)) R (R ⊗[ℤ] O) := (bF O).baseChange R

variable {O}

theorem B_apply (R : Type u) [CommRing R] (i : Fin (rk O)) : B O R i = 1 ⊗ₜ bF O i :=
  Module.Basis.baseChange_apply _ _ _

theorem repr_one_tmul (R : Type u) [CommRing R] (o : O) (k : Fin (rk O)) :
    (B O R).repr (1 ⊗ₜ o) k = ((bF O).repr o k : R) := by
  rw [B, Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]

/-- Multiplication in coordinates: `(xy)_k = Σ_{i,j} x_i y_j sc(i,j,k)`. -/
theorem coord_mul (R : Type u) [CommRing R] (x y : R ⊗[ℤ] O) (k : Fin (rk O)) :
    (B O R).repr (x * y) k =
      ∑ i, ∑ j, (B O R).repr x i * (B O R).repr y j * (sc O i j k : R) := by
  conv_lhs => rw [← (B O R).sum_repr x, ← (B O R).sum_repr y]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, B_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum,
    map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [repr_one_tmul, sc]

theorem coord_one (R : Type u) [CommRing R] (k : Fin (rk O)) :
    (B O R).repr 1 k = (oc O k : R) := by
  rw [Algebra.TensorProduct.one_def, repr_one_tmul, oc]

/-- Naturality of the coordinates along `R → S`. -/
theorem repr_orderMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : R ⊗[ℤ] O)
    (i : Fin (rk O)) : (B O S).repr (orderMap f x) i = f ((B O R).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r o => simp [B, orderMap_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- The element of `R ⊗ 𝒪` with coordinates `c (t, ·)`. -/
def ofC (R : Type u) [CommRing R] (c : Fin 2 × Fin (rk O) → R) (t : Fin 2) : R ⊗[ℤ] O :=
  (B O R).equivFun.symm fun j => c (t, j)

theorem repr_ofC (R : Type u) [CommRing R] (c : Fin 2 × Fin (rk O) → R) (t : Fin 2)
    (j : Fin (rk O)) : (B O R).repr (ofC R c t) j = c (t, j) := by
  rw [← Module.Basis.equivFun_apply, ofC, LinearEquiv.apply_symm_apply]

variable (O)

/-- The natural function "coordinate `k` of `x_s x_t - 1`". -/
def mulPoly (s t : Fin 2) (k : Fin (rk O)) : NatPoly.{u} (Fin 2 × Fin (rk O)) where
  toFun R _ c := ∑ i, ∑ j, c (s, i) * c (t, j) * (sc O i j k : R) - (oc O k : R)
  natural R S _ _ f c := by simp [map_sum, map_mul, map_sub, map_intCast]

/-- The equations of `U(𝒪 ⊗ R)`: `xy = 1` and `yx = 1`, in coordinates. -/
def unitsPolys : Fin (rk O) ⊕ Fin (rk O) → NatPoly.{u} (Fin 2 × Fin (rk O)) :=
  Sum.elim (mulPoly O 0 1) (mulPoly O 1 0)

variable {O}

theorem mulPoly_toFun (R : Type u) [CommRing R] (c : Fin 2 × Fin (rk O) → R) (s t : Fin 2)
    (k : Fin (rk O)) :
    (mulPoly O s t k).toFun R c = (B O R).repr (ofC R c s * ofC R c t - 1) k := by
  rw [map_sub, Finsupp.sub_apply, coord_mul, coord_one]
  simp only [repr_ofC]
  rfl

theorem mulPoly_zero_iff (R : Type u) [CommRing R] (c : Fin 2 × Fin (rk O) → R) (s t : Fin 2) :
    (∀ k, (mulPoly O s t k).toFun R c = 0) ↔ ofC R c s * ofC R c t = 1 := by
  simp only [mulPoly_toFun]
  constructor
  · intro h
    exact sub_eq_zero.1 ((B O R).ext_elem fun k => by simpa using h k)
  · intro h k
    simp [h]

/-- Coordinates of a unit: those of `u` and of `u⁻¹`. -/
def unitCoord (R : Type u) [CommRing R] (u : (R ⊗[ℤ] O)ˣ) : Fin 2 × Fin (rk O) → R :=
  fun tj => (B O R).repr (if tj.1 = 0 then (u : R ⊗[ℤ] O) else ((u⁻¹ : (R ⊗[ℤ] O)ˣ) : _)) tj.2

theorem ofC_unitCoord_zero (R : Type u) [CommRing R] (u : (R ⊗[ℤ] O)ˣ) :
    ofC R (unitCoord R u) 0 = u :=
  (B O R).ext_elem fun j => by simp [repr_ofC, unitCoord]

theorem ofC_unitCoord_one (R : Type u) [CommRing R] (u : (R ⊗[ℤ] O)ˣ) :
    ofC R (unitCoord R u) 1 = ((u⁻¹ : (R ⊗[ℤ] O)ˣ) : _) :=
  (B O R).ext_elem fun j => by simp [repr_ofC, unitCoord]

variable (O)

/-- The group functor `R ↦ U(𝒪 ⊗ R) = (R ⊗_ℤ 𝒪)ˣ` on commutative rings. -/
def unitsFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (R ⊗[ℤ] O)ˣ
  map f := GrpCat.ofHom (Units.map (orderMap f.hom).toMonoidHom)
  map_id R := by
    apply GrpCat.hom_ext; ext x : 1; exact Units.ext (orderMap_id (x : R ⊗[ℤ] O))
  map_comp f g := by
    apply GrpCat.hom_ext; ext x : 1; apply Units.ext; exact orderMap_comp f.hom g.hom _

/-- **Representability of `U(𝒪 ⊗ R)`.** The functor `R ↦ (R ⊗_ℤ 𝒪)ˣ` is represented by
`ℤ[x_i, y_i]/(xy = 1, yx = 1)`, where the products are expanded through the structure constants
of a `ℤ`-basis of `𝒪`. -/
def unitsIso : coyoneda.obj (op (coordRing (unitsPolys O))) ≅ unitsFunctor O ⋙ forget GrpCat :=
  coyonedaIso _ _
    (fun R => zeroLocusEquiv (unitsPolys O) (X := (R ⊗[ℤ] O)ˣ) (unitCoord R)
      (fun u v h => Units.ext (by
        rw [← ofC_unitCoord_zero R u, ← ofC_unitCoord_zero R v, h]))
      (fun u k => by
        rcases k with k | k
        · revert k
          change ∀ k, (mulPoly O 0 1 k).toFun R (unitCoord R u) = 0
          rw [mulPoly_zero_iff, ofC_unitCoord_zero, ofC_unitCoord_one, Units.mul_inv]
        · revert k
          change ∀ k, (mulPoly O 1 0 k).toFun R (unitCoord R u) = 0
          rw [mulPoly_zero_iff, ofC_unitCoord_zero, ofC_unitCoord_one, Units.inv_mul])
      (fun c hc => by
        have h1 : ofC R c 0 * ofC R c 1 = 1 := (mulPoly_zero_iff R c 0 1).1 fun k => hc (.inl k)
        have h2 : ofC R c 1 * ofC R c 0 = 1 := (mulPoly_zero_iff R c 1 0).1 fun k => hc (.inr k)
        refine ⟨⟨ofC R c 0, ofC R c 1, h1, h2⟩, ?_⟩
        funext ⟨t, j⟩
        fin_cases t
        · simp [unitCoord, repr_ofC]
        · simp [unitCoord, repr_ofC]))
    (fun {R S} f (u : (R ⊗[ℤ] O)ˣ) => by
      funext ⟨t, j⟩
      change unitCoord S (Units.map (orderMap f.hom).toMonoidHom u) (t, j) =
        f.hom (unitCoord R u (t, j))
      fin_cases t
      · show (B O S).repr (orderMap f.hom (u : R ⊗[ℤ] O)) j =
          f.hom ((B O R).repr (u : R ⊗[ℤ] O) j)
        exact repr_orderMap _ _ _
      · show (B O S).repr (orderMap f.hom ((u⁻¹ : (R ⊗[ℤ] O)ˣ) : R ⊗[ℤ] O)) j =
          f.hom ((B O R).repr ((u⁻¹ : (R ⊗[ℤ] O)ˣ) : R ⊗[ℤ] O) j)
        exact repr_orderMap _ _ _)

/-- `U(𝒪 ⊗ ·)` is an affine group scheme over `ℤ`: a group object structure on
`Spec ℤ[x_i, y_i]/(xy = 1, yx = 1)` in the category of schemes. -/
@[instance_reducible]
def unitsGroupScheme : GrpObj (AlgebraicGeometry.Spec (coordRing (unitsPolys O))) :=
  specGrpObj _ _ (unitsIso O)

theorem order_units_representable :
    ∃ A : CommRingCat.{u}, Nonempty (coyoneda.obj (op A) ≅ unitsFunctor O ⋙ forget GrpCat) :=
  ⟨_, ⟨unitsIso O⟩⟩

end CliffAuto.Representability.OrderUnits

namespace CliffAuto.Representability.OrderUnits

universe u

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj

variable {W : Type u} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

/-- **`thm:group-schemes`, last sentence, for the unit group** (auto tex line 3562): for a
Clifford-stable order `𝒪 ⊂ Clf(q_ℚ)` (`def:clifford-stable`, `IsCliffordStableOrder`), the group
functor `R ↦ U(𝒪 ⊗ R)` of all units of `𝒪 ⊗ R` is an affine group scheme over `ℤ`: it is
represented by a commutative ring `A`, and `Spec A` carries the induced group-scheme structure.

Divergence: this is the full unit group `U(𝒪 ⊗ R)`, not the group of Clifford units
`(𝒪 ⊗ R)^×`, which the manuscript does not define for orders (see the module docstring).
Clifford-stability is not used. -/
theorem thm_group_schemes_order_units (O : Subring (Clf q)) (hO : IsCliffordStableOrder q O) :
    ∃ (_ : Module.Finite ℤ O) (h₂ : Module.Free ℤ O) (A : CommRingCat.{u}),
      Nonempty (coyoneda.obj (op A) ≅ @unitsFunctor O _ h₂ ⋙ forget GrpCat) ∧
      Nonempty (GrpObj (AlgebraicGeometry.Spec A)) := by
  obtain ⟨h₁, h₂⟩ := IsOrder.finite_free hO.1
  exact ⟨h₁, h₂, _, ⟨@unitsIso O _ h₂ h₁⟩, ⟨@unitsGroupScheme O _ h₂ h₁⟩⟩

end CliffAuto.Representability.OrderUnits
