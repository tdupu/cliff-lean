import CliffAuto.Clifford.Basic
import CliffAuto.Representability.DifferenceQuotient
import CliffAuto.Representability.WeilRestrictionScheme

/-!
# `thm:representability`: Weil restriction of a difference scheme over an order

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
Theorem `thm:representability` (line 3691), in its revised form (free of finite
rank, closed under `'` and `*`).

This file assembles the ported infrastructure
(`WeilRestrictionCore`, `DifferencePoints`, `DifferenceIdeal`,
`DifferenceQuotient`, `WeilRestrictionScheme`) into the theorem as printed:

* `InvolutionStableOrder`: an `R`-order `O ⊂ Clf(F^d, q)` closed under `'` and
  `*`, free of finite rank over `R`;
* `InvolutionStableOrder.diffStructure`: the difference structure on `O`
  restricted from `'` (`CliffordAlgebra.involute`) and `*`
  (`CliffordAlgebra.reverse`);
* `DiffScheme`: a difference scheme over `O`, given by a difference ideal of
  `O[z]^1`;
* `representability`: the main theorem, with points natural in `R'`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, Claude Code)
on 2026-11-10, working for Taylor Dupuy. Not human-reviewed.
-/

open AlgebraicGeometry CategoryTheory Representability CliffAuto.Clifford CliffordAlgebra
open scoped TensorProduct

namespace CliffAuto.Representability

universe u

/-! ## The quadratic form and the order -/

/-- A quadratic form `q` over `R` on `R^d`, together with its extension `q_F`
to `F^d`; the Clifford algebra of the theorem is `Clf(F^d, q) = Clf(q_F)`.

Manuscript: auto tex, `thm:representability` (line 3691): "Let `q` be a
quadratic form over `R`", with the algebra `Clf(F^d, q)`. -/
structure FormOver (R : Type u) (F : Type u) [CommRing R] [Field F] [Algebra R F]
    (d : ℕ) where
  /-- The form over `R`. -/
  q : QuadraticForm R (Fin d → R)
  /-- Its extension to `F^d`. -/
  qF : QuadraticForm F (Fin d → F)
  /-- `q_F` extends `q`. -/
  extends_q : ∀ v : Fin d → R, qF (fun i => algebraMap R F (v i)) = algebraMap R F (q v)

section Orders

variable {R : Type u} [CommRing R] [IsDomain R] {F : Type u} [Field F] [Algebra R F]
  [IsFractionRing R F] {d : ℕ}

/-- An `R`-order `O ⊂ Clf(F^d, q)` which is closed under the parity involution
`'` and the transpose `*` and is free of finite rank as an `R`-module.

An `R`-order is an `R`-subalgebra that is a finitely generated `R`-module and
spans `Clf(F^d, q)` over `F`.

Manuscript: auto tex, `thm:representability` (line 3691); `'` and `*` are
`def:involutions` (line 1300). -/
structure InvolutionStableOrder (Q : FormOver R F d) where
  /-- The order. -/
  carrier : Subalgebra R (Clf Q.qF)
  /-- Finitely generated as an `R`-module. -/
  finite : Module.Finite R carrier
  /-- Free as an `R`-module. -/
  free : Module.Free R carrier
  /-- It spans `Clf(F^d, q)` over the fraction field `F`. -/
  span_eq_top : Submodule.span F (carrier : Set (Clf Q.qF)) = ⊤
  /-- Closed under `x ↦ x'`. -/
  parity_mem : ∀ x ∈ carrier, parity Q.qF x ∈ carrier
  /-- Closed under `x ↦ x^*`. -/
  transpose_mem : ∀ x ∈ carrier, transpose Q.qF x ∈ carrier

namespace InvolutionStableOrder

variable {Q : FormOver R F d} (O : InvolutionStableOrder Q)

instance : Module.Finite R O.carrier := O.finite
instance : Module.Free R O.carrier := O.free

/-- `'` restricted to `O`, an `R`-algebra automorphism. -/
noncomputable def parityO : O.carrier →ₐ[R] O.carrier :=
  (((parity Q.qF).restrictScalars R).comp O.carrier.val).codRestrict O.carrier
    (fun x => O.parity_mem _ x.2)

/-- `*` restricted to `O`, an `R`-linear map. -/
noncomputable def transposeO : O.carrier →ₗ[R] O.carrier where
  toFun x := ⟨transpose Q.qF x, O.transpose_mem _ x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by
    change reverse ((r • x : O.carrier) : Clf Q.qF) = r • reverse (x : Clf Q.qF)
    rw [Subalgebra.coe_smul, ← algebraMap_smul F r (x : Clf Q.qF), map_smul,
      algebraMap_smul])

/-- The difference structure `(O, ', *)` restricted from `Clf(F^d, q)`
(`def:adr`, line 3598). -/
noncomputable def diffStructure : DiffStructure R O.carrier where
  σ₁ := O.parityO
  σ₂ := O.transposeO
  σ₁_invol o := Subtype.ext (parity_parity Q.qF o)
  σ₂_invol o := Subtype.ext (transpose_transpose Q.qF o)
  σ₂_one := Subtype.ext (by simp [transposeO])
  σ₂_mul x y := Subtype.ext (transpose_mul Q.qF x y)
  comm o := Subtype.ext (by
    change involute (reverse (o : Clf Q.qF)) = reverse (involute (o : Clf Q.qF))
    exact (CliffordAlgebra.reverse_involute _).symm)

end InvolutionStableOrder

end Orders

variable {R : Type u} [CommRing R]

/-! ## Difference schemes over `O` -/

section DiffSchemes

variable {O : Type u} [Ring O] [Algebra R O] (D : DiffStructure R O) (J : Type u)

/-- The relations making `O → O[z]^1`, `o ↦ const o`, an `R`-algebra map.
Quotienting the free presentation `FreeDiffPoly R O J` by them gives the
source's `O[z_j]^1`. -/
def constRelations : Set (FreeDiffPoly R O J) :=
  {g | ∃ o₁ o₂ : O, g = const (o₁ * o₂) - const o₁ * const o₂} ∪
  {g | ∃ o₁ o₂ : O, g = const (o₁ + o₂) - (const o₁ + const o₂)} ∪
  {g | ∃ r : R, g = const (algebraMap R O r) - algebraMap R _ r}

/-- A difference scheme over `O` in the variables `z_j` (`j ∈ J`): it is given by
a difference ideal `I` of `O[z_j]^1`. Here `I` is recorded as a difference ideal
of the free presentation `FreeDiffPoly R O J` containing `constRelations`;
by the correspondence theorem these are exactly the difference ideals of
`O[z_j]^1`, with the same quotient.

Manuscript: auto tex, paragraph before `thm:representability` (lines 3676-3688). -/
structure DiffScheme where
  /-- The defining difference ideal. -/
  ideal : TwoSidedIdeal (FreeDiffPoly R O J)
  isDiffIdeal : IsDiffIdeal D ideal
  relations_le : constRelations J ⊆ (ideal : Set (FreeDiffPoly R O J))

variable {D J}

/-- For a difference ideal, the difference ideal it generates is itself. -/
theorem diffIdealSpan_eq {I : TwoSidedIdeal (FreeDiffPoly R O J)} (hI : IsDiffIdeal D I) :
    diffIdealSpan D (I : Set (FreeDiffPoly R O J)) = I := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.2
    rintro _ ⟨f, hf, ⟨a, c⟩, rfl⟩
    have h1 : ∀ g ∈ I, freeσ₁ D g ∈ I := hI.σ₁_mem
    have h2 : ∀ g ∈ I, freeσ₂ D g ∈ I := hI.σ₂_mem
    cases a <;> cases c <;> simp only [freeWord, SetLike.mem_coe] <;> aesop
  · intro f hf
    exact subset_diffIdealSpan D _ hf

/-- The points `X(R' ⊗[R] O) = Hom_diff(O[z]^1 / I, R' ⊗[R] O)` of a
difference scheme: difference `R`-algebra maps fixing the `O`-constants. -/
abbrev DiffScheme.points (X : DiffScheme D J) (R' : Type u) [CommRing R'] [Algebra R R'] :=
  QuotPoint D (X.ideal : Set (FreeDiffPoly R O J)) R'

/-- `Algebra.TensorProduct.map φ id` commutes with `σ₁ ⊗ id`. -/
theorem tensorMap_tensorσ₁ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (y : A ⊗[R] O) :
    Algebra.TensorProduct.map φ (AlgHom.id R O) (tensorσ₁ D A y) =
      tensorσ₁ D B (Algebra.TensorProduct.map φ (AlgHom.id R O) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a o => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `Algebra.TensorProduct.map φ id` commutes with `σ₂ ⊗ id`. -/
theorem tensorMap_tensorσ₂ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (y : A ⊗[R] O) :
    Algebra.TensorProduct.map φ (AlgHom.id R O) (tensorσ₂ D A y) =
      tensorσ₂ D B (Algebra.TensorProduct.map φ (AlgHom.id R O) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a o => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Functoriality of `R' ↦ X(R' ⊗[R] O)` along `φ : R' → R''`. -/
noncomputable def DiffScheme.pointsMap (X : DiffScheme D J) {A B : Type u} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (P : X.points A) :
    X.points B where
  hom := (Algebra.TensorProduct.map φ (AlgHom.id R O)).comp P.hom
  map_const o := by rw [AlgHom.comp_apply, P.map_const o]; simp
  map_σ₁ f := by rw [AlgHom.comp_apply, AlgHom.comp_apply, P.map_σ₁ f, tensorMap_tensorσ₁]
  map_σ₂ f := by rw [AlgHom.comp_apply, AlgHom.comp_apply, P.map_σ₂ f, tensorMap_tensorσ₂]

end DiffSchemes

/-! ## The theorem -/

/-- Two difference points agreeing on the variables `z_j` are equal. -/
theorem diffPoint_ext_of_var {O : Type u} [Ring O] [Algebra R O] {D : DiffStructure R O}
    {J : Type u} {A : Type u} [CommRing A] [Algebra R A] {S : Set (FreeDiffPoly R O J)}
    {P P' : DiffPoint D A S} (h : ∀ j, P.hom (var j) = P'.hom (var j)) : P = P' := by
  have e : P.hom = P'.hom := by
    rw [P.hom_eq_diffEval, P'.hom_eq_diffEval]
    exact congrArg _ (funext h)
  cases P; cases P'; cases e; rfl

/-- `Spec.homEquivAlgHom` turns precomposition with `Spec φ` into
postcomposition with `φ`. -/
theorem homEquivAlgHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (f : {f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) //
      f ≫ Spec.algebraMap R A = Spec.algebraMap R B})
    (g : {g : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A) //
      g ≫ Spec.algebraMap R A = Spec.algebraMap R C})
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f.1 = g.1) :
    Spec.homEquivAlgHom g = φ.comp (Spec.homEquivAlgHom f) := by
  apply AlgHom.toRingHom_injective
  have key : Spec.preimage g.1 = Spec.preimage f.1 ≫ CommRingCat.ofHom φ.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, h]
  change (Spec.preimage g.1).hom = _
  rw [key]
  rfl

/-- **`thm:representability`** (auto tex, line 3691).

> Let `F` be a field. Let `R` be a ring with fraction field `F`. Let `q` be a
> quadratic form over `R`. Let `𝒪 ⊂ Clf(F^d, q)` be an `R`-order which is closed
> under `'` and `*` and is free of finite rank as an `R`-module, and let `X` be a
> difference scheme over `𝒪`. Then there exists a scheme `Res_{𝒪/R}(X)` over
> `Spec(R)` that represents the functor on `R`-algebras given by
> `R' ↦ X(𝒪 ⊗_R R')`.

Formal statement: there are a scheme `Y`, a morphism `p : Y ⟶ Spec R`, and for
every commutative `R`-algebra `R'` a bijection between `Spec R'`-points of `Y`
over `Spec R` and `X(R' ⊗[R] 𝒪)`, natural in `R'` (precomposing with
`Spec φ` corresponds to base change along `φ`). The construction is
`Y = Spec R[x_{j,s}]/Ĩ` of the proof (`WeilRestriction`).

Divergences and conventions:
* `𝒪 ⊗_R R'` is written `R' ⊗[R] 𝒪` (canonically isomorphic as difference
  algebras via `TensorProduct.comm`; difference structure `id ⊗ σ`).
* `R` is a domain with an `IsFractionRing R F` instance ("ring with fraction
  field `F`"). The form `q` on `R^d` and its extension `q_F` to `F^d` are bundled
  in `FormOver`. The fraction field, the form and the spanning condition on `𝒪`
  are part of the hypotheses but are not used by the proof.
* `O[z]^1` is the free presentation `FreeDiffPoly` (constants from `𝒪`, twisted
  variables), and `X` is given by a difference ideal of it containing the
  relations `constRelations`; see `DiffScheme`.
* The variables are indexed by an arbitrary type `J` (the source has finitely
  many, `z_1, …, z_m`); this is a generalization.
* "Represents the functor on `R`-algebras" is expressed on affine test schemes
  `Spec R'` over `Spec R`, with naturality in `R'`. -/
theorem representability {R : Type u} [CommRing R] [IsDomain R] {F : Type u} [Field F]
    [Algebra R F] [IsFractionRing R F] {d : ℕ} (Q : FormOver R F d) (O : InvolutionStableOrder Q) {J : Type u}
    (X : DiffScheme O.diffStructure J) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of R))
      (e : ∀ (R' : Type u) [CommRing R'] [Algebra R R'],
        {f : Spec (CommRingCat.of R') ⟶ Y // f ≫ p = Spec.algebraMap R R'} ≃ X.points R'),
      ∀ (R' R'' : Type u) [CommRing R'] [Algebra R R'] [CommRing R''] [Algebra R R'']
        (φ : R' →ₐ[R] R'') (f : {f : Spec (CommRingCat.of R') ⟶ Y // f ≫ p = Spec.algebraMap R R'})
        (g : {g : Spec (CommRingCat.of R'') ⟶ Y // g ≫ p = Spec.algebraMap R R''}),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f.1 = g.1 →
          e R'' g = X.pointsMap φ (e R' f) := by
  classical
  let b := Module.Free.chooseBasis R O.carrier
  let S : Set (FreeDiffPoly R O.carrier J) := X.ideal
  refine ⟨WeilRestriction b O.diffStructure S, WeilRestriction.structureMap b O.diffStructure S,
    fun R' _ _ => (weilRestrictionPointsEquiv b O.diffStructure S R').trans
      (quotPointEquivDiffPoint O.diffStructure S R').symm, ?_⟩
  intro R' R'' _ _ _ _ φ f g h
  apply (quotPointEquivDiffPoint O.diffStructure S R'').injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, weilRestrictionPointsEquiv]
  rw [homEquivAlgHom_comp φ f g h]
  set ψ := Spec.homEquivAlgHom f
  apply diffPoint_ext_of_var
  intro j
  have hn := weilRestrictionPointsEquiv_naturality b O.diffStructure S φ ψ j
  exact hn.trans rfl

end CliffAuto.Representability
