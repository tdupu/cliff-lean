import CliffAuto.Orders.Basic

/-!
# Discriminants of full `ℤ`-lattices and change of index

`lem:discriminant-basics` (2) of the auto target
(`cliff-revised-revision-01-auto.tex`, line 2565) is stated for full `ℤ`-lattices
`L ⊆ L'` in `A`, with `D_L` defined at lines 2546–2548 by the same Gram-determinant formula
as `D_O`. `CliffAuto.Orders.Basic` proves it only for orders (`disc_eq_index_sq_mul`). Here we
prove it for lattices and recover the order version as a corollary.

## Main declarations

* `CliffAuto.Orders.IsFullLattice`: a finitely generated additive subgroup spanning `A`
  over `ℚ` (line 2547).
* `CliffAuto.Orders.disc_lattice_eq_index_sq_mul`: `D_L = [L' : L]^2 · D_{L'}`.
* `CliffAuto.Orders.disc_lattice_eq_div_of_index_eq`: the literal form
  `[L' : L] = p ⇒ D_{L'} = D_L / p^2`.
* `CliffAuto.Orders.disc_eq_index_sq_mul_of_lattice`: the order version, derived from the
  lattice version.
-/

namespace CliffAuto.Orders

open Module

universe u

variable {A : Type u} [Ring A] [Algebra ℚ A]

/-- A *full `ℤ`-lattice* in `A`: a finitely generated additive subgroup spanning `A` over `ℚ`.

Manuscript: auto tex, line 2547 ("a finitely generated subgroup spanning `A` over `ℚ`"). -/
def IsFullLattice (L : AddSubgroup A) : Prop :=
  L.FG ∧ ⊤ ≤ Submodule.span ℚ (L : Set A)

section lattice

variable {L : AddSubgroup A} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem lattice_coe_eq_sum (b : Basis ι ℤ L) (x : A) (hx : x ∈ L) :
    x = ∑ i, ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) • (b i : A) := by
  calc x = ((∑ i, b.repr ⟨x, hx⟩ i • b i : L) : A) := by rw [b.sum_repr]
    _ = _ := by
      rw [AddSubgroup.val_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul]

omit [Fintype ι] [DecidableEq ι] in
theorem lattice_linearIndependent_coe (b : Basis ι ℤ L) :
    LinearIndependent ℚ (fun i => (b i : A)) := by
  have hZ : LinearIndependent ℤ (fun i => (b i : A)) :=
    b.linearIndependent.map' L.subtype.toIntLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ

omit [DecidableEq ι] in
theorem lattice_span_coe_eq_top (hL : IsFullLattice L) (b : Basis ι ℤ L) :
    ⊤ ≤ Submodule.span ℚ (Set.range fun i => (b i : A)) := by
  refine le_trans hL.2 (Submodule.span_le.2 fun x hx => ?_)
  rw [lattice_coe_eq_sum b x hx]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A `ℤ`-basis of a full lattice is a `ℚ`-basis of `A`. -/
noncomputable def latticeBasisQ (hL : IsFullLattice L) (b : Basis ι ℤ L) : Basis ι ℚ A :=
  Basis.mk (lattice_linearIndependent_coe b) (lattice_span_coe_eq_top hL b)

omit [DecidableEq ι] in
@[simp] theorem latticeBasisQ_apply (hL : IsFullLattice L) (b : Basis ι ℤ L) (i : ι) :
    latticeBasisQ hL b i = (b i : A) := Basis.mk_apply _ _ _

omit [DecidableEq ι] in
theorem latticeBasisQ_repr (hL : IsFullLattice L) (b : Basis ι ℤ L) (x : A) (hx : x ∈ L)
    (i : ι) : (latticeBasisQ hL b).repr x i = ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) := by
  have h' : x = ∑ j, ((b.repr ⟨x, hx⟩ j : ℤ) : ℚ) • latticeBasisQ hL b j := by
    simpa using lattice_coe_eq_sum b x hx
  conv_lhs => rw [h']
  rw [Basis.repr_sum_self]

theorem lattice_disc_eq_det_toMatrix₂ (hL : IsFullLattice L) (b : Basis ι ℤ L) :
    disc (fun i => (b i : A)) =
      (LinearMap.toMatrix₂ (latticeBasisQ hL b) (latticeBasisQ hL b) traceForm).det := by
  rw [disc]
  congr 1
  ext i j
  simp [LinearMap.toMatrix₂_apply, traceForm_apply]

end lattice

section index

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `lem:discriminant-basics` (2), auto tex line 2565 (proof lines 2577–2580), generalized
from index `p` to arbitrary index: if `L ⊆ L'` are full `ℤ`-lattices in `A` with `ℤ`-bases
`b, b'`, then `D_L = [L' : L]^2 · D_{L'}`, where `[L' : L]` is `L.relIndex L'`.

DIVERGENCES: (a) general index rather than `[L' : L] = p` (the literal form is
`disc_lattice_eq_div_of_index_eq`); (b) the bases are taken as inputs and indexed by the same
type (no loss: any two `ℤ`-bases of full lattices are `ℚ`-bases of `A`, hence equicardinal);
(c) `ℚ`-algebra case, as in `Basic.lean` (the definition at line 2539 takes a `K`-algebra,
but `D_L` is computed with the trace over `ℚ`, so only the `ℚ`-structure matters).
The paper's proof picks adapted bases; ours uses `AddSubgroup.index_eq_natAbs_det` and the
change-of-basis formula for the trace form. -/
theorem disc_lattice_eq_index_sq_mul {L L' : AddSubgroup A} (hL : IsFullLattice L)
    (hL' : IsFullLattice L') (hle : L ≤ L') (b : Basis ι ℤ L) (b' : Basis ι ℤ L') :
    disc (fun i => (b i : A)) = (L.relIndex L' : ℚ) ^ 2 * disc (fun i => (b' i : A)) := by
  set B := latticeBasisQ hL b
  set B' := latticeBasisQ hL' b'
  let v : ι → L' := fun j => ⟨b j, hle (b j).2⟩
  let Pz : Matrix ι ι ℤ := b'.toMatrix v
  have hP : B'.toMatrix B = (Int.castRingHom ℚ).mapMatrix Pz := by
    ext i j
    simp only [Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Pz,
      B, latticeBasisQ_apply, v]
    rw [latticeBasisQ_repr hL' b' _ (hle (b j).2)]
  let f : L' →+ A := L'.subtype
  let N : AddSubgroup L' := L.comap f
  have hrange : f.range = L' := by
    ext x
    simp [f]
  have hidx : L.relIndex L' = N.index := by
    rw [AddSubgroup.index_comap, hrange]
  let eN : L ≃+ N :=
    { toFun := fun x => ⟨⟨x, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let bN : Basis ι ℤ N := b.map eN.toIntLinearEquiv
  have hdet := AddSubgroup.index_eq_natAbs_det b' N bN
  have hv : (fun i => ((bN i : N) : L')) = v := by
    funext i
    rfl
  rw [hv, Basis.det_apply] at hdet
  have h1 := lattice_disc_eq_det_toMatrix₂ hL b
  have h2 := lattice_disc_eq_det_toMatrix₂ hL' b'
  have hch := det_toMatrix₂_traceForm_change B' B (Equiv.refl ι)
  have hreB : B.reindex (Equiv.refl ι) = B := by ext; simp
  rw [hreB, hP, ← RingHom.map_det] at hch
  rw [h1, h2, hch, hidx, hdet]
  congr 1
  simp only [eq_intCast]
  have h3 : ((Pz.det.natAbs ^ 2 : ℕ) : ℤ) = Pz.det ^ 2 := by
    push_cast; exact sq_abs _
  change ((Pz.det ^ 2 : ℤ) : ℚ) = ((Pz.det.natAbs ^ 2 : ℕ) : ℚ)
  rw [← h3, Int.cast_natCast]

/-- The index of one full lattice in another containing it is finite (nonzero). -/
theorem relIndex_ne_zero_of_isFullLattice {L L' : AddSubgroup A} (hL : IsFullLattice L)
    (hL' : IsFullLattice L') (hle : L ≤ L') (b : Basis ι ℤ L) (b' : Basis ι ℤ L') :
    L.relIndex L' ≠ 0 := by
  intro h0
  -- the index is `|det P|` for the integral change-of-basis matrix `P`, which is invertible
  -- over `ℚ`.
  set B := latticeBasisQ hL b
  set B' := latticeBasisQ hL' b'
  let v : ι → L' := fun j => ⟨b j, hle (b j).2⟩
  let Pz : Matrix ι ι ℤ := b'.toMatrix v
  have hP : B'.toMatrix B = (Int.castRingHom ℚ).mapMatrix Pz := by
    ext i j
    simp only [Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Pz,
      B, latticeBasisQ_apply, v]
    rw [latticeBasisQ_repr hL' b' _ (hle (b j).2)]
  let f : L' →+ A := L'.subtype
  let N : AddSubgroup L' := L.comap f
  have hrange : f.range = L' := by
    ext x
    simp [f]
  have hidx : L.relIndex L' = N.index := by
    rw [AddSubgroup.index_comap, hrange]
  let eN : L ≃+ N :=
    { toFun := fun x => ⟨⟨x, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let bN : Basis ι ℤ N := b.map eN.toIntLinearEquiv
  have hdet := AddSubgroup.index_eq_natAbs_det b' N bN
  have hv : (fun i => ((bN i : N) : L')) = v := by
    funext i
    rfl
  rw [hv, Basis.det_apply, ← hidx, h0] at hdet
  have hPz : Pz.det = 0 := Int.natAbs_eq_zero.1 hdet.symm
  have hinv : B'.toMatrix B * B.toMatrix B' = 1 := Basis.toMatrix_mul_toMatrix_flip B' B
  have := congrArg Matrix.det hinv
  rw [Matrix.det_mul, hP, ← RingHom.map_det, hPz, map_zero, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- `lem:discriminant-basics` (2) in the paper's literal form (auto tex line 2565): if
`L ⊆ L'` are full `ℤ`-lattices in `A` with `[L' : L] = p`, then `D_{L'} = D_L / p^2`.

`p` is any natural number, as in the printed statement (no primality is assumed there or
needed). No hypothesis `p ≠ 0` is added: it follows from fullness
(`relIndex_ne_zero_of_isFullLattice`). DIVERGENCES: (b), (c) of
`disc_lattice_eq_index_sq_mul`. -/
theorem disc_lattice_eq_div_of_index_eq {L L' : AddSubgroup A} (hL : IsFullLattice L)
    (hL' : IsFullLattice L') (hle : L ≤ L') (b : Basis ι ℤ L) (b' : Basis ι ℤ L') {p : ℕ}
    (hidx : L.relIndex L' = p) :
    disc (fun i => (b' i : A)) = disc (fun i => (b i : A)) / (p : ℚ) ^ 2 := by
  have hp : p ≠ 0 := hidx ▸ relIndex_ne_zero_of_isFullLattice hL hL' hle b b'
  rw [disc_lattice_eq_index_sq_mul hL hL' hle b b', hidx]
  have : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  field_simp

end index

section order

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An order is a full `ℤ`-lattice. -/
theorem IsOrder.isFullLattice {O : Subring A} (hO : IsOrder O) :
    IsFullLattice O.toAddSubgroup := by
  refine ⟨hO.1, ?_⟩
  obtain ⟨κ, _, _, ⟨b⟩⟩ := exists_basis hO
  refine le_trans (span_coe_eq_top hO b) (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact (b i).2

/-- Transport a `ℤ`-basis of an order to its underlying additive subgroup. -/
noncomputable def Subring.basisToAddSubgroup {O : Subring A} (b : Basis ι ℤ O) :
    Basis ι ℤ O.toAddSubgroup :=
  b.map
    ({ toFun := fun x => ⟨x, x.2⟩
       invFun := fun y => ⟨y, y.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl } : O ≃+ O.toAddSubgroup).toIntLinearEquiv

omit [Algebra ℚ A] [Fintype ι] [DecidableEq ι] in
@[simp] theorem Subring.basisToAddSubgroup_apply {O : Subring A} (b : Basis ι ℤ O) (i : ι) :
    ((Subring.basisToAddSubgroup b i : O.toAddSubgroup) : A) = (b i : A) := rfl

/-- The order case of `lem:discriminant-basics` (2) (auto tex line 2565), derived from the
lattice version `disc_lattice_eq_index_sq_mul`: if `O ⊆ O'` are orders then
`D_O = [O' : O]^2 · D_{O'}`. Same statement as `Basic.disc_eq_index_sq_mul`. -/
theorem disc_eq_index_sq_mul_of_lattice {O O' : Subring A} (hO : IsOrder O)
    (hO' : IsOrder O') (hle : O ≤ O') (b : Basis ι ℤ O) (b' : Basis ι ℤ O') :
    disc (fun i => (b i : A)) = (index O O' : ℚ) ^ 2 * disc (fun i => (b' i : A)) :=
  disc_lattice_eq_index_sq_mul hO.isFullLattice hO'.isFullLattice hle
    (Subring.basisToAddSubgroup b) (Subring.basisToAddSubgroup b')

/-- Literal index-`p` form for orders, derived from `disc_lattice_eq_div_of_index_eq`. -/
theorem disc_eq_div_of_index_eq_of_lattice {O O' : Subring A} (hO : IsOrder O)
    (hO' : IsOrder O') (hle : O ≤ O') (b : Basis ι ℤ O) (b' : Basis ι ℤ O') {p : ℕ}
    (hidx : index O O' = p) :
    disc (fun i => (b' i : A)) = disc (fun i => (b i : A)) / (p : ℚ) ^ 2 :=
  disc_lattice_eq_div_of_index_eq hO.isFullLattice hO'.isFullLattice hle
    (Subring.basisToAddSubgroup b) (Subring.basisToAddSubgroup b') hidx

end order

end CliffAuto.Orders
