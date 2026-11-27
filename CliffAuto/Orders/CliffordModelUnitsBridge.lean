import CliffAuto.Orders.EuclideanBridgeFull
import CliffAuto.Orders.CliffordModelBridge

/-!
# Clifford units across the rational weighted model

The two order-level copies of Clifford units in `defn:CliffordGroup`
(auto-tex L1315) use
`CliffordAlgebra (Orders.Clifford.mathlibForm d)` and
`Clifford.Clf (Clifford.wSumSq d)`.  The existing algebra equivalence
`Orders.Units.clfEquiv` transports the Clifford monoid and the subring;
this file transports the remaining unit condition.
-/

namespace CliffAuto.Orders.CliffordModelUnitsBridge

open CliffAuto.Clifford

variable {k : ℕ} (d : Fin k → ℚ)

/-- The algebra equivalence obtained by identifying the weighted quadratic forms
is the same as the previously constructed isometry equivalence: both fix the
generators in `defn:CliffordAlgebra` (auto-tex L1036–1045). -/
theorem clfEquiv_eq_units :
    CliffordModelBridge.clfEquiv d = CliffAuto.Orders.Units.clfEquiv d := by
  apply AlgEquiv.ext
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
      exact (CliffordModelBridge.clfEquiv_ι d v).trans
        (CliffAuto.Orders.Units.clfEquiv_ι d v).symm
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

private noncomputable def orderEquiv
    (O : Subring (CliffAuto.Orders.Clifford.Clf d)) :
    O ≃+* EuclideanBridgeFull.mapO d O :=
  Subring.equivMapOfInjective O
    (CliffAuto.Orders.Units.clfEquiv d).toRingEquiv.toRingHom
    (CliffAuto.Orders.Units.clfEquiv d).injective

private theorem orderEquiv_coe (O : Subring (CliffAuto.Orders.Clifford.Clf d))
    (x : O) :
    ((orderEquiv d O x : EuclideanBridgeFull.mapO d O) : Clf (wSumSq d)) =
      CliffAuto.Orders.Units.clfEquiv d x := by
  rfl

private theorem isUnit_order_iff (O : Subring (CliffAuto.Orders.Clifford.Clf d))
    (x : CliffAuto.Orders.Clifford.Clf d) (hx : x ∈ O)
    (hy : CliffAuto.Orders.Units.clfEquiv d x ∈ EuclideanBridgeFull.mapO d O) :
    IsUnit (⟨x, hx⟩ : O) ↔
      IsUnit (⟨CliffAuto.Orders.Units.clfEquiv d x, hy⟩ :
        EuclideanBridgeFull.mapO d O) := by
  let eO := orderEquiv d O
  have heq : eO ⟨x, hx⟩ =
      (⟨CliffAuto.Orders.Units.clfEquiv d x, hy⟩ :
        EuclideanBridgeFull.mapO d O) := by
    apply Subtype.ext
    exact orderEquiv_coe d O ⟨x, hx⟩
  constructor
  · intro hu
    rw [← heq]
    exact hu.map eO.toRingHom
  · intro hu
    rw [← heq] at hu
    have h' := hu.map eO.symm.toRingHom
    change IsUnit (eO.symm (eO ⟨x, hx⟩)) at h'
    simpa only [RingEquiv.symm_apply_apply] using h'

private theorem mem_ordersGroup_iff_apply
    (x : CliffAuto.Orders.Clifford.Clf d) :
    x ∈ CliffAuto.Orders.Clifford.cliffordGroup d ↔
      CliffAuto.Orders.Units.clfEquiv d x ∈ cliffordGroup (wSumSq d) := by
  change (x ∈ CliffAuto.Orders.Clifford.cliffordMonoid d ∧ IsUnit x) ↔
    (CliffAuto.Orders.Units.clfEquiv d x ∈ cliffordMonoid (wSumSq d) ∧
      IsUnit (CliffAuto.Orders.Units.clfEquiv d x))
  constructor
  · rintro ⟨hm, hu⟩
    exact ⟨(EuclideanBridgeFull.mem_ordersMonoid_iff_apply x).1 hm,
      hu.map (CliffAuto.Orders.Units.clfEquiv d).toRingHom⟩
  · rintro ⟨hm, hu⟩
    refine ⟨(EuclideanBridgeFull.mem_ordersMonoid_iff_apply x).2 hm, ?_⟩
    have h' := hu.map (CliffAuto.Orders.Units.clfEquiv d).symm.toRingHom
    change IsUnit ((CliffAuto.Orders.Units.clfEquiv d).symm
      (CliffAuto.Orders.Units.clfEquiv d x)) at h'
    simpa only [AlgEquiv.symm_apply_apply] using h'

/-- The two copies of `S^× = U(S) ∩ Clf(W,q)^×` in `defn:CliffordGroup`
(auto-tex L1315) agree after transporting
the order and its elements along `Orders.Units.clfEquiv`. -/
theorem cliffordUnits_iff_apply
    (O : Subring (CliffAuto.Orders.Clifford.Clf d))
    (x : CliffAuto.Orders.Clifford.Clf d) :
    x ∈ CliffAuto.Orders.Clifford.cliffordUnits O ↔
      CliffAuto.Orders.Units.clfEquiv d x ∈
        CliffAuto.Orders.Units.cliffordUnits d (EuclideanBridgeFull.mapO d O) := by
  constructor
  · rintro ⟨hx, hu, hg⟩
    have hy : CliffAuto.Orders.Units.clfEquiv d x ∈
        EuclideanBridgeFull.mapO d O :=
      (EuclideanBridgeFull.apply_mem_mapO (d := d) (O := O) (x := x)).2 hx
    exact ⟨hy, (isUnit_order_iff d O x hx hy).1 hu,
      (mem_ordersGroup_iff_apply d x).1 hg⟩
  · rintro ⟨hy, hu, hg⟩
    have hx : x ∈ O :=
      (EuclideanBridgeFull.apply_mem_mapO (d := d) (O := O) (x := x)).1 hy
    exact ⟨hx, (isUnit_order_iff d O x hx hy).2 hu,
      (mem_ordersGroup_iff_apply d x).2 hg⟩

/-- The unit-predicate transport is through `CliffordModelBridge.clfEquiv`
itself (`defn:CliffordGroup`, auto-tex L1315). -/
theorem cliffordUnits_iff_apply_model
    (O : Subring (CliffAuto.Orders.Clifford.Clf d))
    (x : CliffAuto.Orders.Clifford.Clf d) :
    x ∈ CliffAuto.Orders.Clifford.cliffordUnits O ↔
      CliffordModelBridge.clfEquiv d x ∈
        CliffAuto.Orders.Units.cliffordUnits d (EuclideanBridgeFull.mapO d O) := by
  simpa only [clfEquiv_eq_units] using cliffordUnits_iff_apply d O x

#print axioms clfEquiv_eq_units
#print axioms cliffordUnits_iff_apply
#print axioms cliffordUnits_iff_apply_model

end CliffAuto.Orders.CliffordModelUnitsBridge
