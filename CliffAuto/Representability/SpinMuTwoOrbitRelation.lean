import CliffAuto.Representability.SpinMuTwoFreeAction

/-!
# The scalar action relation on Spin points

For matrix-form `Spin_Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), two Spin points are related when one is a
scalar `μ₂` translate of the other. On every commutative-ring point
set this is an equivalence relation, and the scalar witness is unique.
These are the pointwise relation properties needed to construct the
finite locally free action groupoid over `ℤ`; that scheme-theoretic
construction and its affine quotient are separate obligations.
-/

open CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoOrbitRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
variable (R : Type) [CommRing R]

/-- The scalar orbit relation on matrix-form Spin points. -/
def scalarRelated (x y : (CFQ M).spinSub R) : Prop :=
  ∃ ζ : rootsOfUnity 2 R, (CFQ M).muTwo R ζ * x = y

/-- The action graph embeds in the product of two Spin point sets over
every commutative ring. -/
theorem scalarGraph_injective :
    Function.Injective
      (fun p : (CFQ M).spinSub R × rootsOfUnity 2 R =>
        (p.1, (CFQ M).muTwo R p.2 * p.1)) := by
  intro p q h
  have hfirst : p.1 = q.1 :=
    congrArg (fun z : (CFQ M).spinSub R × (CFQ M).spinSub R => z.1) h
  cases p with
  | mk x ζ =>
    cases q with
    | mk y η =>
      cases hfirst
      have hsecond : (CFQ M).muTwo R ζ * x =
          (CFQ M).muTwo R η * x :=
        congrArg (fun z : (CFQ M).spinSub R × (CFQ M).spinSub R => z.2) h
      have hζ : ζ = η :=
        SpinMuTwoFreeAction.scalarOrbit_injective M R x hsecond
      cases hζ
      rfl

/-- If two Spin points are scalar-related, the scalar is unique. -/
theorem scalarRelated_unique (x y : (CFQ M).spinSub R)
    (h : scalarRelated M R x y) :
    ∃! ζ : rootsOfUnity 2 R, (CFQ M).muTwo R ζ * x = y := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ, hζ, ?_⟩
  intro η hη
  exact SpinMuTwoFreeAction.scalarOrbit_injective M R x (hη.trans hζ.symm)

/-- The scalar orbit relation is an equivalence relation on the Spin
points of every commutative ring. -/
theorem scalarRelated_equivalence : Equivalence (scalarRelated M R) := by
  letI : Group ((CFQ M).spinSub R) := CliffFamily.spinSub.group (CFQ M)
  constructor
  · intro x
    exact ⟨1, by simp⟩
  · intro x y h
    obtain ⟨ζ, hζ⟩ := h
    refine ⟨ζ⁻¹, ?_⟩
    calc
      (CFQ M).muTwo R ζ⁻¹ * y =
          (CFQ M).muTwo R ζ⁻¹ * ((CFQ M).muTwo R ζ * x) := by rw [hζ]
      _ = x := by simp [← mul_assoc]
  · intro x y z hxy hyz
    obtain ⟨ζ, hζ⟩ := hxy
    obtain ⟨η, hη⟩ := hyz
    refine ⟨η * ζ, ?_⟩
    calc
      (CFQ M).muTwo R (η * ζ) * x =
          (CFQ M).muTwo R η * ((CFQ M).muTwo R ζ * x) := by
            simp [mul_assoc]
      _ = (CFQ M).muTwo R η * y := by rw [hζ]
      _ = z := hη

/-- Scalar relatedness is preserved by every change of coefficient ring. -/
theorem scalarRelated_map {S : Type} [CommRing S] (f : R →+* S)
    (x y : (CFQ M).spinSub R) (h : scalarRelated M R x y) :
    scalarRelated M S ((CFQ M).spinMap f x) ((CFQ M).spinMap f y) := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨restrictRootsOfUnity f 2 ζ, ?_⟩
  have hμ : (CFQ M).spinMap f ((CFQ M).muTwo R ζ) =
      (CFQ M).muTwo S (restrictRootsOfUnity f 2 ζ) := by
    apply Subtype.ext
    simpa [CliffFamily.muTwo, restrictRootsOfUnity_coe_apply] using
      (CFQ M).muTwo_natural f ζ
  calc
    (CFQ M).muTwo S (restrictRootsOfUnity f 2 ζ) * (CFQ M).spinMap f x =
        (CFQ M).spinMap f ((CFQ M).muTwo R ζ) * (CFQ M).spinMap f x := by rw [hμ]
    _ = (CFQ M).spinMap f ((CFQ M).muTwo R ζ * x) := (map_mul _ _ _).symm
    _ = (CFQ M).spinMap f y := congrArg _ hζ

#print axioms CliffAuto.Representability.SpinMuTwoOrbitRelation.scalarGraph_injective
#print axioms CliffAuto.Representability.SpinMuTwoOrbitRelation.scalarRelated_unique
#print axioms CliffAuto.Representability.SpinMuTwoOrbitRelation.scalarRelated_equivalence
#print axioms CliffAuto.Representability.SpinMuTwoOrbitRelation.scalarRelated_map

end CliffAuto.Representability.SpinMuTwoOrbitRelation
