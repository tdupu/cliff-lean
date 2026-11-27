import CliffAuto.Representability.SpinMuTwoNatMono

/-!
# Freeness of the scalar μ₂ action on Spin points

The quotient construction invoked in the proof of
`thm:short-exact-sequence` (auto-tex L3594–L3614) uses the free scalar
`μ₂` action on Spin. Here freeness is checked on every commutative-ring
point set of the matrix-form `Q` model. This does not by itself construct
or represent the fppf quotient.
-/

open CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoFreeAction

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
variable (R : Type) [CommRing R]

/-- For each Spin point, multiplication by the scalar μ₂ points is injective. -/
theorem scalarOrbit_injective (x : (CFQ M).spinSub R) :
    Function.Injective
      (fun ζ : rootsOfUnity 2 R => (CFQ M).muTwo R ζ * x) := by
  letI : Group ((CFQ M).spinSub R) := CliffFamily.spinSub.group (CFQ M)
  intro ζ η h
  apply (CFQ M).muTwo_injective
  exact mul_right_cancel h

/-- A scalar μ₂ element fixing a Spin point is the identity. -/
theorem scalarFix_eq_one (ζ : rootsOfUnity 2 R)
    (x : (CFQ M).spinSub R)
    (h : (CFQ M).muTwo R ζ * x = x) : ζ = 1 := by
  apply scalarOrbit_injective M R x
  simpa using h

#print axioms CliffAuto.Representability.SpinMuTwoFreeAction.scalarOrbit_injective
#print axioms CliffAuto.Representability.SpinMuTwoFreeAction.scalarFix_eq_one

end CliffAuto.Representability.SpinMuTwoFreeAction
