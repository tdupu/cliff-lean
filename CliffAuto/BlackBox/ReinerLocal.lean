import Mathlib
import CliffAuto.BlackBox.Reiner
import CliffAuto.Orders.MaximalOrdersInner

/-!
# Black boxes for the local and archimedean steps of `prop:maximal-orders-unique` (2), (3)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`prop:maximal-orders-unique` (statement L2611-2627, proof L2629-2704). NIGHT-QUEUE item 74.
Companion of `CliffAuto.BlackBox.Reiner` (item 69), same discipline: every black box is a
`def … : Prop`, never an `axiom`, and is assumed only as an explicit hypothesis by
`CliffAuto.Orders.MaximalOrdersGC`. `#print axioms` of everything using it stays standard.

**Pinpoints verified (2026-11-17)** against the OUP 2003 reissue; see lean-auto/PINPOINT-CHECK.md. The
numbers are those cited in the manuscript proof. Each docstring says what is assumed and, where
the black box bundles several facts, which ones.

## Definitions (genuine, nothing assumed)

* `sPlus q b`, `sMinus q b`: the numbers `s₊`, `s₋` of positive and negative coefficients
  `d_j = q (b j)` (tex L2614).

## Black boxes

* `LocalIndexDvdTwo` (Reiner Theorem 32.19 as cited at L2676): if `A ≅ Aᵒᵖ` (class of order
  `≤ 2` in the Brauer group) every local index divides `2`.
* `LocalIndexBaseChange` (Reiner Theorem 31.9 as cited at L2677): the local index of
  `K ⊗_ℚ B` at `𝔭 | p` is `m_p(B) / gcd(m_p(B), [K_𝔭 : ℚ_p])`, `[K_𝔭 : ℚ_p] = e(𝔭|p) f(𝔭|p)`.
* `CliffordRealPlaceRamification` (L2678-2682; classification of real Clifford algebras, no
  source cited in the manuscript): a real place of `K` ramifies in `C` iff `s₊ - s₋ ≡ 3 mod 8`.
* `NrdClassSemilinear` (L2691-2694; Reiner §9 for `nrd ∘ α = σ ∘ nrd`): for a `σ`-semilinear
  ring automorphism `α` of `A` over a quadratic field, `d(αΛ₁, αΛ₂) = -d(Λ₁, Λ₂)`.
* `CliffordAlphaStableMaximalOrder` (L2696-2704; Reiner 5.3, 11.6, 12.8, 14.3): some maximal
  order `Λ` of `C` has `d(Λ, αΛ) = 0`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-16, working for Taylor Dupuy. The black-box statements are AI translations of the cited
textbook results and of the manuscript's use of them; their fidelity to the sources has NOT been
checked against the books, and has not been reviewed by a human.
-/

namespace CliffAuto.BlackBox.ReinerLocal

open NumberField Module IsDedekindDomain TensorProduct CliffAuto.BlackBox.Reiner
open CliffAuto.Clifford CliffAuto.Clifford.CSA

universe u v

section Defs

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) {r : ℕ}
  (b : Module.Basis (Fin r) ℚ W)

/-- `s₊`: the number of `j` with `d_j = q (b j) > 0` (tex L2614). -/
noncomputable def sPlus : ℕ := (Finset.univ.filter fun j => 0 < q (b j)).card

/-- `s₋`: the number of `j` with `d_j = q (b j) < 0` (tex L2614). -/
noncomputable def sMinus : ℕ := (Finset.univ.filter fun j => q (b j) < 0).card

end Defs

section BlackBoxes

/-- **Black box: local indices of an algebra of exponent `≤ 2`** (Reiner Theorem 32.19, index = exponent = lcm of local indices; verified). If a central simple algebra `A` over a number field `F` is
isomorphic to its opposite (equivalently its Brauer class has order `≤ 2`, since
`[Aᵒᵖ] = [A]⁻¹`), then for every degree `n` with `[A : F] = n²` and every finite prime `𝔭` the
local index `m_𝔭` of `A` (`Reiner.localIndex`) divides `2`. Bundled: `[Aᵒᵖ] = [A]⁻¹`, and
"local index = local exponent divides the global exponent". -/
def LocalIndexDvdTwo : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A],
    Nonempty (A ≃ₐ[F] Aᵐᵒᵖ) → ∀ n : ℕ, finrank F A = n ^ 2 →
      ∀ 𝔭 : HeightOneSpectrum (𝓞 F), localIndex F A n 𝔭 ∣ 2

/-- **Black box: local index after a scalar extension** (Reiner Theorem 31.9 with Theorem 31.4 (local index = exponent); verified). Let `B` be a central simple `ℚ`-algebra with `[B : ℚ] = n²`, `K`
a number field and `A ≅ K ⊗_ℚ B` (as `K`-algebras). If the prime `𝔭` of `𝓞_K` lies over the prime
`p` of `𝓞_ℚ`, then `m_𝔭(A) = m_p(B) / gcd(m_p(B), [K_𝔭 : ℚ_p])`, where the local degree is
`[K_𝔭 : ℚ_p] = e(𝔭|p) f(𝔭|p)` (ramification index times inertia degree over `ℤ`). Bundled:
Reiner's local statement "an extension `L/F` of local fields of degree `d` divides the index
`m` of `A` by `gcd(m, d)`", the identification `(K ⊗ B)_𝔭 = K_𝔭 ⊗_{ℚ_p} B_p`, and
`[K_𝔭 : ℚ_p] = e f`. -/
def LocalIndexBaseChange : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (B : Type v) [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [Algebra.IsCentral ℚ B] [IsSimpleRing B]
    (A : Type v) [Ring A] [Algebra K A], Nonempty (K ⊗[ℚ] B ≃ₐ[K] A) →
    ∀ n : ℕ, finrank ℚ B = n ^ 2 →
    ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (p : HeightOneSpectrum (𝓞 ℚ)),
      𝔭.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal →
      localIndex K A n 𝔭 = localIndex ℚ B n p /
        Nat.gcd (localIndex ℚ B n p) (𝔭.asIdeal.ramificationIdx ℤ * 𝔭.asIdeal.inertiaDeg ℤ)

/-- **Black box: the ramified real places of `C`** (L2678-2682; the manuscript cites no source
for the classification of real Clifford algebras; pinpoint none). Let `q = Σ d_j x_j²`
(orthogonal basis `b`, all `d_j ≠ 0`) with `r` odd and `δ` not a square, and `K` a number field
over which `C = Clf(q)` is central. Then a real place `w` of `K` ramifies in `C`
(`C ⊗_{K,w} ℝ` is not a matrix algebra over `ℝ`) iff `s₊ - s₋ ≡ 3 mod 8`. Bundled: (i) the parity
involution identifies the completions of `C` at the two real places, so both ramify exactly when
`C ⊗_ℚ ℝ ≅ M(ℍ) × M(ℍ)`; (ii) the classification of real Clifford algebras: with `i_j² = -d_j`,
this happens iff `s₊ - s₋ ≡ 3 mod 8`. -/
def CliffordRealPlaceRamification : Prop :=
  ∀ (W : Type v) [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) (r : ℕ)
    (b : Module.Basis (Fin r) ℚ W), IsOrthoBasis q b → (∀ j, q (b j) ≠ 0) → Odd r →
    (∀ s : ℚ, s ^ 2 ≠ Jscalar q b) →
    ∀ (K : Type u) [Field K] [NumberField K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
      (w : InfinitePlace K), w.IsReal →
      (IsRamifiedRealPlace K (Clf q) w ↔ ((sPlus q b : ℤ) - sMinus q b) % 8 = 3)

/-- **Black box: `d` changes sign under a semilinear automorphism** (L2691-2694; Reiner (9.3) for the independence of the reduced characteristic polynomial from the splitting, giving `nrd ∘ α = σ ∘ nrd`; the statement itself is not in Reiner). Let `F`
be a quadratic number field with nontrivial automorphism `σ`, `A` central simple over `F`, and
`α` a ring automorphism of `A` with `α(f a) = σ(f) α(a)`. Then for maximal orders `Λ₁, Λ₂`,
`d(αΛ₁, αΛ₂) = d(Λ₁, Λ₂)⁻¹` in `Cl_A(𝓞_F)/H_A`. Bundled: `α(M)` connects `αΛ₁` to `αΛ₂` and
`Nrd(αM) = σ(Nrd M)` (from `nrd ∘ α = σ ∘ nrd`), and `𝔞 σ(𝔞) = N(𝔞) 𝓞_F` with `N(𝔞) ∈ ℚ_{>0}`,
so `σ` acts as inversion on `Cl_A(𝓞_F)/H_A`. -/
def NrdClassSemilinear : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A],
    finrank ℚ F = 2 →
    ∀ (σ : F ≃+* F) (α : A ≃+* A), σ ≠ RingEquiv.refl F →
      (∀ x : F, α (algebraMap F A x) = algebraMap F A (σ x)) →
    ∀ (n : ℕ) (nrd : A → F), finrank F A = n ^ 2 → IsReducedNorm F n nrd →
    ∀ Λ₁ Λ₂ : Subring A, IsMaximalOFOrder F Λ₁ → IsMaximalOFOrder F Λ₂ →
      ∀ g : EichlerGroup F A n, NrdClass F n nrd Λ₁ Λ₂ g →
        NrdClass F n nrd (Λ₁.map (α : A →+* A)) (Λ₂.map (α : A →+* A)) g⁻¹

open CliffAuto.Orders.MaximalOrdersInner in
/-- **Black box: a maximal order with `d(Λ, αΛ) = 0`** (L2696-2704: the manuscript's construction
from local maximal orders, using Reiner Theorem 5.3, Corollary 11.6, Theorem 12.8 and the
discussion after Theorem 14.3; pinpoints NOT verified). For `r > 3` odd and `δ` not a square,
`K` a number field over which `C = Clf(q)` is central and `α` the parity involution, there is a
maximal `𝓞_K`-order `Λ` of `C` with `d(Λ, αΛ)` trivial. This is a step of the manuscript's
proof, not a textbook theorem; it is black-boxed because it needs local maximal orders,
completions of lattices and the local-global correspondence, none of which is formalized. -/
def CliffordAlphaStableMaximalOrder : Prop :=
  ∀ (W : Type v) [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) (r : ℕ)
    (b : Module.Basis (Fin r) ℚ W), IsOrthoBasis q b → (∀ j, q (b j) ≠ 0) → Odd r → 3 < r →
    (∀ s : ℚ, s ^ 2 ≠ Jscalar q b) →
    ∀ (K : Type u) [Field K] [NumberField K] [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
      (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 → IsReducedNorm K n nrd →
      ∃ Λ : Subring (Clf q), IsMaximalOFOrder K Λ ∧
        NrdClass K n nrd Λ (Λ.map ((alpha (q := q) : Clf q ≃+* Clf q) : Clf q →+* Clf q)) 1

end BlackBoxes

end CliffAuto.BlackBox.ReinerLocal
