import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# `prop:coset-reps-from-orbits`: coset representatives of `H \ G` from `H`-orbits

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:coset-reps-from-orbits` (statement L5959-5963, proof L5965-5989), in
§"Finite Index Subgroups and Passage to Suborders". The setup is L5946-5957.

Main declarations:
* `CliffAuto.CosetReps.coset_reps_from_orbits` — the `c_{i,j} g_i` are right coset
  representatives: every `g ∈ G` lies in exactly one `H c_{i,j} g_i`.
* `CliffAuto.CosetReps.cosetRepsEquiv` — the same as a bijection `(Σ i, J i) ≃ H \ G`.
* `CliffAuto.CosetReps.index_eq_finsum_relIndex` — `[G : H] = ∑ᵢ [G_{x_i} : H_{x_i}]`.

## Conventions

* `G` is a group acting on the left on `S` (`MulAction G S`), `H : Subgroup G`.
* The `H`-orbit representatives `x_1, …, x_n` are a family `x : ι → S` such that every
  `s ∈ S` is `h • x i` for some `h ∈ H` and exactly one `i` (hypothesis `hx`).
* `G_x = MulAction.stabilizer G x`; `H_x = H ∩ G_x`, so `[G_x : H_x] = H.relIndex G_x`.
* The coset representatives `c_{i,1}, …, c_{i,e_i}` of `H_{x_i} \ G_{x_i}` are a family
  `c i : J i → G` with `c i j ∈ G_{x_i}` and such that every `k ∈ G_{x_i}` lies in exactly one
  right coset `H_{x_i} c_{i,j}`, i.e. `k * (c i j)⁻¹ ∈ H` for exactly one `j` (for `k`, `c i j`
  in `G_{x_i}`, `k (c i j)⁻¹ ∈ H` iff it lies in `H_{x_i}`).
* "`g ∈ H c g_i`" is `g * (c * g_i)⁻¹ ∈ H`; right cosets `H \ G` are
  `Quotient (QuotientGroup.rightRel H)`.
-/

namespace CliffAuto.CosetReps

open MulAction

variable {G S : Type*} [Group G] [MulAction G S] (H : Subgroup G)
  {ι : Type*} {J : ι → Type*}

/-- **`prop:coset-reps-from-orbits`** (tex L5959-5963), first statement:
"The `c_{i,j}g_i` form a set of coset representatives of `H\G`: in other words, we have
`G = ∐_{i=1}^n ∐_{j=1}^{e_i} H c_{i,j} g_i`."

Formalized as: every `g : G` lies in `H c_{i,j} g_i` for exactly one index `⟨i, j⟩`.

Divergences (generalizations only):
* Transitivity of `G` on `S` is not assumed; it is used in the paper only to produce the
  `g_i` with `g_i x_0 = x_i`, which are taken here as data (`hg`).
* Finiteness of `[G : H]`, of the number of orbits and of each `e_i` is not needed for this
  part; the index families `ι`, `J i` are arbitrary. -/
theorem coset_reps_from_orbits (x : ι → S) (hx : ∀ s : S, ∃! i, ∃ h ∈ H, h • x i = s)
    (x₀ : S) (g : ι → G) (hg : ∀ i, g i • x₀ = x i)
    (c : ∀ i, J i → G) (hc_mem : ∀ i j, c i j ∈ stabilizer G (x i))
    (hc : ∀ i, ∀ k ∈ stabilizer G (x i), ∃! j, k * (c i j)⁻¹ ∈ H) :
    ∀ γ : G, ∃! p : Σ i, J i, γ * (c p.1 p.2 * g p.1)⁻¹ ∈ H := by
  intro γ
  obtain ⟨i, ⟨h, hH, hhx⟩, hi_uniq⟩ := hx (γ • x₀)
  -- `k = h⁻¹ γ g_i⁻¹` fixes `x_i`
  set k := h⁻¹ * γ * (g i)⁻¹ with hk
  have hk_mem : k ∈ stabilizer G (x i) := by
    rw [mem_stabilizer_iff, hk, mul_smul, mul_smul]
    conv_lhs => rw [← hg i, inv_smul_smul, ← hhx, inv_smul_smul]
  obtain ⟨j, hj, hj_uniq⟩ := hc i k hk_mem
  have key : ∀ j' : J i, γ * (c i j' * g i)⁻¹ = h * (k * (c i j')⁻¹) := by
    intro j'; simp only [hk, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨⟨i, j⟩, ?_, ?_⟩
  · show γ * (c i j * g i)⁻¹ ∈ H
    rw [key]; exact H.mul_mem hH hj
  · rintro ⟨i', j'⟩ hp
    simp only at hp
    -- `γ x₀ = h' x_{i'}` with `h' = γ (c g_{i'})⁻¹ ∈ H`
    have hi' : i' = i := by
      refine hi_uniq i' ⟨γ * (c i' j' * g i')⁻¹, hp, ?_⟩
      have hcx : c i' j' • x i' = x i' := hc_mem i' j'
      calc (γ * (c i' j' * g i')⁻¹) • x i'
          = (γ * (c i' j' * g i')⁻¹) • (c i' j' • (g i' • x₀)) := by rw [hg i', hcx]
        _ = (γ * (c i' j' * g i')⁻¹ * (c i' j' * g i')) • x₀ := by
          rw [← mul_smul, ← mul_smul, mul_assoc (γ * _)]
        _ = γ • x₀ := by rw [inv_mul_cancel_right]
    subst hi'
    have : k * (c i' j')⁻¹ ∈ H := by
      have h2 := H.mul_mem (H.inv_mem hH) hp
      rwa [key, ← mul_assoc, inv_mul_cancel, one_mul] at h2
    rw [hj_uniq j' this]

/-- `prop:coset-reps-from-orbits` in quotient form: `⟨i, j⟩ ↦ H c_{i,j} g_i` is a bijection
`(Σ i, J i) ≃ H \ G`. Same hypotheses and divergences as `coset_reps_from_orbits`. -/
noncomputable def cosetRepsEquiv (x : ι → S) (hx : ∀ s : S, ∃! i, ∃ h ∈ H, h • x i = s)
    (x₀ : S) (g : ι → G) (hg : ∀ i, g i • x₀ = x i)
    (c : ∀ i, J i → G) (hc_mem : ∀ i j, c i j ∈ stabilizer G (x i))
    (hc : ∀ i, ∀ k ∈ stabilizer G (x i), ∃! j, k * (c i j)⁻¹ ∈ H) :
    (Σ i, J i) ≃ Quotient (QuotientGroup.rightRel H) :=
  Equiv.ofBijective (fun p => Quotient.mk _ (c p.1 p.2 * g p.1)) <| by
    have hu := coset_reps_from_orbits H x hx x₀ g hg c hc_mem hc
    constructor
    · intro p q hpq
      have hr : QuotientGroup.rightRel H (c p.1 p.2 * g p.1) (c q.1 q.2 * g q.1) :=
        Quotient.exact hpq
      rw [QuotientGroup.rightRel_apply] at hr
      have hq : (c q.1 q.2 * g q.1) * (c q.1 q.2 * g q.1)⁻¹ ∈ H := by
        rw [mul_inv_cancel]; exact H.one_mem
      exact (hu _).unique hr hq
    · intro Q
      induction Q using Quotient.inductionOn with
      | h γ =>
        obtain ⟨p, hp, -⟩ := hu γ
        exact ⟨p, Quotient.sound ((QuotientGroup.rightRel_apply).2 hp)⟩

/-- Right coset representatives of `H_x \ G_x` exist: for `k ∈ G_x` there is exactly one
right coset `Q` of `H ⊓ G_x` in `G_x` with `k (out Q)⁻¹ ∈ H`. Used to make the index formula
independent of a choice of `c`. -/
private lemma exists_reps (K : Subgroup G) :
    ∀ k ∈ K, ∃! Q : Quotient (QuotientGroup.rightRel (H.subgroupOf K)),
      k * (Q.out : G)⁻¹ ∈ H := by
  intro k hk
  refine ⟨Quotient.mk _ ⟨k, hk⟩, ?_, ?_⟩
  · have h := Quotient.mk_out (s := QuotientGroup.rightRel (H.subgroupOf K)) ⟨k, hk⟩
    have h' := (QuotientGroup.rightRel_apply).1 h
    rw [Subgroup.mem_subgroupOf] at h'
    simpa using h'
  · intro Q hQ
    conv_lhs => rw [← Quotient.out_eq Q]
    apply Quotient.sound
    refine (QuotientGroup.rightRel_apply).2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using hQ

/-- **`prop:coset-reps-from-orbits`** (tex L5962-5963), second statement:
"Furthermore, the index of `H` in `G` is `∑_{i=1}^n [G_{x_i}:H_{x_i}]`."

Here `[G_{x_i} : H_{x_i}] = H.relIndex (stabilizer G (x i))` (`H_x = H ∩ G_x`) and the sum
is a `finsum`; under `[H.FiniteIndex]` the index set `ι` of orbits is shown to be finite.

Divergences: as in `coset_reps_from_orbits`, transitivity is replaced by the given `g_i`; the
coset representatives `c_{i,j}` are not needed (they are chosen internally). The paper's
standing hypothesis that `H` has finite index is the hypothesis `[H.FiniteIndex]`. -/
theorem index_eq_finsum_relIndex [H.FiniteIndex] (x : ι → S)
    (hx : ∀ s : S, ∃! i, ∃ h ∈ H, h • x i = s)
    (x₀ : S) (g : ι → G) (hg : ∀ i, g i • x₀ = x i) :
    H.index = ∑ᶠ i, H.relIndex (stabilizer G (x i)) := by
  let J : ι → Type _ := fun i =>
    Quotient (QuotientGroup.rightRel (H.subgroupOf (stabilizer G (x i))))
  let c : ∀ i, J i → G := fun i Q => (Q.out : G)
  have hc_mem : ∀ i j, c i j ∈ stabilizer G (x i) := fun i Q => (Q.out).2
  have hc : ∀ i, ∀ k ∈ stabilizer G (x i), ∃! j, k * (c i j)⁻¹ ∈ H :=
    fun i => exists_reps H (stabilizer G (x i))
  let e := cosetRepsEquiv H x hx x₀ g hg c hc_mem hc
  have hcardQ : Nat.card (Quotient (QuotientGroup.rightRel H)) = H.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)
  have : Finite (Quotient (QuotientGroup.rightRel H)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  have : Finite (Σ i, J i) := Finite.of_equiv _ e.symm
  have hJ : ∀ i, Finite (J i) := fun i =>
    Finite.of_injective (fun Q : J i => (⟨i, Q⟩ : Σ i, J i)) (fun _ _ h => by
      simpa using h)
  have : Finite ι :=
    Finite.of_injective (fun i => (⟨i, Quotient.mk _ 1⟩ : Σ i, J i)) (fun _ _ h => by
      simpa using congrArg Sigma.fst h)
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, ← hcardQ, ← Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

end CliffAuto.CosetReps
