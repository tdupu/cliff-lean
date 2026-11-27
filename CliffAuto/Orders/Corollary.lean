import CliffAuto.Orders.Local

/-!
# Maximal orders as tuples of `p`-maximal orders

Manuscript: `cliff-revised.tex`, Section 3, the unlabelled Corollary at lines 2537–2560,
with the hypothesis "`[O_{p_i} : O]` a power of `p_i`" added as in the referee's finding
S03-02 (`sec-03-orders.md`, marked RESOLVED-IN-REPORT: with that hypothesis the given proof is
correct).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-08.
The Lean statement is an AI translation of the repaired manuscript statement, with the
divergences recorded in the docstring; the proof was produced by the agent and is checked by
Lean. No human has reviewed this file yet. Responsibility for the mathematics remains with
the human authors of the manuscript.
-/

namespace CliffAuto.Orders

open Module

universe u

variable {A : Type u} [Ring A] [Algebra ℚ A]

theorem addSubgroup_fg_of_le {G : Type*} [AddCommGroup G] {H K : AddSubgroup G} (hK : K.FG)
    (h : H ≤ K) : H.FG := by
  have : Module.Finite ℤ K :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg K).2 hK)
  have : Module.Finite ℤ H :=
    Module.Finite.of_injective (AddSubgroup.inclusion h).toIntLinearMap
      (AddSubgroup.inclusion_injective h)
  exact (AddGroup.fg_iff_addSubgroup_fg H).1 (Module.Finite.iff_addGroup_fg.1 this)

theorem isOrder_of_le_of_le {O R M : Subring A} (hO : IsOrder O) (hM : IsOrder M)
    (h1 : O ≤ R) (h2 : R ≤ M) : IsOrder R :=
  ⟨addSubgroup_fg_of_le hM.1 h2, eq_top_iff.2 (hO.2 ▸ Algebra.adjoin_mono h1)⟩

theorem isOrder_of_toAddSubgroup_eq_sup {O R O₁ O₂ : Subring A} (hO : IsOrder O)
    (h₁ : IsOrder O₁) (h₂ : IsOrder O₂) (hOR : O ≤ R)
    (hR : R.toAddSubgroup = O₁.toAddSubgroup ⊔ O₂.toAddSubgroup) : IsOrder R :=
  ⟨hR ▸ h₁.1.sup h₂.1, eq_top_iff.2 (hO.2 ▸ Algebra.adjoin_mono hOR)⟩

/-- The primes `p` with `p^2 ∣ z`. -/
def discPrimes (z : ℤ) : Finset ℕ :=
  z.natAbs.primeFactors.filter fun p => p ^ 2 ∣ z.natAbs

theorem prime_of_mem_discPrimes {z : ℤ} {p : ℕ} (hp : p ∈ discPrimes z) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Subring A}

theorem index_sq_dvd (hO : IsOrder O) (b : Basis ι ℤ O) {z : ℤ}
    (hz : disc (fun i => (b i : A)) = z) (hz0 : z ≠ 0) {M : Subring A} (hM : IsOrder M)
    (hle : O ≤ M) : index O M ≠ 0 ∧ (index O M) ^ 2 ∣ z.natAbs := by
  obtain ⟨κ, _, _, ⟨bM⟩⟩ := exists_basis hM
  let e : κ ≃ ι := (basisQ hM bM).indexEquiv (basisQ hO b)
  have hrel := disc_eq_index_sq_mul hO hM hle b (bM.reindex e)
  obtain ⟨w, hw⟩ := disc_isInt hM (bM.reindex e)
  rw [hz, hw] at hrel
  have hzint : z = (index O M : ℤ) ^ 2 * w := by exact_mod_cast hrel
  constructor
  · intro h0
    rw [h0] at hzint
    simp at hzint
    exact hz0 hzint
  · have : ((index O M ^ 2 : ℕ) : ℤ) ∣ z := ⟨w, by push_cast; exact hzint⟩
    exact Int.natCast_dvd.1 this

theorem primeFactors_index_subset (hO : IsOrder O) (b : Basis ι ℤ O) {z : ℤ}
    (hz : disc (fun i => (b i : A)) = z) (hz0 : z ≠ 0) {M : Subring A} (hM : IsOrder M)
    (hle : O ≤ M) : (index O M).primeFactors ⊆ discPrimes z := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ^ 2 ∣ z.natAbs :=
    dvd_trans (pow_dvd_pow_of_dvd hpn 2) (index_sq_dvd hO b hz hz0 hM hle).2
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp', ?_, Int.natAbs_ne_zero.2 hz0⟩, h2⟩
  exact dvd_trans (dvd_pow_self p two_ne_zero) h2

end

variable {O M : Subring A}

theorem primaryPart_eq_self_of_not_dvd (hle : O ≤ M) (hn : index O M ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ index O M) : primaryPart O M {p} = O := by
  apply le_antisymm
  · rintro x ⟨hx, k, hk⟩
    rw [Finset.prod_singleton] at hk
    exact mem_of_coprime_nsmul_mem (Nat.Coprime.pow_left k
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)) hk (index_nsmul_mem O M hx)
  · exact le_primaryPart hle _

theorem index_self (O : Subring A) : index O O = 1 :=
  AddSubgroup.relIndex_self _

theorem index_primaryPart_single (hle : O ≤ M) (hn : index O M ≠ 0) {p : ℕ} (hp : p.Prime) :
    index O (primaryPart O M {p}) = p ^ (index O M).factorization p := by
  by_cases hpn : p ∣ index O M
  · have hS : ({p} : Finset ℕ) ⊆ (index O M).primeFactors := by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩
    have := ((orders_local hle hn).1 {p} hS).2.2.1
    rwa [Finset.prod_singleton] at this
  · rw [primaryPart_eq_self_of_not_dvd hle hn hp hpn, index_self,
      Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero]

/-- `M = O ⊔ ⨆_{p ∈ T} O_p` for any finite set `T` of primes containing the primes of
`[M : O]`. -/
theorem eq_sup_primaryPart (hle : O ≤ M) (hn : index O M ≠ 0) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hsub : (index O M).primeFactors ⊆ T) :
    M = O ⊔ ⨆ p ∈ T, primaryPart O M {p} := by
  rw [← primaryPart_eq_sup hle hT]
  apply le_antisymm
  · intro x hx
    refine ⟨hx, index O M, ?_⟩
    have h1 : index O M ∣ (∏ p ∈ T, p) ^ index O M := by
      have h := sPart_dvd_prod_pow hn (index O M).primeFactors
      have hnn : sPart (index O M) (index O M).primeFactors = index O M := by
        have := Nat.prod_factorization_pow_eq_self hn
        rw [Finsupp.prod, Nat.support_factorization] at this
        exact this
      rw [hnn] at h
      exact dvd_trans h (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hsub) _)
    obtain ⟨c, hc⟩ := h1
    rw [hc, mul_comm, mul_smul]
    exact O.toAddSubgroup.nsmul_mem (index_nsmul_mem O M hx) _
  · exact primaryPart_le T

theorem le_primaryPart_of_index_eq_pow {R : Subring A} (hR : R ≤ M) {p a : ℕ}
    (hidx : index O R = p ^ a) : R ≤ primaryPart O M {p} := by
  intro x hx
  refine ⟨hR hx, a, ?_⟩
  rw [Finset.prod_singleton, ← hidx]
  exact index_nsmul_mem O R hx

theorem index_mul_index {O R R' : Subring A} (h1 : O ≤ R) (h2 : R ≤ R') :
    index O R * index R R' = index O R' :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2

/-- A `p`-maximal order `P ⊇ O` of `p`-power index inside an order `M'` is the `p`-part of
`M'`. -/
theorem primaryPart_eq_of_isPMaximal {ι : Type*} [Fintype ι] [DecidableEq ι] (hO : IsOrder O)
    (b : Basis ι ℤ O) {z : ℤ} (hz : disc (fun i => (b i : A)) = z) (hz0 : z ≠ 0)
    {M' P : Subring A} (hM' : IsOrder M') {p : ℕ} (hp : p.Prime) (hP : IsPMaximal p P)
    (hOP : O ≤ P) {a : ℕ} (hidx : index O P = p ^ a) (hPM : P ≤ M') :
    primaryPart O M' {p} = P := by
  have hOM' := hOP.trans hPM
  have hn := (index_sq_dvd hO b hz hz0 hM' hOM').1
  have hle : P ≤ primaryPart O M' {p} := le_primaryPart_of_index_eq_pow hPM hidx
  have hord : IsOrder (primaryPart O M' {p}) :=
    isOrder_of_le_of_le hO hM' (le_primaryPart hOM' _) (primaryPart_le _)
  have hmul := index_mul_index hOP hle
  rw [index_primaryPart_single hOM' hn hp, hidx] at hmul
  have hdvd : index P (primaryPart O M' {p}) ∣ p ^ (index O M').factorization p :=
    Dvd.intro_left _ hmul
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hnot := hP.2 _ hord hle
  have hi0 : i = 0 := by
    by_contra h0
    exact hnot (hieq ▸ dvd_pow_self p h0)
  rw [hi0, pow_zero] at hieq
  refine le_antisymm ?_ hle
  exact AddSubgroup.relIndex_eq_one.1 hieq

/-- The unlabelled Corollary after `lem:orders-local` (lines 2537–2560), repaired as in
S03-02: for an order `O` with discriminant `D_O = z ≠ 0`, and `S` the set of primes whose
squares divide `D_O`, there is a bijection between the maximal orders containing `O` and the
tuples `(O_p)_{p ∈ S}` of `p`-maximal orders containing `O` **with `[O_p : O]` a power of
`p`**, given in one direction by `M ↦ (O_p(M))_p` (`lem:orders-local`) and in the other by
the sum (the ring generated by `O` and the `O_p`).

DIVERGENCE: (i) the hypothesis "`[O_p : O]` a power of `p`" is added (S03-02; without it the
map is not injective); (ii) `D_O ≠ 0` is assumed (implicit in the paper's semisimple setting;
otherwise `S` is infinite); (iii) the inverse map is stated as `O ⊔ ⨆_p O_p` (the ring
generated), which is the group sum by `lem:sum-orders`. -/
theorem maximal_orders_equiv_tuples {ι : Type*} [Fintype ι] [DecidableEq ι] (hO : IsOrder O)
    (b : Basis ι ℤ O) {z : ℤ} (hz : disc (fun i => (b i : A)) = z) (hz0 : z ≠ 0) :
    ∃ e : {M : Subring A // IsMaximalOrder M ∧ O ≤ M} ≃
        {t : discPrimes z → Subring A // ∀ p : discPrimes z, IsPMaximal (p : ℕ) (t p) ∧
          O ≤ t p ∧ ∃ a : ℕ, index O (t p) = (p : ℕ) ^ a},
      (∀ M p, (e M).1 p = primaryPart O M.1 {(p : ℕ)}) ∧
      (∀ t, (e.symm t).1 = O ⊔ ⨆ p, t.1 p) := by
  classical
  set S := discPrimes z with hSdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => prime_of_mem_discPrimes hp
  -- forward direction: the `p`-parts of a maximal order
  have fwd : ∀ M : Subring A, IsMaximalOrder M → O ≤ M → ∀ p ∈ S,
      IsPMaximal p (primaryPart O M {p}) ∧ O ≤ primaryPart O M {p} ∧
        ∃ a, index O (primaryPart O M {p}) = p ^ a := by
    intro M hM hOM p hpS
    have hp := hSprime p hpS
    have hn := (index_sq_dvd hO b hz hz0 hM.1 hOM).1
    have hOp : IsOrder (primaryPart O M {p}) :=
      isOrder_of_le_of_le hO hM.1 (le_primaryPart hOM _) (primaryPart_le _)
    refine ⟨⟨hOp, ?_⟩, le_primaryPart hOM _, _, index_primaryPart_single hOM hn hp⟩
    intro O'' hO'' hle hdvd
    have hOO'' : O ≤ O'' := (le_primaryPart hOM _).trans hle
    have hn'' := (index_sq_dvd hO b hz hz0 hO'' hOO'').1
    set Op := primaryPart O M {p}
    set N := primaryPart O O'' {p}
    have hOpN : Op ≤ N := fun x hx => ⟨hle hx, hx.2⟩
    have hNord : IsOrder N := isOrder_of_le_of_le hO hO'' (le_primaryPart hOO'' _)
      (primaryPart_le _)
    have hNidx := index_primaryPart_single hOO'' hn'' hp
    have hOpidx := index_primaryPart_single hOM hn hp
    have hmul := index_mul_index (le_primaryPart hOM {p}) hle
    have hj0 : index Op O'' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hn'' hmul.symm
    have hNne : N ≠ Op := by
      intro hEq
      have h1 : index O N = index O Op := by rw [hEq]
      rw [hNidx, hOpidx, ← hmul, hOpidx] at h1
      have h2 := Nat.pow_right_injective hp.two_le h1
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hj0, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same] at h2
      have h3 := hp.factorization_pos_of_dvd hj0 hdvd
      omega
    set S' := (index O M).primeFactors.erase p
    set Q := primaryPart O M S'
    have hS' : S' ⊆ (index O M).primeFactors := Finset.erase_subset _ _
    have hQidx := ((orders_local hOM hn).1 S' hS').2.2.1
    have hQord : IsOrder Q := isOrder_of_le_of_le hO hM.1 (le_primaryPart hOM _)
      (primaryPart_le _)
    have hcop : Nat.Coprime (index O N) (index O Q) := by
      rw [hNidx, hQidx]
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      exact (Nat.coprime_primes hp hq').2 (Finset.ne_of_mem_erase hq).symm
    obtain ⟨R, hR⟩ := sum_orders (le_primaryPart hOO'' {p}) (le_primaryPart hOM S') hcop
    have hNR : N ≤ R := fun x hx => by
      have : x ∈ R.toAddSubgroup := hR ▸ AddSubgroup.mem_sup_left hx
      exact this
    have hQR : Q ≤ R := fun x hx => by
      have : x ∈ R.toAddSubgroup := hR ▸ AddSubgroup.mem_sup_right hx
      exact this
    have hRord : IsOrder R := isOrder_of_toAddSubgroup_eq_sup hO hNord hQord
      ((le_primaryPart hOO'' _).trans hNR) hR
    have hMR : M ≤ R := by
      have hT : ∀ q ∈ insert p (index O M).primeFactors, q.Prime := by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hp
        · exact Nat.prime_of_mem_primeFactors hq
      refine (eq_sup_primaryPart hOM hn hT (Finset.subset_insert _ _)).le.trans ?_
      refine sup_le ((le_primaryPart hOO'' _).trans hNR) (iSup₂_le fun q hq => ?_)
      by_cases hqp : q = p
      · subst hqp; exact hOpN.trans hNR
      · have hqS' : q ∈ S' := Finset.mem_erase.2 ⟨hqp, (Finset.mem_insert.1 hq).resolve_left hqp⟩
        refine le_trans ?_ hQR
        have hQsup : Q = O ⊔ ⨆ r ∈ S', primaryPart O M {r} :=
          primaryPart_eq_sup hOM fun r hr => Nat.prime_of_mem_primeFactors (hS' hr)
        rw [hQsup]
        exact le_sup_of_le_right (le_iSup₂_of_le q hqS' le_rfl)
    have hRM : R = M := hM.2 R hRord hMR
    have hNOp : N ≤ Op := le_primaryPart_of_index_eq_pow (hNR.trans hRM.le) hNidx
    exact hNne (le_antisymm hNOp hOpN)
  -- backward direction
  let ext : (S → Subring A) → ℕ → Subring A := fun t p => if hp : p ∈ S then t ⟨p, hp⟩ else O
  have hext : ∀ (t : S → Subring A) (p : ℕ) (hp : p ∈ S), ext t p = t ⟨p, hp⟩ :=
    fun t p hp => dif_pos hp
  have hsup : ∀ t : S → Subring A, (⨆ p, t p) = ⨆ p ∈ S, ext t p := by
    intro t
    apply le_antisymm
    · exact iSup_le fun p => le_iSup₂_of_le p.1 p.2 (by rw [hext t p.1 p.2])
    · exact iSup₂_le fun p hp => le_iSup_of_le ⟨p, hp⟩ (by rw [hext t p hp])
  have bwd : ∀ t : S → Subring A, (∀ p : S, IsPMaximal (p : ℕ) (t p) ∧ O ≤ t p ∧
      ∃ a : ℕ, index O (t p) = (p : ℕ) ^ a) →
      IsMaximalOrder (O ⊔ ⨆ p ∈ S, ext t p) ∧ O ≤ O ⊔ ⨆ p ∈ S, ext t p ∧
        ∀ p : S, primaryPart O (O ⊔ ⨆ p ∈ S, ext t p) {(p : ℕ)} = t p := by
    intro t ht
    have ht' : ∀ p ∈ S, IsPMaximal p (ext t p) ∧ O ≤ ext t p ∧
        ∃ a : ℕ, index O (ext t p) = p ^ a := fun p hp => by
      rw [hext t p hp]; exact ht ⟨p, hp⟩
    -- the sum is an order, killed by a power of `∏ S`
    have claim : ∀ T ⊆ S, IsOrder (O ⊔ ⨆ p ∈ T, ext t p) ∧
        ∀ x ∈ O ⊔ ⨆ p ∈ T, ext t p, ∃ k : ℕ, (∏ p ∈ T, p) ^ k • x ∈ O := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, iSup_false, iSup_bot, sup_bot_eq]
        exact ⟨hO, fun x hx => ⟨0, by simpa using hx⟩⟩
      | @insert p T hpT ih =>
        intro hTS
        have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
        have hp := hSprime p hpS
        obtain ⟨hRT, hkill⟩ := ih ((Finset.subset_insert p T).trans hTS)
        set RT := O ⊔ ⨆ q ∈ T, ext t q
        obtain ⟨htpmax, hOtp, a, hta⟩ := ht' p hpS
        have hORT : O ≤ RT := le_sup_left
        have hnT := (index_sq_dvd hO b hz hz0 hRT hORT).1
        have hcopp : Nat.Coprime (index O RT) p := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
          intro hdvd
          have hpart : primaryPart O RT {p} = O := by
            apply le_antisymm
            · rintro x ⟨hx, l, hl⟩
              obtain ⟨k, hk⟩ := hkill x hx
              rw [Finset.prod_singleton] at hl
              refine mem_of_coprime_nsmul_mem (Nat.Coprime.pow l k ?_) hl hk
              refine Nat.Coprime.prod_right fun q hq => ?_
              have hq' := hSprime q (hTS (Finset.mem_insert_of_mem hq))
              exact (Nat.coprime_primes hp hq').2 (fun h => hpT (h ▸ hq))
            · exact le_primaryPart hORT _
          have h1 := index_primaryPart_single hORT hnT hp
          rw [hpart, index_self] at h1
          have h2 := hp.factorization_pos_of_dvd hnT hdvd
          have h3 : 1 < p ^ (index O RT).factorization p :=
            Nat.one_lt_pow h2.ne' hp.one_lt
          omega
        have hcop : Nat.Coprime (index O RT) (index O (ext t p)) := by
          rw [hta]; exact Nat.Coprime.pow_right a hcopp
        obtain ⟨R', hR'⟩ := sum_orders hORT hOtp hcop
        have hRTR' : RT ≤ R' := fun x hx => by
          have : x ∈ R'.toAddSubgroup := hR' ▸ AddSubgroup.mem_sup_left hx
          exact this
        have htpR' : ext t p ≤ R' := fun x hx => by
          have : x ∈ R'.toAddSubgroup := hR' ▸ AddSubgroup.mem_sup_right hx
          exact this
        have heq : O ⊔ ⨆ q ∈ insert p T, ext t q = R' := by
          rw [Finset.iSup_insert]
          apply le_antisymm
          · exact sup_le (hORT.trans hRTR') (sup_le htpR' ((le_sup_right : _ ≤ RT).trans hRTR'))
          · intro x hx
            have hx' : x ∈ RT.toAddSubgroup ⊔ (ext t p).toAddSubgroup := hR' ▸ hx
            obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hx'
            refine Subring.add_mem _ ?_ ?_
            · exact (sup_le_sup_left (le_sup_right : (⨆ q ∈ T, ext t q) ≤ _) O) hy
            · exact (le_sup_of_le_right le_sup_left : ext t p ≤ O ⊔ (ext t p ⊔ _)) hw
        rw [heq]
        refine ⟨isOrder_of_toAddSubgroup_eq_sup hO hRT htpmax.1 (hORT.trans hRTR') hR', ?_⟩
        intro x hx
        have hx' : x ∈ RT.toAddSubgroup ⊔ (ext t p).toAddSubgroup := hR' ▸ hx
        obtain ⟨y, hy, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hx'
        obtain ⟨k, hk⟩ := hkill y hy
        have hw' : p ^ a • w ∈ O := hta ▸ index_nsmul_mem O (ext t p) hw
        refine ⟨k + a, ?_⟩
        rw [Finset.prod_insert hpT, smul_add]
        refine O.add_mem ?_ ?_
        · have e1 : (p * ∏ q ∈ T, q) ^ (k + a) =
              (p ^ (k + a) * (∏ q ∈ T, q) ^ a) * (∏ q ∈ T, q) ^ k := by ring
          rw [e1, mul_smul]
          exact O.toAddSubgroup.nsmul_mem hk _
        · have e1 : (p * ∏ q ∈ T, q) ^ (k + a) =
              (p ^ k * (∏ q ∈ T, q) ^ (k + a)) * p ^ a := by ring
          rw [e1, mul_smul]
          exact O.toAddSubgroup.nsmul_mem hw' _
    obtain ⟨hMord, -⟩ := claim S subset_rfl
    set Mt := O ⊔ ⨆ p ∈ S, ext t p
    have htMt : ∀ p (hp : p ∈ S), ext t p ≤ Mt := fun p hp =>
      le_sup_of_le_right (le_iSup₂_of_le p hp le_rfl)
    have parts : ∀ M' : Subring A, IsOrder M' → Mt ≤ M' → ∀ p ∈ S,
        primaryPart O M' {p} = ext t p := by
      intro M' hM' hle p hp
      obtain ⟨hpm, hOt, a, hta⟩ := ht' p hp
      exact primaryPart_eq_of_isPMaximal hO b hz hz0 hM' (hSprime p hp) hpm hOt hta
        ((htMt p hp).trans hle)
    have hmax : ∀ M' : Subring A, IsOrder M' → Mt ≤ M' → M' = Mt := by
      intro M' hM' hle
      have hOM' : O ≤ M' := le_sup_left.trans hle
      have hn' := (index_sq_dvd hO b hz hz0 hM' hOM').1
      refine (eq_sup_primaryPart hOM' hn' hSprime
        (primeFactors_index_subset hO b hz hz0 hM' hOM')).trans ?_
      congr 1
      exact iSup_congr fun p => iSup_congr fun hp => parts M' hM' hle p hp
    refine ⟨⟨hMord, hmax⟩, le_sup_left, fun p => ?_⟩
    rw [parts Mt hMord le_rfl p p.2, hext t p p.2]
  refine ⟨{ toFun := fun M => ⟨fun p => primaryPart O M.1 {(p : ℕ)},
              fun p => fwd M.1 M.2.1 M.2.2 p p.2⟩
            invFun := fun t => ⟨O ⊔ ⨆ p, t.1 p, by
              rw [hsup t.1]; exact ⟨(bwd t.1 t.2).1, (bwd t.1 t.2).2.1⟩⟩
            left_inv := ?_
            right_inv := ?_ }, fun M p => rfl, fun t => rfl⟩
  · intro M
    apply Subtype.ext
    change O ⊔ ⨆ p : S, primaryPart O M.1 {(p : ℕ)} = M.1
    have hn := (index_sq_dvd hO b hz hz0 M.2.1.1 M.2.2).1
    refine Eq.trans ?_ (eq_sup_primaryPart M.2.2 hn hSprime
      (primeFactors_index_subset hO b hz hz0 M.2.1.1 M.2.2)).symm
    congr 1
    apply le_antisymm
    · exact iSup_le fun p => le_iSup₂_of_le p.1 p.2 le_rfl
    · exact iSup₂_le fun p hp => le_iSup_of_le ⟨p, hp⟩ le_rfl
  · intro t
    apply Subtype.ext
    funext p
    change primaryPart O (O ⊔ ⨆ p, t.1 p) {(p : ℕ)} = t.1 p
    rw [hsup t.1]
    exact (bwd t.1 t.2).2.2 p

end CliffAuto.Orders
