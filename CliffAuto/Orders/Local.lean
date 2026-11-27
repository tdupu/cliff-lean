import CliffAuto.Orders.Basic

/-!
# Sums of orders and the local (primary) decomposition of over-orders

Manuscript: `cliff-revised.tex`, Section 3, lines 2494–2561:
`lem:sum-orders`, `lem:orders-local`, and the unlabelled Corollary after it.

Notation: `index O O'` is `[O' : O]` (`CliffAuto.Orders.index`). For a finite set `S` of primes,
`primaryPart O O' S` is the set of `x ∈ O'` with `(∏_{p ∈ S} p)^k x ∈ O` for some `k`; for
`S = {p}` this is the paper's `O_p` (the inverse image in `O'` of the `p`-Sylow subgroup of
`O'/O`), and in general it is the paper's `O_S`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-08.
The Lean statements are AI translations of the manuscript statements, with the divergences
recorded in the docstrings; the proofs were produced by the agent and are checked by Lean.
No human has reviewed this file yet. Responsibility for the mathematics remains with the
human authors of the manuscript.
-/

namespace CliffAuto.Orders

open Module

universe u

variable {A : Type u} [Ring A] [Algebra ℚ A]

/-- Bézout in a subring: if `a • x, b • x ∈ O` with `a, b` coprime, then `x ∈ O`. -/
theorem mem_of_coprime_nsmul_mem {O : Subring A} {a b : ℕ} (h : Nat.Coprime a b) {x : A}
    (ha : a • x ∈ O) (hb : b • x ∈ O) : x ∈ O := by
  have e : x = Nat.gcdA a b • (a • x) + Nat.gcdB a b • (b • x) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
      mul_comm (Nat.gcdA a b), mul_comm (Nat.gcdB a b), ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
    simp
  rw [e]
  exact O.add_mem (zsmul_mem ha _) (zsmul_mem hb _)

/-- `lem:sum-orders` (lines 2498–2511): if `O ⊆ O₁, O₂` with coprime indices `n₁, n₂`,
then the additive group `O₁ + O₂` is a ring (we exhibit the subring whose underlying additive
group is `O₁ + O₂`). -/
theorem sum_orders {O O₁ O₂ : Subring A} (h₁ : O ≤ O₁) (h₂ : O ≤ O₂)
    (hcop : Nat.Coprime (index O O₁) (index O O₂)) :
    ∃ R : Subring A, R.toAddSubgroup = O₁.toAddSubgroup ⊔ O₂.toAddSubgroup := by
  set n₁ := index O O₁
  set n₂ := index O O₂
  set S : AddSubgroup A := O₁.toAddSubgroup ⊔ O₂.toAddSubgroup
  have hS : ∀ z : A, n₁ • z ∈ O₂ → n₂ • z ∈ O₁ → z ∈ S := by
    intro z hz₁ hz₂
    have e : z = Nat.gcdA n₁ n₂ • (n₁ • z) + Nat.gcdB n₁ n₂ • (n₂ • z) := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
        mul_comm (Nat.gcdA n₁ n₂), mul_comm (Nat.gcdB n₁ n₂), ← Nat.gcd_eq_gcd_ab,
        hcop.gcd_eq_one]
      simp
    rw [e]
    exact S.add_mem (AddSubgroup.mem_sup_right (zsmul_mem (show n₁ • z ∈ O₂.toAddSubgroup
      from hz₁) _)) (AddSubgroup.mem_sup_left (zsmul_mem (show n₂ • z ∈ O₁.toAddSubgroup
      from hz₂) _))
  have h12 : ∀ a ∈ O₁, ∀ b ∈ O₂, a * b ∈ S := by
    intro a ha b hb
    refine hS _ ?_ ?_
    · rw [← smul_mul_assoc]; exact O₂.mul_mem (h₂ (index_nsmul_mem O O₁ ha)) hb
    · rw [← mul_smul_comm]; exact O₁.mul_mem ha (h₁ (index_nsmul_mem O O₂ hb))
  have h21 : ∀ a ∈ O₂, ∀ b ∈ O₁, a * b ∈ S := by
    intro a ha b hb
    refine hS _ ?_ ?_
    · rw [← mul_smul_comm]; exact O₂.mul_mem ha (h₂ (index_nsmul_mem O O₁ hb))
    · rw [← smul_mul_assoc]; exact O₁.mul_mem (h₁ (index_nsmul_mem O O₂ ha)) hb
  refine ⟨{ carrier := (S : Set A)
            mul_mem' := ?_
            one_mem' := AddSubgroup.mem_sup_left (show (1 : A) ∈ O₁.toAddSubgroup from O₁.one_mem)
            add_mem' := fun ha hb => S.add_mem ha hb
            zero_mem' := S.zero_mem
            neg_mem' := fun ha => S.neg_mem ha }, ?_⟩
  · intro x y hx hy
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := AddSubgroup.mem_sup.1 hy
    have e : (a₁ + a₂) * (b₁ + b₂) = a₁ * b₁ + a₁ * b₂ + (a₂ * b₁ + a₂ * b₂) := by
      noncomm_ring
    change _ ∈ S
    rw [e]
    refine S.add_mem (S.add_mem ?_ (h12 _ ha₁ _ hb₂)) (S.add_mem (h21 _ ha₂ _ hb₁) ?_)
    · exact AddSubgroup.mem_sup_left (show a₁ * b₁ ∈ O₁.toAddSubgroup from O₁.mul_mem ha₁ hb₁)
    · exact AddSubgroup.mem_sup_right (show a₂ * b₂ ∈ O₂.toAddSubgroup from O₂.mul_mem ha₂ hb₂)
  · ext x
    rfl

/-- The `S`-primary part `O_S = {x ∈ O' : (∏_{p ∈ S} p)^k x ∈ O for some k}` of `O'`
relative to `O`. For `S = {p}` it is the paper's `O_p` (line 2525). -/
def primaryPart (O O' : Subring A) (S : Finset ℕ) : Subring A where
  carrier := {x | x ∈ O' ∧ ∃ k : ℕ, (∏ p ∈ S, p) ^ k • x ∈ O}
  mul_mem' := by
    rintro x y ⟨hx, k, hk⟩ ⟨hy, l, hl⟩
    refine ⟨O'.mul_mem hx hy, k + l, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact O.mul_mem hk hl
  one_mem' := ⟨O'.one_mem, 0, by simpa using O.one_mem⟩
  add_mem' := by
    rintro x y ⟨hx, k, hk⟩ ⟨hy, l, hl⟩
    refine ⟨O'.add_mem hx hy, k + l, ?_⟩
    rw [smul_add, pow_add]
    refine O.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact O.toAddSubgroup.nsmul_mem hk _
    · rw [mul_smul]; exact O.toAddSubgroup.nsmul_mem hl _
  zero_mem' := ⟨O'.zero_mem, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, k, hk⟩
    exact ⟨O'.neg_mem hx, k, by rw [smul_neg]; exact O.neg_mem hk⟩

theorem mem_primaryPart {O O' : Subring A} {S : Finset ℕ} {x : A} :
    x ∈ primaryPart O O' S ↔ x ∈ O' ∧ ∃ k : ℕ, (∏ p ∈ S, p) ^ k • x ∈ O := Iff.rfl

section group

/-- Primary decomposition of a finite-index subgroup (the group-theoretic core of
`lem:orders-local`): if `[G : H] = m m'` with `m, m'` coprime, then
`K = {g : m g ∈ H}` is the unique subgroup containing `H` with `[K : H] = m`. -/
theorem relIndex_primary {G : Type*} [AddCommGroup G] (H : AddSubgroup G) {m m' : ℕ}
    (hn : H.index = m * m') (hcop : Nat.Coprime m m') (hm : 0 < m) (hm' : 0 < m') :
    ∃ K : AddSubgroup G, (∀ g, g ∈ K ↔ m • g ∈ H) ∧ H ≤ K ∧ H.relIndex K = m ∧
      ∀ K' : AddSubgroup G, H ≤ K' → H.relIndex K' = m → K' = K := by
  classical
  have : H.FiniteIndex := ⟨by rw [hn]; positivity⟩
  have : Finite (G ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  set Q := G ⧸ H
  let π : G →+ Q := QuotientAddGroup.mk' H
  have hQ : Nat.card Q = m * m' := hn
  let tor : ℕ → AddSubgroup Q := fun k =>
    { carrier := {q | k • q = 0}
      add_mem' := fun {a b} (ha : k • a = 0) (hb : k • b = 0) => by
        show k • (a + b) = 0
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := smul_zero k
      neg_mem' := fun {a} (ha : k • a = 0) => by
        show k • (-a) = 0
        rw [smul_neg, ha, neg_zero] }
  have mem_tor : ∀ k (q : Q), q ∈ tor k ↔ k • q = 0 := fun _ _ => Iff.rfl
  set T := tor m
  set T' := tor m'
  -- `T × T' ≅ Q`
  let φ : T × T' →+ Q := AddMonoidHom.coprod T.subtype T'.subtype
  have hφ : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      have hab' : a + b = 0 := hab
      have hb' : b = -a := eq_neg_of_add_eq_zero_right hab'
      subst hb'
      have ha' : m • a = 0 := ha
      have hb'' : m' • a = 0 := by rw [mem_tor, smul_neg, neg_eq_zero] at hb; exact hb
      have : a = 0 := by
        have e : a = Nat.gcdA m m' • (m • a) + Nat.gcdB m m' • (m' • a) := by
          rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
            mul_comm (Nat.gcdA m m'), mul_comm (Nat.gcdB m m'), ← Nat.gcd_eq_gcd_ab,
            hcop.gcd_eq_one]
          simp
        rw [e, ha', hb'', smul_zero, smul_zero, add_zero]
      subst this
      simp
    · intro q
      refine ⟨(⟨Nat.gcdB m m' • (m' • q), ?_⟩, ⟨Nat.gcdA m m' • (m • q), ?_⟩), ?_⟩
      · have h0 : (m * m') • q = 0 := by rw [← hQ]; exact card_nsmul_eq_zero'
        rw [mem_tor, smul_comm m (Nat.gcdB m m'), ← mul_smul, h0, smul_zero]
      · have h0 : (m * m') • q = 0 := by rw [← hQ]; exact card_nsmul_eq_zero'
        rw [mem_tor, smul_comm m' (Nat.gcdA m m'), ← mul_smul, mul_comm, h0, smul_zero]
      · change Nat.gcdB m m' • (m' • q) + Nat.gcdA m m' • (m • q) = q
        rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
          mul_comm (Nat.gcdB m m'), mul_comm (Nat.gcdA m m'), add_comm, ← Nat.gcd_eq_gcd_ab,
          hcop.gcd_eq_one]
        simp
  have hcard : Nat.card T * Nat.card T' = m * m' := by
    rw [← Nat.card_prod, ← hQ]
    exact Nat.card_congr (Equiv.ofBijective φ hφ)
  -- the order of `T` is prime to `m'`, and that of `T'` prime to `m`
  have hcopT : ∀ k k' : ℕ, Nat.Coprime k k' → Nat.Coprime (Nat.card (tor k)) k' := by
    intro k k' hkk
    rw [Nat.coprime_iff_gcd_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hdvd
    have := Fact.mk hp
    obtain ⟨⟨x, hx⟩, hxo⟩ := exists_prime_addOrderOf_dvd_card' p
      (dvd_trans hdvd (Nat.gcd_dvd_left _ _))
    have hpk : p ∣ k := by
      rw [← hxo, AddSubgroup.addOrderOf_mk]
      exact addOrderOf_dvd_of_nsmul_eq_zero hx
    exact hp.not_dvd_one (hkk.gcd_eq_one ▸
      Nat.dvd_gcd hpk (dvd_trans hdvd (Nat.gcd_dvd_right _ _)))
  have hT : Nat.Coprime (Nat.card T) m' := hcopT m m' hcop
  have hT' : Nat.Coprime (Nat.card T') m := hcopT m' m hcop.symm
  have hdT : Nat.card T ∣ m := hT.dvd_of_dvd_mul_right (Dvd.intro _ hcard)
  have hdT' : Nat.card T' ∣ m' := hT'.dvd_of_dvd_mul_left (Dvd.intro_left _ hcard)
  have hTcard : Nat.card T = m := by
    have h1 := Nat.le_of_dvd hm hdT
    have h2 := Nat.le_of_dvd hm' hdT'
    by_contra hne
    have hlt : Nat.card T < m := lt_of_le_of_ne h1 hne
    have : Nat.card T * Nat.card T' < m * m' :=
      Nat.mul_lt_mul_of_lt_of_le hlt h2 hm'
    omega
  have hsurj : π.range = ⊤ := AddMonoidHom.range_eq_top.2 (QuotientAddGroup.mk_surjective)
  have hrel : ∀ K' : AddSubgroup G, H.relIndex K' = Nat.card (K'.map π) := by
    intro K'
    have h := (AddSubgroup.relIndex_comap (⊥ : AddSubgroup Q) π K').trans
      (AddSubgroup.relIndex_bot_left _)
    rwa [AddMonoidHom.comap_bot, QuotientAddGroup.ker_mk'] at h
  have hkerH : π.ker = H := QuotientAddGroup.ker_mk' H
  refine ⟨T.comap π, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [AddSubgroup.mem_comap, mem_tor, ← map_nsmul]
    exact QuotientAddGroup.eq_zero_iff _
  · intro g hg
    rw [AddSubgroup.mem_comap, mem_tor, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (H.nsmul_mem hg m)
  · rw [hrel, AddSubgroup.map_comap_eq, hsurj, top_inf_eq, hTcard]
  · intro K' hK' hidx
    have hle : K'.map π ≤ T := by
      rintro q hq
      have h0 := congrArg Subtype.val
        (card_nsmul_eq_zero' (x := (⟨q, hq⟩ : K'.map π)))
      rw [← hrel, hidx] at h0
      exact h0
    have heq : K'.map π = T :=
      AddSubgroup.eq_of_le_of_card_ge hle (by rw [← hrel, hidx, hTcard])
    rw [← heq, AddSubgroup.comap_map_eq, hkerH, sup_eq_left.2 hK']
end group

section numbertheory

/-- `m_S = ∏_{p ∈ S} p^{v_p(n)}`, the `S`-part of `n`. -/
def sPart (n : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem sPart_mul_sPart_sdiff {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    sPart n S * sPart n (n.primeFactors \ S) = n := by
  classical
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  rw [sPart, sPart, mul_comm, Finset.prod_sdiff hS, h]

theorem coprime_sPart_sdiff {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    Nat.Coprime (sPart n S) (sPart n (n.primeFactors \ S)) := by
  classical
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp' := Nat.prime_of_mem_primeFactors (hS hp)
  have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1
  have hne : p ≠ q := fun h => (Finset.mem_sdiff.1 hq).2 (h ▸ hp)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq').2 hne)

theorem coprime_prod_pow_sPart_sdiff {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (k : ℕ) :
    Nat.Coprime ((∏ p ∈ S, p) ^ k) (sPart n (n.primeFactors \ S)) := by
  classical
  refine Nat.Coprime.pow_left k (Nat.Coprime.prod_left fun p hp =>
    Nat.Coprime.prod_right fun q hq => ?_)
  have hp' := Nat.prime_of_mem_primeFactors (hS hp)
  have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1
  have hne : p ≠ q := fun h => (Finset.mem_sdiff.1 hq).2 (h ▸ hp)
  exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp' hq').2 hne)

theorem sPart_dvd_prod_pow {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) :
    sPart n S ∣ (∏ p ∈ S, p) ^ n := by
  rw [sPart, ← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
    pow_dvd_pow p (Nat.factorization_lt p hn).le

theorem sPart_pos {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) : 0 < sPart n S :=
  Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _

end numbertheory

section localParts

variable {O O' : Subring A}

theorem index_eq_index_comap (O O' : Subring A) :
    index O O' = (O.toAddSubgroup.comap O'.subtype.toAddMonoidHom).index := by
  have hrange : (O'.subtype.toAddMonoidHom).range = O'.toAddSubgroup := by
    ext y; simp
  rw [index, AddSubgroup.index_comap, hrange]

theorem index_eq_relIndex_comap (O : Subring A) {R O' : Subring A} (hR : R ≤ O') :
    index O R = (O.toAddSubgroup.comap O'.subtype.toAddMonoidHom).relIndex
      (R.toAddSubgroup.comap O'.subtype.toAddMonoidHom) := by
  have hrange : (O'.subtype.toAddMonoidHom).range = O'.toAddSubgroup := by
    ext y; simp
  rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq, hrange,
    inf_eq_right.2 (show R.toAddSubgroup ≤ O'.toAddSubgroup from hR), index]

theorem primary_iff (hn : index O O' ≠ 0) {S : Finset ℕ} (hS : S ⊆ (index O O').primeFactors)
    {x : A} (hx : x ∈ O') :
    (∃ k : ℕ, (∏ p ∈ S, p) ^ k • x ∈ O) ↔ sPart (index O O') S • x ∈ O := by
  set n := index O O'
  constructor
  · rintro ⟨k, hk⟩
    refine mem_of_coprime_nsmul_mem (coprime_prod_pow_sPart_sdiff hS k) ?_ ?_
    · rw [smul_comm]; exact O.toAddSubgroup.nsmul_mem hk _
    · rw [← mul_smul, mul_comm, sPart_mul_sPart_sdiff hn hS]
      exact index_nsmul_mem O O' hx
  · intro h
    obtain ⟨c, hc⟩ := sPart_dvd_prod_pow hn S
    refine ⟨n, ?_⟩
    rw [hc, mul_comm, mul_smul]
    exact O.toAddSubgroup.nsmul_mem h _

theorem le_primaryPart (hle : O ≤ O') (S : Finset ℕ) : O ≤ primaryPart O O' S :=
  fun x hx => ⟨hle hx, 0, by simpa using hx⟩

theorem primaryPart_le (S : Finset ℕ) : primaryPart O O' S ≤ O' := fun _ hx => hx.1

/-- Bézout identity. -/
theorem eq_gcd_smul_add {a b : ℕ} (h : Nat.Coprime a b) (x : A) :
    x = Nat.gcdA a b • (a • x) + Nat.gcdB a b • (b • x) := by
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
    mul_comm (Nat.gcdA a b), mul_comm (Nat.gcdB a b), ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]
  simp

/-- `O_S` is generated by `O` and the `O_p`, `p ∈ S`. -/
theorem primaryPart_eq_sup (hle : O ≤ O') {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    primaryPart O O' S = O ⊔ ⨆ p ∈ S, primaryPart O O' {p} := by
  classical
  apply le_antisymm
  · induction S using Finset.induction_on with
    | empty =>
      intro x hx
      obtain ⟨-, k, hk⟩ := hx
      exact (le_sup_left : O ≤ O ⊔ _) (by simpa using hk)
    | @insert p S hpS ih =>
      have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hp : p.Prime := hS p (Finset.mem_insert_self p S)
      intro x hx
      obtain ⟨hxO', k, hk⟩ := hx
      rw [Finset.prod_insert hpS, mul_pow] at hk
      have hcop : Nat.Coprime (p ^ k) ((∏ q ∈ S, q) ^ k) := by
        refine Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun q hq => ?_)
        exact (Nat.coprime_primes hp (hS' q hq)).2 (fun h => hpS (h ▸ hq))
      rw [eq_gcd_smul_add hcop x]
      have h1 : p ^ k • x ∈ primaryPart O O' S := by
        refine ⟨O'.toAddSubgroup.nsmul_mem hxO' _, k, ?_⟩
        rw [smul_comm, ← mul_smul]; exact hk
      have h2 : (∏ q ∈ S, q) ^ k • x ∈ primaryPart O O' {p} := by
        refine ⟨O'.toAddSubgroup.nsmul_mem hxO' _, k, ?_⟩
        rw [Finset.prod_singleton, ← mul_smul]; exact hk
      refine Subring.add_mem _ (zsmul_mem ?_ _) (zsmul_mem ?_ _)
      · refine (sup_le_sup_left ?_ O) (ih hS' h1)
        exact iSup₂_mono' fun q hq => ⟨q, Finset.mem_insert_of_mem hq, le_rfl⟩
      · refine (le_sup_right : _ ≤ O ⊔ _) ?_
        exact (le_iSup₂_of_le p (Finset.mem_insert_self p S) le_rfl :
          primaryPart O O' {p} ≤ ⨆ q ∈ insert p S, primaryPart O O' {q}) h2
  · refine sup_le (le_primaryPart hle S) (iSup₂_le fun p hp => ?_)
    rintro x ⟨hx, k, hk⟩
    refine ⟨hx, k, ?_⟩
    rw [Finset.prod_singleton] at hk
    rw [← Finset.mul_prod_erase S (fun q => q) hp, mul_pow, mul_comm, mul_smul]
    exact O.toAddSubgroup.nsmul_mem hk _

/-- Pairwise intersections of the `O_p` are `O`. -/
theorem primaryPart_inf_primaryPart (hle : O ≤ O') {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : primaryPart O O' {p} ⊓ primaryPart O O' {q} = O := by
  apply le_antisymm
  · rintro x ⟨⟨-, k, hk⟩, ⟨-, l, hl⟩⟩
    rw [Finset.prod_singleton] at hk hl
    exact mem_of_coprime_nsmul_mem
      (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)) hk hl
  · exact le_inf (le_primaryPart hle _) (le_primaryPart hle _)

/-- `lem:orders-local` (lines 2513–2535), corrected.

Let `O ⊆ O'` be orders (in fact any subrings) with finite index `n = ∏ p_i^{a_i}`.
1. For every set `S` of primes dividing `n`, `O_S = primaryPart O O' S` is the unique
   subring `R` with `O ⊆ R ⊆ O'` and `[R : O] = ∏_{p ∈ S} p^{a_p}` (for `S = {p}` this is
   the paper's `O_p`; uniqueness is among intermediate subrings, a fortiori among
   intermediate orders).
2. For distinct primes `p ≠ q` dividing `n`, `O_p ∩ O_q = O`.
3. `O_S` is the ring generated by `O` and the `O_p`, `p ∈ S` (the paper's "algebra generated
   by the `O_{p_i}`, `i ∈ S`").

DIVERGENCE: the manuscript says "their intersection is `O`" for the family
`O_{p_1}, …, O_{p_m}`. That is false when `m = 1` and `n > 1` (then `O_{p_1} = O' ≠ O`; see
`primaryPart_primeFactors`); we prove the pairwise statement (2), which gives the
manuscript's claim whenever `m ≥ 2` (`iInf_primaryPart`). The general statement is proved
directly (by primary decomposition of `O'/O`) rather than via `lem:sum-orders`. -/
theorem orders_local (hle : O ≤ O') (hn : index O O' ≠ 0) :
    (∀ S ⊆ (index O O').primeFactors,
      O ≤ primaryPart O O' S ∧ primaryPart O O' S ≤ O' ∧
      index O (primaryPart O O' S) = ∏ p ∈ S, p ^ (index O O').factorization p ∧
      ∀ R : Subring A, O ≤ R → R ≤ O' →
        index O R = ∏ p ∈ S, p ^ (index O O').factorization p → R = primaryPart O O' S) ∧
    (∀ p ∈ (index O O').primeFactors, ∀ q ∈ (index O O').primeFactors, p ≠ q →
      primaryPart O O' {p} ⊓ primaryPart O O' {q} = O) ∧
    (∀ S ⊆ (index O O').primeFactors,
      primaryPart O O' S = O ⊔ ⨆ p ∈ S, primaryPart O O' {p}) := by
  refine ⟨fun S hS => ?_, fun p hp q hq hpq => primaryPart_inf_primaryPart hle
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq,
    fun S hS => primaryPart_eq_sup hle fun p hp => Nat.prime_of_mem_primeFactors (hS hp)⟩
  have hHn : (O.toAddSubgroup.comap O'.subtype.toAddMonoidHom).index =
      sPart (index O O') S * sPart (index O O') ((index O O').primeFactors \ S) := by
    rw [sPart_mul_sPart_sdiff hn hS, index_eq_index_comap]
  obtain ⟨K, hK, -, hKidx, hKuniq⟩ := relIndex_primary _ hHn (coprime_sPart_sdiff hS)
    (sPart_pos hS) (sPart_pos Finset.sdiff_subset)
  have hPK : (primaryPart O O' S).toAddSubgroup.comap O'.subtype.toAddMonoidHom = K := by
    ext g
    rw [hK]
    change (g : A) ∈ primaryPart O O' S ↔ (sPart (index O O') S • g : O').1 ∈ O
    rw [mem_primaryPart]
    exact ⟨fun h => (primary_iff hn hS g.2).1 h.2, fun h => ⟨g.2, (primary_iff hn hS g.2).2 h⟩⟩
  refine ⟨le_primaryPart hle S, primaryPart_le S, ?_, ?_⟩
  · rw [index_eq_relIndex_comap O (primaryPart_le S), hPK, hKidx, sPart]
  · intro R hOR hRO' hRidx
    have hcomap : R.toAddSubgroup.comap O'.subtype.toAddMonoidHom = K := by
      refine hKuniq _ (fun g hg => hOR hg) ?_
      rw [← index_eq_relIndex_comap O hRO', hRidx, sPart]
    apply le_antisymm
    · intro x hx
      have : (⟨x, hRO' hx⟩ : O') ∈
          (primaryPart O O' S).toAddSubgroup.comap O'.subtype.toAddMonoidHom := by
        rw [hPK, ← hcomap]; exact hx
      exact this
    · intro x hx
      have : (⟨x, hx.1⟩ : O') ∈ R.toAddSubgroup.comap O'.subtype.toAddMonoidHom := by
        rw [hcomap, ← hPK]; exact hx
      exact this

/-- The manuscript's "their intersection is `O`" holds when at least two primes divide the
index. -/
theorem iInf_primaryPart (hle : O ≤ O') (h2 : 1 < (index O O').primeFactors.card) :
    (⨅ p ∈ (index O O').primeFactors, primaryPart O O' {p}) = O := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
  apply le_antisymm
  · refine le_trans (le_inf (iInf₂_le p hp) (iInf₂_le q hq)) ?_
    exact (primaryPart_inf_primaryPart hle (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq).le
  · exact le_iInf₂ fun p _ => le_primaryPart hle {p}

/-- For `S` = all primes dividing the index, `O_S = O'`. In particular if the index is a
power `p^a > 1` of a single prime, the family `(O_p)` is `{O'}` and its intersection is
`O' ≠ O`, which is why the manuscript's intersection claim needs at least two primes. -/
theorem primaryPart_primeFactors (hle : O ≤ O') (hn : index O O' ≠ 0) :
    primaryPart O O' (index O O').primeFactors = O' := by
  have h := ((orders_local hle hn).1 _ subset_rfl).2.2.2 O' hle le_rfl
  refine (h ?_).symm
  have := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this.symm

end localParts

end CliffAuto.Orders
