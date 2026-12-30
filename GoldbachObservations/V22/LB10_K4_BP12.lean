import Mathlib

namespace V22_LB10_K4_BP12


/-! E4-2 K4 under BP12's convention (proof/BP12/PROOFS.md S3), LB-10, v22 run15h_1229. Not for circulation: J.S. decides.
BP12 takes P = ALL primes < N (2 and N - 1 included); LAB.md and LB-9's E4_2.lean take P = odd primes in [3, N - 3].
Here: BP12's corrected statement, free set L'(N) u E(N), proved in Lean, plus the two counterexamples N = 8, 10. -/

namespace LB10K4

/-- BP12's P: all primes < N. -/
def Pa (N : ℕ) : Finset ℕ := (Finset.range N).filter Nat.Prime

/-- class count c_d(S; N) = #{s in S : s = N mod d} (same as LB9E42.c). -/
def c (d N : ℕ) (S : Finset ℕ) : ℕ := (S.filter (fun s => s % d = N % d)).card

/-- L'(N) = {p prime : 2p <= N, N - p prime} (inside Pa). -/
def La (N : ℕ) : Finset ℕ := (Pa N).filter (fun p => 2 * p ≤ N ∧ (N - p).Prime)

/-- E(N) = {N - 1 if prime} u {2 if N - 2 is a power of 2} (exponent bounded by N only for decidability; see E_pow2). -/
def E (N : ℕ) : Finset ℕ := (Pa N).filter (fun p => p = N - 1 ∨ (p = 2 ∧ ∃ j ∈ Finset.range N, N - 2 = 2 ^ j))

lemma mem_Pa {N s : ℕ} : s ∈ Pa N ↔ s < N ∧ s.Prime := by simp [Pa]

/-- the free elements: no odd d with 3 <= d, 2d < N divides N - p. -/
lemma free_of_mem (N : ℕ) (hN : N % 2 = 0) (p : ℕ) (hp : p ∈ La N ∪ E N) (d : ℕ) (hd : 3 ≤ d) (hdN : 2 * d < N)
    (hdo : d % 2 = 1) : ¬ d ∣ N - p := by
  intro hdv
  rcases Finset.mem_union.1 hp with h | h
  · simp only [La, Finset.mem_filter, mem_Pa] at h
    obtain ⟨⟨h1, _⟩, h2, h3⟩ := h
    rcases h3.eq_one_or_self_of_dvd d hdv with h' | h' <;> omega
  · simp only [E, Finset.mem_filter, mem_Pa] at h
    obtain ⟨⟨h1, _⟩, h2⟩ := h
    rcases h2 with h2 | ⟨rfl, j, -, hj⟩
    · have : N - p = 1 := by omega
      rw [this] at hdv
      have := Nat.le_of_dvd one_pos hdv
      omega
    · rw [hj] at hdv
      have hcop : Nat.Coprime d (2 ^ j) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_two_right).2 (Nat.odd_iff.2 hdo))
      have := Nat.Coprime.eq_one_of_dvd hcop hdv
      omega

/-- Corrected K4 (U), BP12 S3 item 1: for N even, N >= 8, S ⊆ Pa N:
c_d(S) = c_d(Pa) for every odd d, 3 <= d, 2d < N  iff  Pa \ S ⊆ L'(N) ∪ E(N). -/
theorem U_corr (N : ℕ) (hN : N % 2 = 0) (h8 : 8 ≤ N) (S : Finset ℕ) (hSP : S ⊆ Pa N) :
    (∀ d, 3 ≤ d → 2 * d < N → d % 2 = 1 → c d N S = c d N (Pa N)) ↔ Pa N \ S ⊆ La N ∪ E N := by
  constructor
  · intro hc s hs
    obtain ⟨hsP, hns⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨hs1, hs3⟩ := mem_Pa.1 hsP
    by_contra hnf
    -- produce an odd d, 3 <= d, 2d < N, d | N - s
    obtain ⟨d, hd3, hdN, hdodd, hdv⟩ : ∃ d, 3 ≤ d ∧ 2 * d < N ∧ d % 2 = 1 ∧ d ∣ N - s := by
      by_cases h2 : s = 2
      · subst h2
        obtain ⟨k, m, hmo, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := N - 2) (by omega)
        have hm1 : m ≠ 1 := by
          rintro rfl
          exact hnf (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hsP, Or.inr ⟨rfl, k, Finset.mem_range.2 (by have := Nat.lt_two_pow_self (n := k); simp at hkm; omega), by simpa using hkm⟩⟩))
        have hmo' := Nat.odd_iff.1 hmo
        have hk : k ≠ 0 := by
          rintro rfl
          simp at hkm
          omega
        have h2k : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hm0 : m ≠ 0 := by rintro rfl; omega
        refine ⟨m, by omega, ?_, hmo', ⟨2 ^ k, by rw [hkm, mul_comm]⟩⟩
        have : 2 * m ≤ 2 ^ k * m := Nat.mul_le_mul_right _ h2k
        omega
      · have hodd : s % 2 = 1 := Nat.odd_iff.1 (hs3.odd_of_ne_two h2)
        have hs3' : 3 ≤ s := by have := hs3.two_le; omega
        have hN1 : s ≠ N - 1 := fun h =>
          hnf (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hsP, Or.inl h⟩))
        have hnL : ¬ (2 * s ≤ N ∧ (N - s).Prime) := fun h =>
          hnf (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hsP, h⟩))
        by_cases hpr : (N - s).Prime
        · refine ⟨N - s, by have := hpr.two_le; omega, ?_, by omega, dvd_refl _⟩
          have : ¬ 2 * s ≤ N := fun h => hnL ⟨h, hpr⟩
          omega
        · set m := N - s with hm
          have hm1 : m ≠ 1 := by omega
          have hmp := Nat.minFac_prime hm1
          have hsq := Nat.minFac_sq_le_self (by omega) hpr
          have hmd := Nat.minFac_dvd m
          have hm2 : m.minFac ≠ 2 := by
            intro h2
            rw [h2] at hmd
            omega
          have hmodd : m.minFac % 2 = 1 := Nat.odd_iff.1 (hmp.odd_of_ne_two hm2)
          have hm3 : 3 ≤ m.minFac := by have := hmp.two_le; omega
          refine ⟨m.minFac, hm3, ?_, hmodd, hmd⟩
          have : 3 * m.minFac ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm3
          omega
    have hlt : c d N S < c d N (Pa N) := by
      unfold c
      apply Finset.card_lt_card
      refine ⟨Finset.monotone_filter_left _ hSP, fun hsub => ?_⟩
      have hmem : s ∈ (Pa N).filter (fun t => t % d = N % d) :=
        Finset.mem_filter.2 ⟨hsP, ((Nat.modEq_iff_dvd' hs1.le).2 hdv)⟩
      exact hns (Finset.mem_filter.1 (hsub hmem)).1
    have := hc d hd3 hdN hdodd
    omega
  · intro hL d hd hdN hdo
    unfold c
    congr 1
    apply Finset.Subset.antisymm (Finset.monotone_filter_left _ hSP)
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨?_, hs.2⟩
    by_contra hns
    have hf := hL (Finset.mem_sdiff.2 ⟨hs.1, hns⟩)
    have hs1 := (mem_Pa.1 hs.1).1
    exact free_of_mem N hN s hf d hd hdN hdo ((Nat.modEq_iff_dvd' hs1.le).1 hs.2)

/-- BP12 S3 item 2: for N even >= 8 and S ⊆ Pa N: S keeps every class count (odd d, 3 <= d, 2d < N) and has no
s, t in S with s + t = N (s = t allowed)  iff  Pa \ (L' ∪ E) ⊆ S and S is disjoint from L'(N);
i.e. S = LO' \ E' with E' ⊆ E(N), LO' = Pa \ L'(N). -/
theorem U_corr_sumfree (N : ℕ) (hN : N % 2 = 0) (h8 : 8 ≤ N) (S : Finset ℕ) (hSP : S ⊆ Pa N) :
    ((∀ d, 3 ≤ d → 2 * d < N → d % 2 = 1 → c d N S = c d N (Pa N)) ∧ (∀ s ∈ S, ∀ t ∈ S, s + t ≠ N)) ↔
      (Pa N \ (La N ∪ E N) ⊆ S ∧ Disjoint S (La N)) := by
  rw [U_corr N hN h8 S hSP]
  have key : Pa N \ S ⊆ La N ∪ E N ↔ Pa N \ (La N ∪ E N) ⊆ S := by
    constructor
    · intro h x hx
      obtain ⟨hxP, hxn⟩ := Finset.mem_sdiff.1 hx
      by_contra hxS
      exact hxn (h (Finset.mem_sdiff.2 ⟨hxP, hxS⟩))
    · intro h x hx
      obtain ⟨hxP, hxn⟩ := Finset.mem_sdiff.1 hx
      by_contra hxS
      exact hxn (h (Finset.mem_sdiff.2 ⟨hxP, hxS⟩))
  rw [key]
  constructor
  · rintro ⟨hsub, hr⟩
    refine ⟨hsub, Finset.disjoint_left.2 fun p hpS hpL => ?_⟩
    simp only [La, Finset.mem_filter, mem_Pa] at hpL
    obtain ⟨⟨hp1, hp⟩, h2p, hq⟩ := hpL
    by_cases heq : 2 * p = N
    · exact hr p hpS p hpS (by omega)
    · -- q = N - p is prime, 2q > N, so q is not in L', not in E, hence in S
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨(N - 2) / 2, by omega⟩ (by norm_num) (by omega) hq
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hqP : N - p ∈ Pa N := mem_Pa.2 ⟨by omega, hq⟩
      have hqS : N - p ∈ S := by
        apply hsub
        refine Finset.mem_sdiff.2 ⟨hqP, fun hu => ?_⟩
        rcases Finset.mem_union.1 hu with h | h
        · simp only [La, Finset.mem_filter] at h; omega
        · simp only [E, Finset.mem_filter] at h
          rcases h.2 with h | ⟨h, _⟩ <;> omega
      exact hr p hpS (N - p) hqS (by omega)
  · rintro ⟨hsub, hdis⟩
    refine ⟨hsub, fun s hs t ht hst => ?_⟩
    obtain ⟨hs1, hsp⟩ := mem_Pa.1 (hSP hs)
    obtain ⟨ht1, htp⟩ := mem_Pa.1 (hSP ht)
    rcases le_total (2 * s) N with h | h
    · have : s ∈ La N := Finset.mem_filter.2 ⟨hSP hs, h, by rw [show N - s = t by omega]; exact htp⟩
      exact Finset.disjoint_left.1 hdis hs this
    · have : t ∈ La N := Finset.mem_filter.2 ⟨hSP ht, by omega, by rw [show N - t = s by omega]; exact hsp⟩
      exact Finset.disjoint_left.1 hdis ht this

/-- E(N) is disjoint from L'(N) (N even >= 8). -/
theorem E_disj (N : ℕ) (hN : N % 2 = 0) (h8 : 8 ≤ N) : Disjoint (La N) (E N) := by
  refine Finset.disjoint_left.2 fun p hL hE => ?_
  simp only [La, E, Finset.mem_filter, mem_Pa] at hL hE
  obtain ⟨⟨_, _⟩, h2p, hq⟩ := hL
  rcases hE.2 with h | ⟨rfl, _⟩
  · omega
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) ⟨(N - 2) / 2, by omega⟩ (by norm_num) (by omega) hq

/-! BP12's counterexamples to the uncorrected form under BP12's convention (they are outside LB-9's P = primes in [3, N-3]). -/

/-- N = 8: S = {2,3,5} keeps c_3 but 7 = N - 1 is not in L'(8) = {3}. -/
theorem cex8 : c 3 8 {2, 3, 5} = c 3 8 (Pa 8) ∧ La 8 = {3} ∧ E 8 = {7} ∧ Pa 8 = {2, 3, 5, 7} := by decide

/-- N = 10: S = {3,5,7} keeps c_3 but 2 is not in L'(10) = {3,5}. -/
theorem cex10 : c 3 10 {3, 5, 7} = c 3 10 (Pa 10) ∧ La 10 = {3, 5} ∧ E 10 = {2} ∧ Pa 10 = {2, 3, 5, 7} := by decide

/-- the bound j < N in E is harmless: N - 2 = 2^j forces j < N. -/
theorem E_pow2 (N j : ℕ) (h : N - 2 = 2 ^ j) (h8 : 8 ≤ N) : j < N := by
  have := Nat.lt_two_pow_self (n := j); omega

end LB10K4



end V22_LB10_K4_BP12
