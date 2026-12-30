import Mathlib

namespace V22_LB3_BP2_S1S2

/-! LB-3 (Lean bench): BP2 S1 and S2 (proof/BP2/PROOFS.md) in general.
S1: for every a, 2 * φ(a) is a totient value (witness 2a for a even, 4a for a odd).
S2: φ(m) ≡ 2 (mod 4) iff m = 4 or m = p^k or m = 2 p^k with p prime, p ≡ 3 (mod 4), k ≥ 1.
Not for circulation: J.S. decides. -/

namespace LB3

/-- BP2 S1 (all a, including a = 0). -/
theorem BP2_S1 (a : ℕ) : ∃ m, Nat.totient m = 2 * Nat.totient a := by
  rcases Nat.even_or_odd a with h | h
  · exact ⟨2 * a, Nat.totient_mul_of_dvd (even_iff_two_dvd.mp h)⟩
  · refine ⟨4 * a, ?_⟩
    have hc : Nat.Coprime 4 a := by
      have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h)
      simpa using this
    rw [Nat.totient_mul hc]
    have : Nat.totient 4 = 2 := by decide
    rw [this]

/-- explicit witness form of S1 -/
theorem BP2_S1_witness (a : ℕ) :
    (Even a → Nat.totient (2 * a) = 2 * Nat.totient a) ∧
    (Odd a → Nat.totient (4 * a) = 2 * Nat.totient a) := by
  refine ⟨fun h => Nat.totient_mul_of_dvd (even_iff_two_dvd.mp h), fun h => ?_⟩
  have hc : Nat.Coprime 4 a := by
    simpa using Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h)
  rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide]

lemma four_dvd_tot_of_dvd {d m : ℕ} (hd : d ∣ m) (h4 : 4 ∣ d.totient) : 4 ∣ m.totient :=
  h4.trans (Nat.totient_dvd_of_dvd hd)

lemma odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two h2)

/-- BP2 S2, forward direction (the lemma of S2). -/
theorem BP2_S2 (m : ℕ) (hm : m.totient % 4 = 2) :
    m = 4 ∨ ∃ p k, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧ (m = p ^ k ∨ m = 2 * p ^ k) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h4 : ¬ 4 ∣ m.totient := by omega
  -- (i) 8 ∤ m
  have h8 : ¬ 8 ∣ m := fun h => h4 (four_dvd_tot_of_dvd h (by decide))
  -- (ii) an odd prime factor is 3 mod 4
  have hp3 : ∀ p, p.Prime → p ≠ 2 → p ∣ m → p % 4 = 3 := by
    intro p hp h2 hpm
    have ho := odd_of_prime_ne_two hp h2
    by_contra hne
    apply h4 (four_dvd_tot_of_dvd hpm ?_)
    rw [Nat.totient_prime hp]; omega
  -- (iii) 4 ∤ m when an odd prime divides m
  have h4p : ∀ p, p.Prime → p ≠ 2 → p ∣ m → ¬ 4 ∣ m := by
    intro p hp h2 hpm h4m
    have ho := odd_of_prime_ne_two hp h2
    have hc : Nat.Coprime 4 p := by
      have := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2))
      simpa using this
    apply h4 (four_dvd_tot_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h4m hpm) ?_)
    rw [Nat.totient_mul hc, Nat.totient_prime hp, show Nat.totient 4 = 2 by decide]
    exact ⟨(p - 1) / 2, by omega⟩
  -- (iv) at most one odd prime
  have huniq : ∀ p q, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ∣ m → q ∣ m → p = q := by
    intro p q hp hq hp2 hq2 hpm hqm
    by_contra hne
    have hop := odd_of_prime_ne_two hp hp2
    have hoq := odd_of_prime_ne_two hq hq2
    have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    apply h4 (four_dvd_tot_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hpm hqm) ?_)
    rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
    obtain ⟨a, ha⟩ : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨b, hb⟩ : 2 ∣ q - 1 := ⟨(q - 1) / 2, by omega⟩
    rw [ha, hb]; exact ⟨a * b, by ring⟩
  by_cases hex : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ m
  · obtain ⟨p, hp, hp2, hpm⟩ := hex
    right
    have h3 := hp3 p hp hp2 hpm
    have hn4 := h4p p hp hp2 hpm
    -- odd part
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨m', rfl⟩ : 2 ∣ m := even_iff_two_dvd.mp he
      have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm0
      have hodd : ¬ 2 ∣ m' := fun h => hn4 (by obtain ⟨c, rfl⟩ := h; exact ⟨c, by ring⟩)
      have hpm' : p ∣ m' :=
        ((Nat.Prime.dvd_mul hp).mp hpm).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      have key := Nat.eq_prime_pow_of_unique_prime_dvd hm'0 (p := p) (fun {d} hd hdm => by
        have hd2 : d ≠ 2 := by rintro rfl; exact hodd hdm
        exact huniq d p hd hp hd2 hp2 (dvd_mul_of_dvd_right hdm 2) hpm)
      refine ⟨p, m'.primeFactorsList.length, hp, h3, ?_, Or.inr (by rw [← key])⟩
      by_contra hk
      have : m'.primeFactorsList.length = 0 := by omega
      rw [this, pow_zero] at key
      rw [key] at hpm'
      exact hp.one_lt.ne' (Nat.dvd_one.mp hpm')
    · have hodd : ¬ 2 ∣ m := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho
      have key := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := p) (fun {d} hd hdm => by
        have hd2 : d ≠ 2 := by rintro rfl; exact hodd hdm
        exact huniq d p hd hp hd2 hp2 hdm hpm)
      refine ⟨p, m.primeFactorsList.length, hp, h3, ?_, Or.inl key⟩
      by_contra hk
      have : m.primeFactorsList.length = 0 := by omega
      rw [this, pow_zero] at key
      rw [key] at hpm
      exact hp.one_lt.ne' (Nat.dvd_one.mp hpm)
  · left
    push Not at hex
    have key := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := 2) (fun {d} hd hdm => by
      by_contra h; exact hex d hd h hdm)
    set e := m.primeFactorsList.length
    have he : e ≤ 2 := by
      by_contra h
      apply h8
      rw [key]
      exact (Nat.pow_dvd_pow 2 (by omega : 3 ≤ e))
    interval_cases e
    · rw [key] at hm; simp at hm
    · rw [key] at hm; simp at hm
    · simpa using key

/-- BP2 S2, converse: the listed m do have φ(m) ≡ 2 (mod 4). -/
theorem BP2_S2_converse (m : ℕ)
    (h : m = 4 ∨ ∃ p k, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧ (m = p ^ k ∨ m = 2 * p ^ k)) :
    m.totient % 4 = 2 := by
  rcases h with rfl | ⟨p, k, hp, h3, hk, rfl | rfl⟩
  · decide
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    have : p ^ j % 4 = 1 ∨ p ^ j % 4 = 3 := by
      have : p ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
      omega
    rw [Nat.mul_mod]; rcases this with h | h <;> rw [h] <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc : Nat.Coprime 2 (p ^ (j + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    rw [Nat.totient_mul hc, Nat.totient_two, one_mul, Nat.totient_prime_pow_succ hp]
    have : p ^ j % 4 = 1 ∨ p ^ j % 4 = 3 := by
      have : p ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
      omega
    rw [Nat.mul_mod]; rcases this with h | h <;> rw [h] <;> omega

/-- BP2 S2 iff form. -/
theorem BP2_S2_iff (m : ℕ) : m.totient % 4 = 2 ↔
    (m = 4 ∨ ∃ p k, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧ (m = p ^ k ∨ m = 2 * p ^ k)) :=
  ⟨BP2_S2 m, BP2_S2_converse m⟩

/-- BP2 S2 as stated in PROOFS.md: N ≡ 2 mod 4, N = φ x + φ y ⇒ one of φ x, φ y is 1 or
    p^(k-1)(p-1) with p ≡ 3 mod 4 prime, k ≥ 1. -/
theorem BP2_S2_sum (x y : ℕ) (hN : (x.totient + y.totient) % 4 = 2) :
    ∃ z ∈ ({x.totient, y.totient} : Finset ℕ), z = 1 ∨
      ∃ p k, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧ z = p ^ (k - 1) * (p - 1) := by
  have tot_form : ∀ m : ℕ, m.totient % 4 = 2 → ∃ p k, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ k ∧
      m.totient = p ^ (k - 1) * (p - 1) := by
    intro m hm
    rcases BP2_S2 m hm with rfl | ⟨p, k, hp, h3, hk, rfl | rfl⟩
    · exact ⟨3, 1, Nat.prime_three, rfl, le_rfl, by decide⟩
    · exact ⟨p, k, hp, h3, hk, by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.totient_prime_pow_succ hp]; simp⟩
    · refine ⟨p, k, hp, h3, hk, ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hc : Nat.Coprime 2 (p ^ (j + 1)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul, Nat.totient_prime_pow_succ hp]; simp
  have par : ∀ m : ℕ, m.totient % 2 = 1 → m.totient = 1 := by
    intro m hm
    by_cases h2 : 2 < m
    · exact absurd hm (by rw [Nat.even_iff.mp (Nat.totient_even h2)]; omega)
    · interval_cases m <;> simp_all
  by_cases hx : x.totient % 2 = 1
  · exact ⟨x.totient, by simp, Or.inl (par x hx)⟩
  by_cases hy : y.totient % 2 = 1
  · exact ⟨y.totient, by simp, Or.inl (par y hy)⟩
  by_cases hx4 : x.totient % 4 = 2
  · exact ⟨x.totient, by simp, Or.inr (tot_form x hx4)⟩
  · have hy4 : y.totient % 4 = 2 := by omega
    exact ⟨y.totient, by simp, Or.inr (tot_form y hy4)⟩

end LB3



end V22_LB3_BP2_S1S2
