import Mathlib

namespace V22_LB9_SKB8


/-! SK-B8 request (lean/REQUESTS.md; skunk/SK-B NOTES s.33). LB-9, v22 run15h_1229. Not for circulation: J.S. decides. -/

namespace LB9SKB8

/-- for odd m: 3 ^ omega(m) <= m. -/
theorem three_pow_omega_le (m : ℕ) (hm : Odd m) : 3 ^ m.primeFactors.card ≤ m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  have h3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpd)
    have := hpp.two_le
    omega
  calc 3 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := Finset.pow_card_le_prod _ _ _ h3
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)

/-- SK-B8: for every odd square M (M > 1 not needed), Nat.sqrt M >= 3 ^ (M.primeFactors.card). -/
theorem SKB8 (M : ℕ) (hodd : Odd M) (hsq : IsSquare M) : 3 ^ M.primeFactors.card ≤ Nat.sqrt M := by
  obtain ⟨m, rfl⟩ := hsq
  have hmo : Odd m := (Nat.odd_mul.1 hodd).1
  rw [Nat.sqrt_eq, ← sq, Nat.primeFactors_pow m two_ne_zero]
  exact three_pow_omega_le m hmo

/-- equivalent form: prod over p | M of p ^ (a_p) >= 3 ^ omega(M), M = prod p ^ (2 a_p) odd. -/
theorem SKB8' (M : ℕ) (hodd : Odd M) (hsq : ∀ p, Even (M.factorization p)) :
    3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p ^ (M.factorization p / 2) := by
  have hM0 : M ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  set m := ∏ p ∈ M.primeFactors, p ^ (M.factorization p / 2) with hm
  have hmm : m ^ 2 = M := by
    rw [hm, ← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM0]
    rw [Finsupp.prod]
    apply Finset.prod_congr (Nat.support_factorization M).symm
    intro p _
    rw [← pow_mul]
    congr 1
    obtain ⟨k, hk⟩ := hsq p
    omega
  have hsq' : IsSquare M := ⟨m, by rw [← hmm, sq]⟩
  have := SKB8 M hodd hsq'
  have e : M.sqrt = m := by rw [← hmm, Nat.sqrt_eq']
  rwa [e] at this

end LB9SKB8



end V22_LB9_SKB8
