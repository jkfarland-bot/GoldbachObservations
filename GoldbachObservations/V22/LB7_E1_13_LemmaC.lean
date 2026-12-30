import Mathlib

namespace V22_LB7_E1_13_LemmaC


/-! E1-13 Lemma C (lanes/E1/E1-13/PROOFS.md s.1), general. LB-7, v22 run15h_1229. -/

namespace LB7E113

/-- S is universal for the moduli R: every residue vector n is avoided by some p in S. -/
def Universal (R S : Finset ℕ) : Prop := ∀ n : ℕ → ℕ, ∃ p ∈ S, ∀ r ∈ R, p % r ≠ n r % r

/-- Lemma C. R a finite set of primes (M = 2 * prod R, e.g. P# for R = odd primes <= P), S a nonempty finite set of
odd primes, universal for R. Every even N with max S < N < 2 min S has a prime p, N < 2p, p < N, gcd(N - p, M) = 1. -/
theorem lemmaC (R S : Finset ℕ) (hR : ∀ r ∈ R, r.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hne : S.Nonempty) (hU : Universal R S) (N : ℕ) (hN : Even N)
    (hlo : S.max' hne < N) (hhi : N < 2 * S.min' hne) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) (2 * ∏ r ∈ R, r) := by
  obtain ⟨p, hpS, hp⟩ := hU (fun r => N)
  have h1 := S.le_max' p hpS
  have h2 := S.min'_le p hpS
  have hpN : p < N := lt_of_le_of_lt h1 hlo
  refine ⟨p, (hS p hpS).1, by omega, hpN, ?_⟩
  apply Nat.Coprime.mul_right
  · have hodd : Odd (N - p) := Nat.Even.sub_odd hpN.le hN ((hS p hpS).1.odd_of_ne_two (hS p hpS).2)
    exact Nat.coprime_two_right.2 hodd
  · apply Nat.Coprime.prod_right
    intro r hr
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (hR r hr)).2
    intro hdv
    exact hp r hr ((Nat.modEq_iff_dvd' hpN.le).2 hdv)

/-- The reduction of PROOFS.md s.1: it suffices to test vectors with every n_r != 0 mod r,
provided every r in R is >= 2 and no element of S is divisible by any r in R (e.g. S primes > max R). -/
theorem universal_of_reduced (R S : Finset ℕ) (hR2 : ∀ r ∈ R, 2 ≤ r) (hSR : ∀ p ∈ S, ∀ r ∈ R, p % r ≠ 0)
    (h : ∀ n : ℕ → ℕ, (∀ r ∈ R, n r % r ≠ 0) → ∃ p ∈ S, ∀ r ∈ R, p % r ≠ n r % r) :
    Universal R S := by
  intro n
  obtain ⟨p, hpS, hp⟩ := h (fun r => if n r % r = 0 then 1 else n r) (by
    intro r hr
    by_cases h0 : n r % r = 0
    · simp only [h0, ite_true]
      rw [Nat.mod_eq_of_lt (by have := hR2 r hr; omega)]; omega
    · simp [h0])
  refine ⟨p, hpS, fun r hr => ?_⟩
  by_cases h0 : n r % r = 0
  · rw [h0]; exact hSR p hpS r hr
  · have := hp r hr; simp only [h0, ite_false] at this; exact this

/-- Lemma C with the reduced test (the form used by chain.c / verify.py). -/
theorem lemmaC_reduced (R S : Finset ℕ) (hR : ∀ r ∈ R, r.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hSR : ∀ p ∈ S, ∀ r ∈ R, p % r ≠ 0)
    (hne : S.Nonempty) (hU : ∀ n : ℕ → ℕ, (∀ r ∈ R, n r % r ≠ 0) → ∃ p ∈ S, ∀ r ∈ R, p % r ≠ n r % r)
    (N : ℕ) (hN : Even N) (hlo : S.max' hne < N) (hhi : N < 2 * S.min' hne) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) (2 * ∏ r ∈ R, r) :=
  lemmaC R S hR hS hne (universal_of_reduced R S (fun r hr => (hR r hr).two_le) hSR hU) N hN hlo hhi

end LB7E113



end V22_LB7_E1_13_LemmaC
