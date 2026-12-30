import LB13S43.E2P0
import LB13S43.E2P1

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 2, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W2 : Univ (filt T2 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W2_3_1
  · exact Or.inr W2_3_2

theorem T2_prime : ∀ p ∈ T2, p.Prime := by
  simp only [T2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T2_range : ∀ p ∈ T2, 39992371 ≤ p ∧ p ≤ 39994667 := by decide +kernel

theorem W2_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T2, ∀ r ∈ R53, p % r ≠ n r % r := W2

/-- E1-19 R_53# chain, step 2: every even N with 39994667 < N < 79984742 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step2 (N : ℕ) (hN : Even N) (h1 : 39994667 < N) (h2 : N < 79984742) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T2, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T2_prime p hp, by have := T2_range p hp; omega⟩
  have := lemmaC_list R53 T2 R53prime hS W2 39992371 39994667 T2_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W2
#print axioms LB13.e19step2
