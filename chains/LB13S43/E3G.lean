import LB13S43.E3P0
import LB13S43.E3P1
import LB13S43.E3P2

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 3, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W3_3_1 : Univ (filt T3 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W3_3_1_5_1
  · exact Or.inr W3_3_1_5_2
  · exact Or.inr W3_3_1_5_3
  · exact Or.inr W3_3_1_5_4

set_option maxHeartbeats 0 in
theorem W3 : Univ (filt T3 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W3_3_1
  · exact Or.inr W3_3_2

theorem T3_prime : ∀ p ∈ T3, p.Prime := by
  simp only [T3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T3_range : ∀ p ∈ T3, 79982351 ≤ p ∧ p ≤ 79984739 := by decide +kernel

theorem W3_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T3, ∀ r ∈ R53, p % r ≠ n r % r := W3

/-- E1-19 R_53# chain, step 3: every even N with 79984739 < N < 159964702 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step3 (N : ℕ) (hN : Even N) (h1 : 79984739 < N) (h2 : N < 159964702) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T3, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T3_prime p hp, by have := T3_range p hp; omega⟩
  have := lemmaC_list R53 T3 R53prime hS W3 79982351 79984739 T3_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W3
#print axioms LB13.e19step3
