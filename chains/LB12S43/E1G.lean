import LB12S43.E1P0
import LB12S43.E1P1
import LB12S43.E1P2

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 1, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem W1_3_1_5_2 : Univ (filt T1 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W1_3_1_5_2_7_1
  · exact Or.inr W1_3_1_5_2_7_2
  · exact Or.inr W1_3_1_5_2_7_3
  · exact Or.inr W1_3_1_5_2_7_4
  · exact Or.inr W1_3_1_5_2_7_5
  · exact Or.inr W1_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W1_3_1 : Univ (filt T1 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W1_3_1_5_1
  · exact Or.inr W1_3_1_5_2
  · exact Or.inr W1_3_1_5_3
  · exact Or.inr W1_3_1_5_4

set_option maxHeartbeats 0 in
theorem W1 : Univ (filt T1 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W1_3_1
  · exact Or.inr W1_3_2

theorem T1_prime : ∀ p ∈ T1, p.Prime := by
  simp only [T1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T1_range : ∀ p ∈ T1, 19997339 ≤ p ∧ p ≤ 19999999 := by decide +kernel

theorem W1_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T1, ∀ r ∈ R53, p % r ≠ n r % r := W1

/-- E1-19 R_53# chain, step 1: every even N with 19999999 < N < 39994678 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step1 (N : ℕ) (hN : Even N) (h1 : 19999999 < N) (h2 : N < 39994678) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T1, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T1_prime p hp, by have := T1_range p hp; omega⟩
  have := lemmaC_list R53 T1 R53prime hS W1 19997339 19999999 T1_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB12

#print axioms LB12.W1
#print axioms LB12.e19step1
