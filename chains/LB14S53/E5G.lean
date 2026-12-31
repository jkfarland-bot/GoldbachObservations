import LB14S53.E5P0
import LB14S53.E5P1
import LB14S53.E5P2
import LB14S53.E5P3
import LB14S53.E5P4
import LB14S53.E5P5
import LB14S53.E5P6
import LB14S53.E5P7
import LB14S53.E5P8

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 5, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W5_3_1_5_2 : Univ (filt T5 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_1_5_2_7_1
  · exact Or.inr W5_3_1_5_2_7_2
  · exact Or.inr W5_3_1_5_2_7_3
  · exact Or.inr W5_3_1_5_2_7_4
  · exact Or.inr W5_3_1_5_2_7_5
  · exact Or.inr W5_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W5_3_1_5_3 : Univ (filt T5 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_1_5_3_7_1
  · exact Or.inr W5_3_1_5_3_7_2
  · exact Or.inr W5_3_1_5_3_7_3
  · exact Or.inr W5_3_1_5_3_7_4
  · exact Or.inr W5_3_1_5_3_7_5
  · exact Or.inr W5_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W5_3_1 : Univ (filt T5 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_1_5_1
  · exact Or.inr W5_3_1_5_2
  · exact Or.inr W5_3_1_5_3
  · exact Or.inr W5_3_1_5_4

set_option maxHeartbeats 0 in
theorem W5_3_2_5_1_7_1 : Univ (filt T5 [(7, 1), (5, 1), (3, 2)]) (rsOf R53 [(7, 1), (5, 1), (3, 2)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_2_5_1_7_1_11_1
  · exact Or.inr W5_3_2_5_1_7_1_11_2
  · exact Or.inr W5_3_2_5_1_7_1_11_3
  · exact Or.inr W5_3_2_5_1_7_1_11_4
  · exact Or.inr W5_3_2_5_1_7_1_11_5
  · exact Or.inr W5_3_2_5_1_7_1_11_6
  · exact Or.inr W5_3_2_5_1_7_1_11_7
  · exact Or.inr W5_3_2_5_1_7_1_11_8
  · exact Or.inr W5_3_2_5_1_7_1_11_9
  · exact Or.inr W5_3_2_5_1_7_1_11_10

set_option maxHeartbeats 0 in
theorem W5_3_2_5_1 : Univ (filt T5 [(5, 1), (3, 2)]) (rsOf R53 [(5, 1), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_2_5_1_7_1
  · exact Or.inr W5_3_2_5_1_7_2
  · exact Or.inr W5_3_2_5_1_7_3
  · exact Or.inr W5_3_2_5_1_7_4
  · exact Or.inr W5_3_2_5_1_7_5
  · exact Or.inr W5_3_2_5_1_7_6

set_option maxHeartbeats 0 in
theorem W5_3_2 : Univ (filt T5 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_2_5_1
  · exact Or.inr W5_3_2_5_2
  · exact Or.inr W5_3_2_5_3
  · exact Or.inr W5_3_2_5_4

set_option maxHeartbeats 0 in
theorem W5 : Univ (filt T5 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W5_3_1
  · exact Or.inr W5_3_2

theorem T5_prime : ∀ p ∈ T5, p.Prime := by
  simp only [T5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T5_range : ∀ p ∈ T5, 319920439 ≤ p ∧ p ≤ 319922989 := by decide +kernel

theorem W5_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T5, ∀ r ∈ R53, p % r ≠ n r % r := W5

/-- E1-19 R_53# chain, step 5: every even N with 319922989 < N < 639840878 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step5 (N : ℕ) (hN : Even N) (h1 : 319922989 < N) (h2 : N < 639840878) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T5, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T5_prime p hp, by have := T5_range p hp; omega⟩
  have := lemmaC_list R53 T5 R53prime hS W5 319920439 319922989 T5_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W5
#print axioms LB13.e19step5
