import LB14S53.E13P0
import LB14S53.E13P1
import LB14S53.E13P2
import LB14S53.E13P3
import LB14S53.E13P4

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 13, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W13_3_2_5_4_7_5 : Univ (filt T13 [(7, 5), (5, 4), (3, 2)]) (rsOf R53 [(7, 5), (5, 4), (3, 2)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W13_3_2_5_4_7_5_11_1
  · exact Or.inr W13_3_2_5_4_7_5_11_2
  · exact Or.inr W13_3_2_5_4_7_5_11_3
  · exact Or.inr W13_3_2_5_4_7_5_11_4
  · exact Or.inr W13_3_2_5_4_7_5_11_5
  · exact Or.inr W13_3_2_5_4_7_5_11_6
  · exact Or.inr W13_3_2_5_4_7_5_11_7
  · exact Or.inr W13_3_2_5_4_7_5_11_8
  · exact Or.inr W13_3_2_5_4_7_5_11_9
  · exact Or.inr W13_3_2_5_4_7_5_11_10

set_option maxHeartbeats 0 in
theorem W13_3_2_5_4 : Univ (filt T13 [(5, 4), (3, 2)]) (rsOf R53 [(5, 4), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W13_3_2_5_4_7_1
  · exact Or.inr W13_3_2_5_4_7_2
  · exact Or.inr W13_3_2_5_4_7_3
  · exact Or.inr W13_3_2_5_4_7_4
  · exact Or.inr W13_3_2_5_4_7_5
  · exact Or.inr W13_3_2_5_4_7_6

set_option maxHeartbeats 0 in
theorem W13_3_2 : Univ (filt T13 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W13_3_2_5_1
  · exact Or.inr W13_3_2_5_2
  · exact Or.inr W13_3_2_5_3
  · exact Or.inr W13_3_2_5_4

set_option maxHeartbeats 0 in
theorem W13 : Univ (filt T13 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W13_3_1
  · exact Or.inr W13_3_2

theorem T13_prime : ∀ p ∈ T13, p.Prime := by
  simp only [T13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T13_range : ∀ p ∈ T13, 74543452483 ≤ p ∧ p ≤ 75607675393 := by decide +kernel

theorem W13_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T13, ∀ r ∈ R53, p % r ≠ n r % r := W13

/-- E1-19 R_53# chain, step 13: every even N with 75607675393 < N < 149086904966 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step13 (N : ℕ) (hN : Even N) (h1 : 75607675393 < N) (h2 : N < 149086904966) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T13, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T13_prime p hp, by have := T13_range p hp; omega⟩
  have := lemmaC_list R53 T13 R53prime hS W13 74543452483 75607675393 T13_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W13
#print axioms LB13.e19step13
