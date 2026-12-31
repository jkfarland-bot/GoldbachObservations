import LB14S53.E9P0
import LB14S53.E9P1
import LB14S53.E9P2
import LB14S53.E9P3
import LB14S53.E9P4
import LB14S53.E9P5
import LB14S53.E9P6
import LB14S53.E9P7
import LB14S53.E9P8
import LB14S53.E9P9

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 9, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W9_3_1_5_1 : Univ (filt T9 [(5, 1), (3, 1)]) (rsOf R53 [(5, 1), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1_5_1_7_1
  · exact Or.inr W9_3_1_5_1_7_2
  · exact Or.inr W9_3_1_5_1_7_3
  · exact Or.inr W9_3_1_5_1_7_4
  · exact Or.inr W9_3_1_5_1_7_5
  · exact Or.inr W9_3_1_5_1_7_6

set_option maxHeartbeats 0 in
theorem W9_3_1_5_2 : Univ (filt T9 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1_5_2_7_1
  · exact Or.inr W9_3_1_5_2_7_2
  · exact Or.inr W9_3_1_5_2_7_3
  · exact Or.inr W9_3_1_5_2_7_4
  · exact Or.inr W9_3_1_5_2_7_5
  · exact Or.inr W9_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W9_3_1_5_3_7_4 : Univ (filt T9 [(7, 4), (5, 3), (3, 1)]) (rsOf R53 [(7, 4), (5, 3), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1_5_3_7_4_11_1
  · exact Or.inr W9_3_1_5_3_7_4_11_2
  · exact Or.inr W9_3_1_5_3_7_4_11_3
  · exact Or.inr W9_3_1_5_3_7_4_11_4
  · exact Or.inr W9_3_1_5_3_7_4_11_5
  · exact Or.inr W9_3_1_5_3_7_4_11_6
  · exact Or.inr W9_3_1_5_3_7_4_11_7
  · exact Or.inr W9_3_1_5_3_7_4_11_8
  · exact Or.inr W9_3_1_5_3_7_4_11_9
  · exact Or.inr W9_3_1_5_3_7_4_11_10

set_option maxHeartbeats 0 in
theorem W9_3_1_5_3 : Univ (filt T9 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1_5_3_7_1
  · exact Or.inr W9_3_1_5_3_7_2
  · exact Or.inr W9_3_1_5_3_7_3
  · exact Or.inr W9_3_1_5_3_7_4
  · exact Or.inr W9_3_1_5_3_7_5
  · exact Or.inr W9_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W9_3_1 : Univ (filt T9 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1_5_1
  · exact Or.inr W9_3_1_5_2
  · exact Or.inr W9_3_1_5_3
  · exact Or.inr W9_3_1_5_4

set_option maxHeartbeats 0 in
theorem W9_3_2_5_4 : Univ (filt T9 [(5, 4), (3, 2)]) (rsOf R53 [(5, 4), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_2_5_4_7_1
  · exact Or.inr W9_3_2_5_4_7_2
  · exact Or.inr W9_3_2_5_4_7_3
  · exact Or.inr W9_3_2_5_4_7_4
  · exact Or.inr W9_3_2_5_4_7_5
  · exact Or.inr W9_3_2_5_4_7_6

set_option maxHeartbeats 0 in
theorem W9_3_2 : Univ (filt T9 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_2_5_1
  · exact Or.inr W9_3_2_5_2
  · exact Or.inr W9_3_2_5_3
  · exact Or.inr W9_3_2_5_4

set_option maxHeartbeats 0 in
theorem W9 : Univ (filt T9 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W9_3_1
  · exact Or.inr W9_3_2

theorem T9_prime : ∀ p ∈ T9, p.Prime := by
  simp only [T9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T9_range : ∀ p ∈ T9, 5118678883 ≤ p ∧ p ≤ 5118682003 := by decide +kernel

theorem W9_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T9, ∀ r ∈ R53, p % r ≠ n r % r := W9

/-- E1-19 R_53# chain, step 9: every even N with 5118682003 < N < 10237357766 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step9 (N : ℕ) (hN : Even N) (h1 : 5118682003 < N) (h2 : N < 10237357766) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T9, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T9_prime p hp, by have := T9_range p hp; omega⟩
  have := lemmaC_list R53 T9 R53prime hS W9 5118678883 5118682003 T9_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W9
#print axioms LB13.e19step9
