import LB14S53.E4P0
import LB14S53.E4P1
import LB14S53.E4P2
import LB14S53.E4P3
import LB14S53.E4P4
import LB14S53.E4P5

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 4, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W4_3_1_5_2_7_2 : Univ (filt T4 [(7, 2), (5, 2), (3, 1)]) (rsOf R53 [(7, 2), (5, 2), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_1_5_2_7_2_11_1
  · exact Or.inr W4_3_1_5_2_7_2_11_2
  · exact Or.inr W4_3_1_5_2_7_2_11_3
  · exact Or.inr W4_3_1_5_2_7_2_11_4
  · exact Or.inr W4_3_1_5_2_7_2_11_5
  · exact Or.inr W4_3_1_5_2_7_2_11_6
  · exact Or.inr W4_3_1_5_2_7_2_11_7
  · exact Or.inr W4_3_1_5_2_7_2_11_8
  · exact Or.inr W4_3_1_5_2_7_2_11_9
  · exact Or.inr W4_3_1_5_2_7_2_11_10

set_option maxHeartbeats 0 in
theorem W4_3_1_5_2 : Univ (filt T4 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_1_5_2_7_1
  · exact Or.inr W4_3_1_5_2_7_2
  · exact Or.inr W4_3_1_5_2_7_3
  · exact Or.inr W4_3_1_5_2_7_4
  · exact Or.inr W4_3_1_5_2_7_5
  · exact Or.inr W4_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W4_3_1 : Univ (filt T4 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_1_5_1
  · exact Or.inr W4_3_1_5_2
  · exact Or.inr W4_3_1_5_3
  · exact Or.inr W4_3_1_5_4

set_option maxHeartbeats 0 in
theorem W4_3_2_5_4 : Univ (filt T4 [(5, 4), (3, 2)]) (rsOf R53 [(5, 4), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_2_5_4_7_1
  · exact Or.inr W4_3_2_5_4_7_2
  · exact Or.inr W4_3_2_5_4_7_3
  · exact Or.inr W4_3_2_5_4_7_4
  · exact Or.inr W4_3_2_5_4_7_5
  · exact Or.inr W4_3_2_5_4_7_6

set_option maxHeartbeats 0 in
theorem W4_3_2 : Univ (filt T4 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_2_5_1
  · exact Or.inr W4_3_2_5_2
  · exact Or.inr W4_3_2_5_3
  · exact Or.inr W4_3_2_5_4

set_option maxHeartbeats 0 in
theorem W4 : Univ (filt T4 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W4_3_1
  · exact Or.inr W4_3_2

theorem T4_prime : ∀ p ∈ T4, p.Prime := by
  simp only [T4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T4_range : ∀ p ∈ T4, 159961511 ≤ p ∧ p ≤ 159964699 := by decide +kernel

theorem W4_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T4, ∀ r ∈ R53, p % r ≠ n r % r := W4

/-- E1-19 R_53# chain, step 4: every even N with 159964699 < N < 319923022 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step4 (N : ℕ) (hN : Even N) (h1 : 159964699 < N) (h2 : N < 319923022) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T4, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T4_prime p hp, by have := T4_range p hp; omega⟩
  have := lemmaC_list R53 T4 R53prime hS W4 159961511 159964699 T4_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W4
#print axioms LB13.e19step4
