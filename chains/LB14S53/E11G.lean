import LB14S53.E11P0
import LB14S53.E11P1
import LB14S53.E11P2
import LB14S53.E11P3
import LB14S53.E11P4
import LB14S53.E11P5
import LB14S53.E11P6
import LB14S53.E11P7
import LB14S53.E11P8
import LB14S53.E11P9
import LB14S53.E11P10

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 11, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W11_3_1_5_1 : Univ (filt T11 [(5, 1), (3, 1)]) (rsOf R53 [(5, 1), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_1_7_1
  · exact Or.inr W11_3_1_5_1_7_2
  · exact Or.inr W11_3_1_5_1_7_3
  · exact Or.inr W11_3_1_5_1_7_4
  · exact Or.inr W11_3_1_5_1_7_5
  · exact Or.inr W11_3_1_5_1_7_6

set_option maxHeartbeats 0 in
theorem W11_3_1_5_2 : Univ (filt T11 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_2_7_1
  · exact Or.inr W11_3_1_5_2_7_2
  · exact Or.inr W11_3_1_5_2_7_3
  · exact Or.inr W11_3_1_5_2_7_4
  · exact Or.inr W11_3_1_5_2_7_5
  · exact Or.inr W11_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W11_3_1_5_3_7_5 : Univ (filt T11 [(7, 5), (5, 3), (3, 1)]) (rsOf R53 [(7, 5), (5, 3), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_3_7_5_11_1
  · exact Or.inr W11_3_1_5_3_7_5_11_2
  · exact Or.inr W11_3_1_5_3_7_5_11_3
  · exact Or.inr W11_3_1_5_3_7_5_11_4
  · exact Or.inr W11_3_1_5_3_7_5_11_5
  · exact Or.inr W11_3_1_5_3_7_5_11_6
  · exact Or.inr W11_3_1_5_3_7_5_11_7
  · exact Or.inr W11_3_1_5_3_7_5_11_8
  · exact Or.inr W11_3_1_5_3_7_5_11_9
  · exact Or.inr W11_3_1_5_3_7_5_11_10

set_option maxHeartbeats 0 in
theorem W11_3_1_5_3 : Univ (filt T11 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_3_7_1
  · exact Or.inr W11_3_1_5_3_7_2
  · exact Or.inr W11_3_1_5_3_7_3
  · exact Or.inr W11_3_1_5_3_7_4
  · exact Or.inr W11_3_1_5_3_7_5
  · exact Or.inr W11_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W11_3_1_5_4_7_5 : Univ (filt T11 [(7, 5), (5, 4), (3, 1)]) (rsOf R53 [(7, 5), (5, 4), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_4_7_5_11_1
  · exact Or.inr W11_3_1_5_4_7_5_11_2
  · exact Or.inr W11_3_1_5_4_7_5_11_3
  · exact Or.inr W11_3_1_5_4_7_5_11_4
  · exact Or.inr W11_3_1_5_4_7_5_11_5
  · exact Or.inr W11_3_1_5_4_7_5_11_6
  · exact Or.inr W11_3_1_5_4_7_5_11_7
  · exact Or.inr W11_3_1_5_4_7_5_11_8
  · exact Or.inr W11_3_1_5_4_7_5_11_9
  · exact Or.inr W11_3_1_5_4_7_5_11_10

set_option maxHeartbeats 0 in
theorem W11_3_1_5_4 : Univ (filt T11 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_4_7_1
  · exact Or.inr W11_3_1_5_4_7_2
  · exact Or.inr W11_3_1_5_4_7_3
  · exact Or.inr W11_3_1_5_4_7_4
  · exact Or.inr W11_3_1_5_4_7_5
  · exact Or.inr W11_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W11_3_1 : Univ (filt T11 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1_5_1
  · exact Or.inr W11_3_1_5_2
  · exact Or.inr W11_3_1_5_3
  · exact Or.inr W11_3_1_5_4

set_option maxHeartbeats 0 in
theorem W11_3_2_5_4 : Univ (filt T11 [(5, 4), (3, 2)]) (rsOf R53 [(5, 4), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_2_5_4_7_1
  · exact Or.inr W11_3_2_5_4_7_2
  · exact Or.inr W11_3_2_5_4_7_3
  · exact Or.inr W11_3_2_5_4_7_4
  · exact Or.inr W11_3_2_5_4_7_5
  · exact Or.inr W11_3_2_5_4_7_6

set_option maxHeartbeats 0 in
theorem W11_3_2 : Univ (filt T11 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_2_5_1
  · exact Or.inr W11_3_2_5_2
  · exact Or.inr W11_3_2_5_3
  · exact Or.inr W11_3_2_5_4

set_option maxHeartbeats 0 in
theorem W11 : Univ (filt T11 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W11_3_1
  · exact Or.inr W11_3_2

theorem T11_prime : ∀ p ∈ T11, p.Prime := by
  simp only [T11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T11_range : ∀ p ∈ T11, 19280045773 ≤ p ∧ p ≤ 19765407329 := by decide +kernel

theorem W11_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T11, ∀ r ∈ R53, p % r ≠ n r % r := W11

/-- E1-19 R_53# chain, step 11: every even N with 19765407329 < N < 38560091546 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step11 (N : ℕ) (hN : Even N) (h1 : 19765407329 < N) (h2 : N < 38560091546) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T11, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T11_prime p hp, by have := T11_range p hp; omega⟩
  have := lemmaC_list R53 T11 R53prime hS W11 19280045773 19765407329 T11_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W11
#print axioms LB13.e19step11
