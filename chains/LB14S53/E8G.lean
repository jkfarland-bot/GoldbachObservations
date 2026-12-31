import LB14S53.E8P0
import LB14S53.E8P1
import LB14S53.E8P2
import LB14S53.E8P3
import LB14S53.E8P4

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 8, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W8_3_1_5_3 : Univ (filt T8 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_1_5_3_7_1
  · exact Or.inr W8_3_1_5_3_7_2
  · exact Or.inr W8_3_1_5_3_7_3
  · exact Or.inr W8_3_1_5_3_7_4
  · exact Or.inr W8_3_1_5_3_7_5
  · exact Or.inr W8_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W8_3_1_5_4_7_3 : Univ (filt T8 [(7, 3), (5, 4), (3, 1)]) (rsOf R53 [(7, 3), (5, 4), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_1_5_4_7_3_11_1
  · exact Or.inr W8_3_1_5_4_7_3_11_2
  · exact Or.inr W8_3_1_5_4_7_3_11_3
  · exact Or.inr W8_3_1_5_4_7_3_11_4
  · exact Or.inr W8_3_1_5_4_7_3_11_5
  · exact Or.inr W8_3_1_5_4_7_3_11_6
  · exact Or.inr W8_3_1_5_4_7_3_11_7
  · exact Or.inr W8_3_1_5_4_7_3_11_8
  · exact Or.inr W8_3_1_5_4_7_3_11_9
  · exact Or.inr W8_3_1_5_4_7_3_11_10

set_option maxHeartbeats 0 in
theorem W8_3_1_5_4 : Univ (filt T8 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_1_5_4_7_1
  · exact Or.inr W8_3_1_5_4_7_2
  · exact Or.inr W8_3_1_5_4_7_3
  · exact Or.inr W8_3_1_5_4_7_4
  · exact Or.inr W8_3_1_5_4_7_5
  · exact Or.inr W8_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W8_3_1 : Univ (filt T8 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_1_5_1
  · exact Or.inr W8_3_1_5_2
  · exact Or.inr W8_3_1_5_3
  · exact Or.inr W8_3_1_5_4

set_option maxHeartbeats 0 in
theorem W8_3_2 : Univ (filt T8 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_2_5_1
  · exact Or.inr W8_3_2_5_2
  · exact Or.inr W8_3_2_5_3
  · exact Or.inr W8_3_2_5_4

set_option maxHeartbeats 0 in
theorem W8 : Univ (filt T8 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W8_3_1
  · exact Or.inr W8_3_2

theorem T8_prime : ∀ p ∈ T8, p.Prime := by
  simp only [T8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T8_range : ∀ p ∈ T8, 2559341003 ≤ p ∧ p ≤ 2559343417 := by decide +kernel

theorem W8_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T8, ∀ r ∈ R53, p % r ≠ n r % r := W8

/-- E1-19 R_53# chain, step 8: every even N with 2559343417 < N < 5118682006 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step8 (N : ℕ) (hN : Even N) (h1 : 2559343417 < N) (h2 : N < 5118682006) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T8, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T8_prime p hp, by have := T8_range p hp; omega⟩
  have := lemmaC_list R53 T8 R53prime hS W8 2559341003 2559343417 T8_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W8
#print axioms LB13.e19step8
