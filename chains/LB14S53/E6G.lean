import LB14S53.E6P0
import LB14S53.E6P1
import LB14S53.E6P2
import LB14S53.E6P3
import LB14S53.E6P4
import LB14S53.E6P5
import LB14S53.E6P6

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 6, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W6_3_1_5_3_7_2 : Univ (filt T6 [(7, 2), (5, 3), (3, 1)]) (rsOf R53 [(7, 2), (5, 3), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_1_5_3_7_2_11_1
  · exact Or.inr W6_3_1_5_3_7_2_11_2
  · exact Or.inr W6_3_1_5_3_7_2_11_3
  · exact Or.inr W6_3_1_5_3_7_2_11_4
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_1_5_3_7_2_11_6
  · exact Or.inr W6_3_1_5_3_7_2_11_7
  · exact Or.inr W6_3_1_5_3_7_2_11_8
  · exact Or.inr W6_3_1_5_3_7_2_11_9
  · exact Or.inr W6_3_1_5_3_7_2_11_10

set_option maxHeartbeats 0 in
theorem W6_3_1_5_3 : Univ (filt T6 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_1_5_3_7_1
  · exact Or.inr W6_3_1_5_3_7_2
  · exact Or.inr W6_3_1_5_3_7_3
  · exact Or.inr W6_3_1_5_3_7_4
  · exact Or.inr W6_3_1_5_3_7_5
  · exact Or.inr W6_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W6_3_1 : Univ (filt T6 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_1_5_1
  · exact Or.inr W6_3_1_5_2
  · exact Or.inr W6_3_1_5_3
  · exact Or.inr W6_3_1_5_4

set_option maxHeartbeats 0 in
theorem W6_3_2 : Univ (filt T6 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_2_5_1
  · exact Or.inr W6_3_2_5_2
  · exact Or.inr W6_3_2_5_3
  · exact Or.inr W6_3_2_5_4

set_option maxHeartbeats 0 in
theorem W6 : Univ (filt T6 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W6_3_1
  · exact Or.inr W6_3_2

theorem T6_prime : ∀ p ∈ T6, p.Prime := by
  simp only [T6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T6_range : ∀ p ∈ T6, 639837257 ≤ p ∧ p ≤ 639840871 := by decide +kernel

theorem W6_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T6, ∀ r ∈ R53, p % r ≠ n r % r := W6

/-- E1-19 R_53# chain, step 6: every even N with 639840871 < N < 1279674514 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step6 (N : ℕ) (hN : Even N) (h1 : 639840871 < N) (h2 : N < 1279674514) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T6, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T6_prime p hp, by have := T6_range p hp; omega⟩
  have := lemmaC_list R53 T6 R53prime hS W6 639837257 639840871 T6_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W6
#print axioms LB13.e19step6
