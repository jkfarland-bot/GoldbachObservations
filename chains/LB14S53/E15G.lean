import LB14S53.E15P0
import LB14S53.E15P1
import LB14S53.E15P2
import LB14S53.E15P3
import LB14S53.E15P4
import LB14S53.E15P5
import LB14S53.E15P6
import LB14S53.E15P7
import LB14S53.E15P8

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 15, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W15_3_1_5_1 : Univ (filt T15 [(5, 1), (3, 1)]) (rsOf R53 [(5, 1), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W15_3_1_5_1_7_1
  · exact Or.inr W15_3_1_5_1_7_2
  · exact Or.inr W15_3_1_5_1_7_3
  · exact Or.inr W15_3_1_5_1_7_4
  · exact Or.inr W15_3_1_5_1_7_5
  · exact Or.inr W15_3_1_5_1_7_6

set_option maxHeartbeats 0 in
theorem W15_3_1_5_3_7_5 : Univ (filt T15 [(7, 5), (5, 3), (3, 1)]) (rsOf R53 [(7, 5), (5, 3), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W15_3_1_5_3_7_5_11_1
  · exact Or.inr W15_3_1_5_3_7_5_11_2
  · exact Or.inr W15_3_1_5_3_7_5_11_3
  · exact Or.inr W15_3_1_5_3_7_5_11_4
  · exact Or.inr W15_3_1_5_3_7_5_11_5
  · exact Or.inr W15_3_1_5_3_7_5_11_6
  · exact Or.inr W15_3_1_5_3_7_5_11_7
  · exact Or.inr W15_3_1_5_3_7_5_11_8
  · exact Or.inr W15_3_1_5_3_7_5_11_9
  · exact Or.inr W15_3_1_5_3_7_5_11_10

set_option maxHeartbeats 0 in
theorem W15_3_1_5_3 : Univ (filt T15 [(5, 3), (3, 1)]) (rsOf R53 [(5, 3), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W15_3_1_5_3_7_1
  · exact Or.inr W15_3_1_5_3_7_2
  · exact Or.inr W15_3_1_5_3_7_3
  · exact Or.inr W15_3_1_5_3_7_4
  · exact Or.inr W15_3_1_5_3_7_5
  · exact Or.inr W15_3_1_5_3_7_6

set_option maxHeartbeats 0 in
theorem W15_3_1 : Univ (filt T15 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W15_3_1_5_1
  · exact Or.inr W15_3_1_5_2
  · exact Or.inr W15_3_1_5_3
  · exact Or.inr W15_3_1_5_4

set_option maxHeartbeats 0 in
theorem W15 : Univ (filt T15 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W15_3_1
  · exact Or.inr W15_3_2

theorem T15_prime : ∀ p ∈ T15, p.Prime := by
  simp only [T15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T15_range : ∀ p ∈ T15, 293407277939 ≤ p ∧ p ≤ 295572175861 := by decide +kernel

theorem W15_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T15, ∀ r ∈ R53, p % r ≠ n r % r := W15

/-- E1-19 R_53# chain, step 15: every even N with 295572175861 < N < 586814555878 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step15 (N : ℕ) (hN : Even N) (h1 : 295572175861 < N) (h2 : N < 586814555878) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T15, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T15_prime p hp, by have := T15_range p hp; omega⟩
  have := lemmaC_list R53 T15 R53prime hS W15 293407277939 295572175861 T15_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W15
#print axioms LB13.e19step15
