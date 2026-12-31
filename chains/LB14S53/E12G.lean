import LB14S53.E12P0
import LB14S53.E12P1
import LB14S53.E12P2
import LB14S53.E12P3
import LB14S53.E12P4
import LB14S53.E12P5
import LB14S53.E12P6
import LB14S53.E12P7

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 12, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W12_3_1_5_2_7_1 : Univ (filt T12 [(7, 1), (5, 2), (3, 1)]) (rsOf R53 [(7, 1), (5, 2), (3, 1)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_1_5_2_7_1_11_1
  · exact Or.inr W12_3_1_5_2_7_1_11_2
  · exact Or.inr W12_3_1_5_2_7_1_11_3
  · exact Or.inr W12_3_1_5_2_7_1_11_4
  · exact Or.inr W12_3_1_5_2_7_1_11_5
  · exact Or.inr W12_3_1_5_2_7_1_11_6
  · exact Or.inr W12_3_1_5_2_7_1_11_7
  · exact Or.inr W12_3_1_5_2_7_1_11_8
  · exact Or.inr W12_3_1_5_2_7_1_11_9
  · exact Or.inr W12_3_1_5_2_7_1_11_10

set_option maxHeartbeats 0 in
theorem W12_3_1_5_2 : Univ (filt T12 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_1_5_2_7_1
  · exact Or.inr W12_3_1_5_2_7_2
  · exact Or.inr W12_3_1_5_2_7_3
  · exact Or.inr W12_3_1_5_2_7_4
  · exact Or.inr W12_3_1_5_2_7_5
  · exact Or.inr W12_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W12_3_1_5_4 : Univ (filt T12 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_1_5_4_7_1
  · exact Or.inr W12_3_1_5_4_7_2
  · exact Or.inr W12_3_1_5_4_7_3
  · exact Or.inr W12_3_1_5_4_7_4
  · exact Or.inr W12_3_1_5_4_7_5
  · exact Or.inr W12_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W12_3_1 : Univ (filt T12 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_1_5_1
  · exact Or.inr W12_3_1_5_2
  · exact Or.inr W12_3_1_5_3
  · exact Or.inr W12_3_1_5_4

set_option maxHeartbeats 0 in
theorem W12_3_2 : Univ (filt T12 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_2_5_1
  · exact Or.inr W12_3_2_5_2
  · exact Or.inr W12_3_2_5_3
  · exact Or.inr W12_3_2_5_4

set_option maxHeartbeats 0 in
theorem W12 : Univ (filt T12 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W12_3_1
  · exact Or.inr W12_3_2

theorem T12_prime : ∀ p ∈ T12, p.Prime := by
  simp only [T12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T12_range : ∀ p ∈ T12, 37806492323 ≤ p ∧ p ≤ 38557838377 := by decide +kernel

theorem W12_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T12, ∀ r ∈ R53, p % r ≠ n r % r := W12

/-- E1-19 R_53# chain, step 12: every even N with 38557838377 < N < 75612984646 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step12 (N : ℕ) (hN : Even N) (h1 : 38557838377 < N) (h2 : N < 75612984646) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T12, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T12_prime p hp, by have := T12_range p hp; omega⟩
  have := lemmaC_list R53 T12 R53prime hS W12 37806492323 38557838377 T12_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W12
#print axioms LB13.e19step12
