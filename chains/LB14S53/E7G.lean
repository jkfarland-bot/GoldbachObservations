import LB14S53.E7P0
import LB14S53.E7P1
import LB14S53.E7P2
import LB14S53.E7P3
import LB14S53.E7P4
import LB14S53.E7P5
import LB14S53.E7P6
import LB14S53.E7P7
import LB14S53.E7P8
import LB14S53.E7P9
import LB14S53.E7P10
import LB14S53.E7P11
import LB14S53.E7P12

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 7, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W7_3_1_5_1 : Univ (filt T7 [(5, 1), (3, 1)]) (rsOf R53 [(5, 1), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_1_5_1_7_1
  · exact Or.inr W7_3_1_5_1_7_2
  · exact Or.inr W7_3_1_5_1_7_3
  · exact Or.inr W7_3_1_5_1_7_4
  · exact Or.inr W7_3_1_5_1_7_5
  · exact Or.inr W7_3_1_5_1_7_6

set_option maxHeartbeats 0 in
theorem W7_3_1_5_4 : Univ (filt T7 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_1_5_4_7_1
  · exact Or.inr W7_3_1_5_4_7_2
  · exact Or.inr W7_3_1_5_4_7_3
  · exact Or.inr W7_3_1_5_4_7_4
  · exact Or.inr W7_3_1_5_4_7_5
  · exact Or.inr W7_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W7_3_1 : Univ (filt T7 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_1_5_1
  · exact Or.inr W7_3_1_5_2
  · exact Or.inr W7_3_1_5_3
  · exact Or.inr W7_3_1_5_4

set_option maxHeartbeats 0 in
theorem W7_3_2_5_1 : Univ (filt T7 [(5, 1), (3, 2)]) (rsOf R53 [(5, 1), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_2_5_1_7_1
  · exact Or.inr W7_3_2_5_1_7_2
  · exact Or.inr W7_3_2_5_1_7_3
  · exact Or.inr W7_3_2_5_1_7_4
  · exact Or.inr W7_3_2_5_1_7_5
  · exact Or.inr W7_3_2_5_1_7_6

set_option maxHeartbeats 0 in
theorem W7_3_2_5_2 : Univ (filt T7 [(5, 2), (3, 2)]) (rsOf R53 [(5, 2), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_2_5_2_7_1
  · exact Or.inr W7_3_2_5_2_7_2
  · exact Or.inr W7_3_2_5_2_7_3
  · exact Or.inr W7_3_2_5_2_7_4
  · exact Or.inr W7_3_2_5_2_7_5
  · exact Or.inr W7_3_2_5_2_7_6

set_option maxHeartbeats 0 in
theorem W7_3_2_5_3 : Univ (filt T7 [(5, 3), (3, 2)]) (rsOf R53 [(5, 3), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_2_5_3_7_1
  · exact Or.inr W7_3_2_5_3_7_2
  · exact Or.inr W7_3_2_5_3_7_3
  · exact Or.inr W7_3_2_5_3_7_4
  · exact Or.inr W7_3_2_5_3_7_5
  · exact Or.inr W7_3_2_5_3_7_6

set_option maxHeartbeats 0 in
theorem W7_3_2 : Univ (filt T7 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_2_5_1
  · exact Or.inr W7_3_2_5_2
  · exact Or.inr W7_3_2_5_3
  · exact Or.inr W7_3_2_5_4

set_option maxHeartbeats 0 in
theorem W7 : Univ (filt T7 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W7_3_1
  · exact Or.inr W7_3_2

theorem T7_prime : ∀ p ∈ T7, p.Prime := by
  simp only [T7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T7_range : ∀ p ∈ T7, 1279671721 ≤ p ∧ p ≤ 1279674511 := by decide +kernel

theorem W7_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T7, ∀ r ∈ R53, p % r ≠ n r % r := W7

/-- E1-19 R_53# chain, step 7: every even N with 1279674511 < N < 2559343442 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step7 (N : ℕ) (hN : Even N) (h1 : 1279674511 < N) (h2 : N < 2559343442) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T7, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T7_prime p hp, by have := T7_range p hp; omega⟩
  have := lemmaC_list R53 T7 R53prime hS W7 1279671721 1279674511 T7_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W7
#print axioms LB13.e19step7
