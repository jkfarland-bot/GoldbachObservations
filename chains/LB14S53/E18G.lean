import LB14S53.E18P0
import LB14S53.E18P1
import LB14S53.E18P2
import LB14S53.E18P3
import LB14S53.E18P4
import LB14S53.E18P5
import LB14S53.E18P6
import LB14S53.E18P7
import LB14S53.E18P8
import LB14S53.E18P9
import LB14S53.E18P10

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 18, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W18_3_1_5_2_7_3 : Univ (filt T18 [(7, 3), (5, 2), (3, 1)]) (rsOf R53 [(7, 3), (5, 2), (3, 1)]) := by
  apply branch_univ _ _ 13 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_1_5_2_7_3_13_1
  · exact Or.inr W18_3_1_5_2_7_3_13_2
  · exact Or.inr W18_3_1_5_2_7_3_13_3
  · exact Or.inr W18_3_1_5_2_7_3_13_4
  · exact Or.inr W18_3_1_5_2_7_3_13_5
  · exact Or.inr W18_3_1_5_2_7_3_13_6
  · exact Or.inr W18_3_1_5_2_7_3_13_7
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_1_5_2_7_3_13_9
  · exact Or.inr W18_3_1_5_2_7_3_13_10
  · exact Or.inr W18_3_1_5_2_7_3_13_11
  · exact Or.inr W18_3_1_5_2_7_3_13_12

set_option maxHeartbeats 0 in
theorem W18_3_1_5_2 : Univ (filt T18 [(5, 2), (3, 1)]) (rsOf R53 [(5, 2), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_1_5_2_7_1
  · exact Or.inr W18_3_1_5_2_7_2
  · exact Or.inr W18_3_1_5_2_7_3
  · exact Or.inr W18_3_1_5_2_7_4
  · exact Or.inr W18_3_1_5_2_7_5
  · exact Or.inr W18_3_1_5_2_7_6

set_option maxHeartbeats 0 in
theorem W18_3_1 : Univ (filt T18 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_1_5_1
  · exact Or.inr W18_3_1_5_2
  · exact Or.inr W18_3_1_5_3
  · exact Or.inr W18_3_1_5_4

set_option maxHeartbeats 0 in
theorem W18_3_2_5_1 : Univ (filt T18 [(5, 1), (3, 2)]) (rsOf R53 [(5, 1), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_2_5_1_7_1
  · exact Or.inr W18_3_2_5_1_7_2
  · exact Or.inr W18_3_2_5_1_7_3
  · exact Or.inr W18_3_2_5_1_7_4
  · exact Or.inr W18_3_2_5_1_7_5
  · exact Or.inr W18_3_2_5_1_7_6

set_option maxHeartbeats 0 in
theorem W18_3_2_5_2 : Univ (filt T18 [(5, 2), (3, 2)]) (rsOf R53 [(5, 2), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_2_5_2_7_1
  · exact Or.inr W18_3_2_5_2_7_2
  · exact Or.inr W18_3_2_5_2_7_3
  · exact Or.inr W18_3_2_5_2_7_4
  · exact Or.inr W18_3_2_5_2_7_5
  · exact Or.inr W18_3_2_5_2_7_6

set_option maxHeartbeats 0 in
theorem W18_3_2_5_3_7_5 : Univ (filt T18 [(7, 5), (5, 3), (3, 2)]) (rsOf R53 [(7, 5), (5, 3), (3, 2)]) := by
  apply branch_univ _ _ 11 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_2_5_3_7_5_11_1
  · exact Or.inr W18_3_2_5_3_7_5_11_2
  · exact Or.inr W18_3_2_5_3_7_5_11_3
  · exact Or.inr W18_3_2_5_3_7_5_11_4
  · exact Or.inr W18_3_2_5_3_7_5_11_5
  · exact Or.inr W18_3_2_5_3_7_5_11_6
  · exact Or.inr W18_3_2_5_3_7_5_11_7
  · exact Or.inr W18_3_2_5_3_7_5_11_8
  · exact Or.inr W18_3_2_5_3_7_5_11_9
  · exact Or.inr W18_3_2_5_3_7_5_11_10

set_option maxHeartbeats 0 in
theorem W18_3_2_5_3 : Univ (filt T18 [(5, 3), (3, 2)]) (rsOf R53 [(5, 3), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_2_5_3_7_1
  · exact Or.inr W18_3_2_5_3_7_2
  · exact Or.inr W18_3_2_5_3_7_3
  · exact Or.inr W18_3_2_5_3_7_4
  · exact Or.inr W18_3_2_5_3_7_5
  · exact Or.inr W18_3_2_5_3_7_6

set_option maxHeartbeats 0 in
theorem W18_3_2 : Univ (filt T18 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_2_5_1
  · exact Or.inr W18_3_2_5_2
  · exact Or.inr W18_3_2_5_3
  · exact Or.inr W18_3_2_5_4

set_option maxHeartbeats 0 in
theorem W18 : Univ (filt T18 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W18_3_1
  · exact Or.inr W18_3_2

theorem T18_prime : ∀ p ∈ T18, p.Prime := by
  simp only [T18, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T18_range : ∀ p ∈ T18, 2319017083567 ≤ p ∧ p ≤ 2325623474539 := by decide +kernel

theorem W18_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T18, ∀ r ∈ R53, p % r ≠ n r % r := W18

/-- E1-19 R_53# chain, step 18: every even N with 2325623474539 < N < 4638034167134 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step18 (N : ℕ) (hN : Even N) (h1 : 2325623474539 < N) (h2 : N < 4638034167134) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T18, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T18_prime p hp, by have := T18_range p hp; omega⟩
  have := lemmaC_list R53 T18 R53prime hS W18 2319017083567 2325623474539 T18_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W18
#print axioms LB13.e19step18
