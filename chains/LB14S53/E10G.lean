import LB14S53.E10P0
import LB14S53.E10P1
import LB14S53.E10P2
import LB14S53.E10P3

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 10, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W10_3_2_5_4 : Univ (filt T10 [(5, 4), (3, 2)]) (rsOf R53 [(5, 4), (3, 2)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W10_3_2_5_4_7_1
  · exact Or.inr W10_3_2_5_4_7_2
  · exact Or.inr W10_3_2_5_4_7_3
  · exact Or.inr W10_3_2_5_4_7_4
  · exact Or.inr W10_3_2_5_4_7_5
  · exact Or.inr W10_3_2_5_4_7_6

set_option maxHeartbeats 0 in
theorem W10_3_2 : Univ (filt T10 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W10_3_2_5_1
  · exact Or.inr W10_3_2_5_2
  · exact Or.inr W10_3_2_5_3
  · exact Or.inr W10_3_2_5_4

set_option maxHeartbeats 0 in
theorem W10 : Univ (filt T10 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W10_3_1
  · exact Or.inr W10_3_2

theorem T10_prime : ∀ p ∈ T10, p.Prime := by
  simp only [T10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T10_range : ∀ p ∈ T10, 9883555441 ≤ p ∧ p ≤ 10236886477 := by decide +kernel

theorem W10_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T10, ∀ r ∈ R53, p % r ≠ n r % r := W10

/-- E1-19 R_53# chain, step 10: every even N with 10236886477 < N < 19767110882 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step10 (N : ℕ) (hN : Even N) (h1 : 10236886477 < N) (h2 : N < 19767110882) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T10, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T10_prime p hp, by have := T10_range p hp; omega⟩
  have := lemmaC_list R53 T10 R53prime hS W10 9883555441 10236886477 T10_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W10
#print axioms LB13.e19step10
