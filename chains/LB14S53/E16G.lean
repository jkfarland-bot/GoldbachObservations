import LB14S53.E16P0
import LB14S53.E16P1
import LB14S53.E16P2
import LB14S53.E16P3

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 16, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W16_3_1_5_4 : Univ (filt T16 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W16_3_1_5_4_7_1
  · exact Or.inr W16_3_1_5_4_7_2
  · exact Or.inr W16_3_1_5_4_7_3
  · exact Or.inr W16_3_1_5_4_7_4
  · exact Or.inr W16_3_1_5_4_7_5
  · exact Or.inr W16_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W16_3_1 : Univ (filt T16 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W16_3_1_5_1
  · exact Or.inr W16_3_1_5_2
  · exact Or.inr W16_3_1_5_3
  · exact Or.inr W16_3_1_5_4

set_option maxHeartbeats 0 in
theorem W16 : Univ (filt T16 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W16_3_1
  · exact Or.inr W16_3_2

theorem T16_prime : ∀ p ∈ T16, p.Prime := by
  simp only [T16, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T16_range : ∀ p ∈ T16, 583524036869 ≤ p ∧ p ≤ 586792001903 := by decide +kernel

theorem W16_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T16, ∀ r ∈ R53, p % r ≠ n r % r := W16

/-- E1-19 R_53# chain, step 16: every even N with 586792001903 < N < 1167048073738 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step16 (N : ℕ) (hN : Even N) (h1 : 586792001903 < N) (h2 : N < 1167048073738) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T16, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T16_prime p hp, by have := T16_range p hp; omega⟩
  have := lemmaC_list R53 T16 R53prime hS W16 583524036869 586792001903 T16_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W16
#print axioms LB13.e19step16
