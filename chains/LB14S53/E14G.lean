import LB14S53.E14P0
import LB14S53.E14P1
import LB14S53.E14P2
import LB14S53.E14P3
import LB14S53.E14P4
import LB14S53.E14P5
import LB14S53.E14P6
import LB14S53.E14P7

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain step 14, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem W14_3_1_5_4 : Univ (filt T14 [(5, 4), (3, 1)]) (rsOf R53 [(5, 4), (3, 1)]) := by
  apply branch_univ _ _ 7 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W14_3_1_5_4_7_1
  · exact Or.inr W14_3_1_5_4_7_2
  · exact Or.inr W14_3_1_5_4_7_3
  · exact Or.inr W14_3_1_5_4_7_4
  · exact Or.inr W14_3_1_5_4_7_5
  · exact Or.inr W14_3_1_5_4_7_6

set_option maxHeartbeats 0 in
theorem W14_3_1 : Univ (filt T14 [(3, 1)]) (rsOf R53 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W14_3_1_5_1
  · exact Or.inr W14_3_1_5_2
  · exact Or.inr W14_3_1_5_3
  · exact Or.inr W14_3_1_5_4

set_option maxHeartbeats 0 in
theorem W14_3_2 : Univ (filt T14 [(3, 2)]) (rsOf R53 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W14_3_2_5_1
  · exact Or.inr W14_3_2_5_2
  · exact Or.inr W14_3_2_5_3
  · exact Or.inr W14_3_2_5_4

set_option maxHeartbeats 0 in
theorem W14 : Univ (filt T14 []) (rsOf R53 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr W14_3_1
  · exact Or.inr W14_3_2

theorem T14_prime : ∀ p ∈ T14, p.Prime := by
  simp only [T14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem T14_range : ∀ p ∈ T14, 147787047251 ≤ p ∧ p ≤ 149085179329 := by decide +kernel

theorem W14_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ T14, ∀ r ∈ R53, p % r ≠ n r % r := W14

/-- E1-19 R_53# chain, step 14: every even N with 149085179329 < N < 295574094502 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem e19step14 (N : ℕ) (hN : Even N) (h1 : 149085179329 < N) (h2 : N < 295574094502) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ T14, p.Prime ∧ p ≠ 2 := fun p hp => ⟨T14_prime p hp, by have := T14_range p hp; omega⟩
  have := lemmaC_list R53 T14 R53prime hS W14 147787047251 149085179329 T14_range N hN h1 (by omega)
  rwa [R53prod] at this

end LB13

#print axioms LB13.W14
#print axioms LB13.e19step14
