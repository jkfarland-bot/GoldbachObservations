import LB12S43.K1P0
import LB12S43.K1P1

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 1, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem V1_3_1 : Univ (filt S1 [(3, 1)]) (rsOf R43 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V1_3_1_5_1
  · exact Or.inr V1_3_1_5_2
  · exact Or.inr V1_3_1_5_3
  · exact Or.inr V1_3_1_5_4

set_option maxHeartbeats 0 in
theorem V1 : Univ (filt S1 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V1_3_1
  · exact Or.inr V1_3_2

theorem S1_prime : ∀ p ∈ S1, p.Prime := by
  simp only [S1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S1_range : ∀ p ∈ S1, 19997837 ≤ p ∧ p ≤ 19999999 := by decide +kernel

theorem V1_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S1, ∀ r ∈ R43, p % r ≠ n r % r := V1

/-- E1-17 R_43# chain, step 1: every even N with 19999999 < N < 39995674 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step1 (N : ℕ) (hN : Even N) (h1 : 19999999 < N) (h2 : N < 39995674) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S1, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S1_prime p hp, by have := S1_range p hp; omega⟩
  have := lemmaC_list R43 S1 R43prime hS V1 19997837 19999999 S1_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V1
#print axioms LB12.step1
