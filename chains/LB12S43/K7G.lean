import LB12S43.K7P0
import LB12S43.K7P1

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 7, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem V7_3_2 : Univ (filt S7 [(3, 2)]) (rsOf R43 [(3, 2)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V7_3_2_5_1
  · exact Or.inr V7_3_2_5_2
  · exact Or.inr V7_3_2_5_3
  · exact Or.inr V7_3_2_5_4

set_option maxHeartbeats 0 in
theorem V7 : Univ (filt S7 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V7_3_1
  · exact Or.inr V7_3_2

theorem S7_prime : ∀ p ∈ S7, p.Prime := by
  simp only [S7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S7_range : ∀ p ∈ S7, 1279725023 ≤ p ∧ p ≤ 1279727161 := by decide +kernel

theorem V7_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S7, ∀ r ∈ R43, p % r ≠ n r % r := V7

/-- E1-17 R_43# chain, step 7: every even N with 1279727161 < N < 2559450046 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step7 (N : ℕ) (hN : Even N) (h1 : 1279727161 < N) (h2 : N < 2559450046) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S7, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S7_prime p hp, by have := S7_range p hp; omega⟩
  have := lemmaC_list R43 S7 R43prime hS V7 1279725023 1279727161 S7_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V7
#print axioms LB12.step7
