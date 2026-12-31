import LB12S43.K6P0
import LB12S43.K6P1

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 6, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem V6_3_1 : Univ (filt S6 [(3, 1)]) (rsOf R43 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V6_3_1_5_1
  · exact Or.inr V6_3_1_5_2
  · exact Or.inr V6_3_1_5_3
  · exact Or.inr V6_3_1_5_4

set_option maxHeartbeats 0 in
theorem V6 : Univ (filt S6 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V6_3_1
  · exact Or.inr V6_3_2

theorem S6_prime : ∀ p ∈ S6, p.Prime := by
  simp only [S6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S6_range : ∀ p ∈ S6, 639863597 ≤ p ∧ p ≤ 639865829 := by decide +kernel

theorem V6_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S6, ∀ r ∈ R43, p % r ≠ n r % r := V6

/-- E1-17 R_43# chain, step 6: every even N with 639865829 < N < 1279727194 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step6 (N : ℕ) (hN : Even N) (h1 : 639865829 < N) (h2 : N < 1279727194) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S6, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S6_prime p hp, by have := S6_range p hp; omega⟩
  have := lemmaC_list R43 S6 R43prime hS V6 639863597 639865829 S6_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V6
#print axioms LB12.step6
