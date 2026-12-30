import LB12S43.K11P0
import LB12S43.K11P1

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 11, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem V11_3_1 : Univ (filt S11 [(3, 1)]) (rsOf R43 [(3, 1)]) := by
  apply branch_univ _ _ 5 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V11_3_1_5_1
  · exact Or.inr V11_3_1_5_2
  · exact Or.inr V11_3_1_5_3
  · exact Or.inr V11_3_1_5_4

set_option maxHeartbeats 0 in
theorem V11 : Univ (filt S11 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V11_3_1
  · exact Or.inr V11_3_2

theorem S11_prime : ∀ p ∈ S11, p.Prime := by
  simp only [S11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S11_range : ∀ p ∈ S11, 20475563369 ≤ p ∧ p ≤ 20475566171 := by decide +kernel

theorem V11_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S11, ∀ r ∈ R43, p % r ≠ n r % r := V11

/-- E1-17 R_43# chain, step 11: every even N with 20475566171 < N < 40951126738 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step11 (N : ℕ) (hN : Even N) (h1 : 20475566171 < N) (h2 : N < 40951126738) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S11, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S11_prime p hp, by have := S11_range p hp; omega⟩
  have := lemmaC_list R43 S11 R43prime hS V11 20475563369 20475566171 S11_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V11
#print axioms LB12.step11
