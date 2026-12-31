import LB12S43.K10P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 10, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S10_prime : ∀ p ∈ S10, p.Prime := by
  simp only [S10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S10_range : ∀ p ∈ S10, 10237783099 ≤ p ∧ p ≤ 10237785683 := by decide +kernel

theorem V10_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S10, ∀ r ∈ R43, p % r ≠ n r % r := V10

/-- E1-17 R_43# chain, step 10: every even N with 10237785683 < N < 20475566198 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step10 (N : ℕ) (hN : Even N) (h1 : 10237785683 < N) (h2 : N < 20475566198) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S10, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S10_prime p hp, by have := S10_range p hp; omega⟩
  have := lemmaC_list R43 S10 R43prime hS V10 10237783099 10237785683 S10_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V10
#print axioms LB12.step10
