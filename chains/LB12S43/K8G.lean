import LB12S43.K8P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 8, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S8_prime : ∀ p ∈ S8, p.Prime := by
  simp only [S8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S8_range : ∀ p ∈ S8, 2559447617 ≤ p ∧ p ≤ 2559449927 := by decide +kernel

theorem V8_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S8, ∀ r ∈ R43, p % r ≠ n r % r := V8

/-- E1-17 R_43# chain, step 8: every even N with 2559449927 < N < 5118895234 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step8 (N : ℕ) (hN : Even N) (h1 : 2559449927 < N) (h2 : N < 5118895234) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S8, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S8_prime p hp, by have := S8_range p hp; omega⟩
  have := lemmaC_list R43 S8 R43prime hS V8 2559447617 2559449927 S8_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V8
#print axioms LB12.step8
