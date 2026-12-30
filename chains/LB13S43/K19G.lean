import LB13S43.K19P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 19, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S19_prime : ∀ p ∈ S19, p.Prime := by
  simp only [S19, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S19_range : ∀ p ∈ S19, 5241743474131 ≤ p ∧ p ≤ 5241743477759 := by decide +kernel

theorem V19_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S19, ∀ r ∈ R43, p % r ≠ n r % r := V19

/-- E1-17 R_43# chain, step 19: every even N with 5241743477759 < N < 10483486948262 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step19 (N : ℕ) (hN : Even N) (h1 : 5241743477759 < N) (h2 : N < 10483486948262) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S19, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S19_prime p hp, by have := S19_range p hp; omega⟩
  have := lemmaC_list R43 S19 R43prime hS V19 5241743474131 5241743477759 S19_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V19
#print axioms LB13.step19
