import LB13S43.K26P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 26, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S26_prime : ∀ p ∈ S26, p.Prime := by
  simp only [S26, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S26_range : ∀ p ∈ S26, 670943164207291 ≤ p ∧ p ≤ 670943164211767 := by decide +kernel

theorem V26_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S26, ∀ r ∈ R43, p % r ≠ n r % r := V26

/-- E1-17 R_43# chain, step 26: every even N with 670943164211767 < N < 1341886328414582 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step26 (N : ℕ) (hN : Even N) (h1 : 670943164211767 < N) (h2 : N < 1341886328414582) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S26, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S26_prime p hp, by have := S26_range p hp; omega⟩
  have := lemmaC_list R43 S26 R43prime hS V26 670943164207291 670943164211767 S26_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V26
#print axioms LB13.step26
