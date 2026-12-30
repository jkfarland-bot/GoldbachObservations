import LB13S43.K14P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 14, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S14_prime : ∀ p ∈ S14, p.Prime := by
  simp only [S14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S14_range : ∀ p ∈ S14, 163804486723 ≤ p ∧ p ≤ 163804490053 := by decide +kernel

theorem V14_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S14, ∀ r ∈ R43, p % r ≠ n r % r := V14

/-- E1-17 R_43# chain, step 14: every even N with 163804490053 < N < 327608973446 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step14 (N : ℕ) (hN : Even N) (h1 : 163804490053 < N) (h2 : N < 327608973446) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S14, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S14_prime p hp, by have := S14_range p hp; omega⟩
  have := lemmaC_list R43 S14 R43prime hS V14 163804486723 163804490053 S14_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V14
#print axioms LB13.step14
