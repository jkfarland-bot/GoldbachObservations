import LB13S43.K31P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 31, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S31_prime : ∀ p ∈ S31, p.Prime := by
  simp only [S31, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S31_range : ∀ p ∈ S31, 21470181254504249 ≤ p ∧ p ≤ 21470181254508121 := by decide +kernel

theorem V31_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S31, ∀ r ∈ R43, p % r ≠ n r % r := V31

/-- E1-17 R_43# chain, step 31: every even N with 21470181254508121 < N < 42940362509008498 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step31 (N : ℕ) (hN : Even N) (h1 : 21470181254508121 < N) (h2 : N < 42940362509008498) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S31, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S31_prime p hp, by have := S31_range p hp; omega⟩
  have := lemmaC_list R43 S31 R43prime hS V31 21470181254504249 21470181254508121 S31_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V31
#print axioms LB13.step31
