import LB13S43.K34P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 34, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S34_prime : ∀ p ∈ S34, p.Prime := by
  simp only [S34, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S34_range : ∀ p ∈ S34, 171761450036004263 ≤ p ∧ p ≤ 171761450036009579 := by decide +kernel

theorem V34_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S34, ∀ r ∈ R43, p % r ≠ n r % r := V34

/-- E1-17 R_43# chain, step 34: every even N with 171761450036009579 < N < 343522900072008526 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step34 (N : ℕ) (hN : Even N) (h1 : 171761450036009579 < N) (h2 : N < 343522900072008526) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S34, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S34_prime p hp, by have := S34_range p hp; omega⟩
  have := lemmaC_list R43 S34 R43prime hS V34 171761450036004263 171761450036009579 S34_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V34
#print axioms LB13.step34
