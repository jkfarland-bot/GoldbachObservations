import LB13S43.K20P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 20, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S20_prime : ∀ p ∈ S20, p.Prime := by
  simp only [S20, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S20_range : ∀ p ∈ S20, 10483486944517 ≤ p ∧ p ≤ 10483486948171 := by decide +kernel

theorem V20_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S20, ∀ r ∈ R43, p % r ≠ n r % r := V20

/-- E1-17 R_43# chain, step 20: every even N with 10483486948171 < N < 20966973889034 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step20 (N : ℕ) (hN : Even N) (h1 : 10483486948171 < N) (h2 : N < 20966973889034) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S20, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S20_prime p hp, by have := S20_range p hp; omega⟩
  have := lemmaC_list R43 S20 R43prime hS V20 10483486944517 10483486948171 S20_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V20
#print axioms LB13.step20
