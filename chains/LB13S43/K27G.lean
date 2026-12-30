import LB13S43.K27P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 27, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S27_prime : ∀ p ∈ S27, p.Prime := by
  simp only [S27, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S27_range : ∀ p ∈ S27, 1341886328410181 ≤ p ∧ p ≤ 1341886328414581 := by decide +kernel

theorem V27_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S27, ∀ r ∈ R43, p % r ≠ n r % r := V27

/-- E1-17 R_43# chain, step 27: every even N with 1341886328414581 < N < 2683772656820362 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step27 (N : ℕ) (hN : Even N) (h1 : 1341886328414581 < N) (h2 : N < 2683772656820362) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S27, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S27_prime p hp, by have := S27_range p hp; omega⟩
  have := lemmaC_list R43 S27 R43prime hS V27 1341886328410181 1341886328414581 S27_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V27
#print axioms LB13.step27
