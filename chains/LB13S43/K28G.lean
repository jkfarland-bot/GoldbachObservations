import LB13S43.K28P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 28, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S28_prime : ∀ p ∈ S28, p.Prime := by
  simp only [S28, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S28_range : ∀ p ∈ S28, 2683772656816567 ≤ p ∧ p ≤ 2683772656820357 := by decide +kernel

theorem V28_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S28, ∀ r ∈ R43, p % r ≠ n r % r := V28

/-- E1-17 R_43# chain, step 28: every even N with 2683772656820357 < N < 5367545313633134 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step28 (N : ℕ) (hN : Even N) (h1 : 2683772656820357 < N) (h2 : N < 5367545313633134) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S28, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S28_prime p hp, by have := S28_range p hp; omega⟩
  have := lemmaC_list R43 S28 R43prime hS V28 2683772656816567 2683772656820357 S28_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V28
#print axioms LB13.step28
