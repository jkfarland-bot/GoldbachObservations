import LB13S43.K21P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 21, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S21_prime : ∀ p ∈ S21, p.Prime := by
  simp only [S21, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S21_range : ∀ p ∈ S21, 20966973885161 ≤ p ∧ p ≤ 20966973889031 := by decide +kernel

theorem V21_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S21, ∀ r ∈ R43, p % r ≠ n r % r := V21

/-- E1-17 R_43# chain, step 21: every even N with 20966973889031 < N < 41933947770322 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step21 (N : ℕ) (hN : Even N) (h1 : 20966973889031 < N) (h2 : N < 41933947770322) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S21, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S21_prime p hp, by have := S21_range p hp; omega⟩
  have := lemmaC_list R43 S21 R43prime hS V21 20966973885161 20966973889031 S21_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V21
#print axioms LB13.step21
