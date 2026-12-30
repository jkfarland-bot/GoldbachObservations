import LB13S43.K52P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 52, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S52_prime : ∀ p ∈ S52, p.Prime := by
  simp only [S52, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S52_range : ∀ p ∈ S52, 45026233558236900812959 ≤ p ∧ p ≤ 45026233558236900820121 := by decide +kernel

theorem V52_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S52, ∀ r ∈ R43, p % r ≠ n r % r := V52

/-- E1-17 R_43# chain, step 52: every even N with 45026233558236900820121 < N < 90052467116473801625918 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step52 (N : ℕ) (hN : Even N) (h1 : 45026233558236900820121 < N) (h2 : N < 90052467116473801625918) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S52, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S52_prime p hp, by have := S52_range p hp; omega⟩
  have := lemmaC_list R43 S52 R43prime hS V52 45026233558236900812959 45026233558236900820121 S52_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V52
#print axioms LB13.step52
