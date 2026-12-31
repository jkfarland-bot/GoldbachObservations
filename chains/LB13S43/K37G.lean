import LB13S43.K37P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 37, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S37_prime : ∀ p ∈ S37, p.Prime := by
  simp only [S37, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S37_range : ∀ p ∈ S37, 1374091600287996869 ≤ p ∧ p ≤ 1374091600288001149 := by decide +kernel

theorem V37_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S37, ∀ r ∈ R43, p % r ≠ n r % r := V37

/-- E1-17 R_43# chain, step 37: every even N with 1374091600288001149 < N < 2748183200575993738 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step37 (N : ℕ) (hN : Even N) (h1 : 1374091600288001149 < N) (h2 : N < 2748183200575993738) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S37, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S37_prime p hp, by have := S37_range p hp; omega⟩
  have := lemmaC_list R43 S37 R43prime hS V37 1374091600287996869 1374091600288001149 S37_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V37
#print axioms LB13.step37
