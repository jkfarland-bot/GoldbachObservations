import LB13S43.K41P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 41, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S41_prime : ∀ p ∈ S41, p.Prime := by
  simp only [S41, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S41_range : ∀ p ∈ S41, 21985465604607867673 ≤ p ∧ p ≤ 21985465604607872569 := by decide +kernel

theorem V41_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S41, ∀ r ∈ R43, p % r ≠ n r % r := V41

/-- E1-17 R_43# chain, step 41: every even N with 21985465604607872569 < N < 43970931209215735346 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step41 (N : ℕ) (hN : Even N) (h1 : 21985465604607872569 < N) (h2 : N < 43970931209215735346) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S41, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S41_prime p hp, by have := S41_range p hp; omega⟩
  have := lemmaC_list R43 S41 R43prime hS V41 21985465604607867673 21985465604607872569 S41_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V41
#print axioms LB13.step41
