import LB13S43.K13P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 13, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S13_prime : ∀ p ∈ S13, p.Prime := by
  simp only [S13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S13_range : ∀ p ∈ S13, 81902245027 ≤ p ∧ p ≤ 81902247881 := by decide +kernel

theorem V13_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S13, ∀ r ∈ R43, p % r ≠ n r % r := V13

/-- E1-17 R_43# chain, step 13: every even N with 81902247881 < N < 163804490054 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step13 (N : ℕ) (hN : Even N) (h1 : 81902247881 < N) (h2 : N < 163804490054) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S13, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S13_prime p hp, by have := S13_range p hp; omega⟩
  have := lemmaC_list R43 S13 R43prime hS V13 81902245027 81902247881 S13_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V13
#print axioms LB13.step13
