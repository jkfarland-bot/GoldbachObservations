import LB13S43.K15P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 15, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S15_prime : ∀ p ∈ S15, p.Prime := by
  simp only [S15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S15_range : ∀ p ∈ S15, 327608970263 ≤ p ∧ p ≤ 327608973421 := by decide +kernel

theorem V15_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S15, ∀ r ∈ R43, p % r ≠ n r % r := V15

/-- E1-17 R_43# chain, step 15: every even N with 327608973421 < N < 655217940526 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step15 (N : ℕ) (hN : Even N) (h1 : 327608973421 < N) (h2 : N < 655217940526) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S15, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S15_prime p hp, by have := S15_range p hp; omega⟩
  have := lemmaC_list R43 S15 R43prime hS V15 327608970263 327608973421 S15_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V15
#print axioms LB13.step15
