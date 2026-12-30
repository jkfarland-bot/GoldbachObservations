import LB13S43.K17P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 17, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S17_prime : ∀ p ∈ S17, p.Prime := by
  simp only [S17, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S17_range : ∀ p ∈ S17, 1310435870999 ≤ p ∧ p ≤ 1310435874103 := by decide +kernel

theorem V17_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S17, ∀ r ∈ R43, p % r ≠ n r % r := V17

/-- E1-17 R_43# chain, step 17: every even N with 1310435874103 < N < 2620871741998 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step17 (N : ℕ) (hN : Even N) (h1 : 1310435874103 < N) (h2 : N < 2620871741998) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S17, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S17_prime p hp, by have := S17_range p hp; omega⟩
  have := lemmaC_list R43 S17 R43prime hS V17 1310435870999 1310435874103 S17_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V17
#print axioms LB13.step17
