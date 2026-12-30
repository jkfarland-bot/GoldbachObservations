import LB13S43.K32P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 32, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S32_prime : ∀ p ∈ S32, p.Prime := by
  simp only [S32, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S32_range : ∀ p ∈ S32, 42940362509004371 ≤ p ∧ p ≤ 42940362509008493 := by decide +kernel

theorem V32_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S32, ∀ r ∈ R43, p % r ≠ n r % r := V32

/-- E1-17 R_43# chain, step 32: every even N with 42940362509008493 < N < 85880725018008742 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step32 (N : ℕ) (hN : Even N) (h1 : 42940362509008493 < N) (h2 : N < 85880725018008742) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S32, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S32_prime p hp, by have := S32_range p hp; omega⟩
  have := lemmaC_list R43 S32 R43prime hS V32 42940362509004371 42940362509008493 S32_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V32
#print axioms LB13.step32
