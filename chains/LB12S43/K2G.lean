import LB12S43.K2P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 2, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S2_prime : ∀ p ∈ S2, p.Prime := by
  simp only [S2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S2_range : ∀ p ∈ S2, 39993463 ≤ p ∧ p ≤ 39995651 := by decide +kernel

theorem V2_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S2, ∀ r ∈ R43, p % r ≠ n r % r := V2

/-- E1-17 R_43# chain, step 2: every even N with 39995651 < N < 79986926 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step2 (N : ℕ) (hN : Even N) (h1 : 39995651 < N) (h2 : N < 79986926) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S2, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S2_prime p hp, by have := S2_range p hp; omega⟩
  have := lemmaC_list R43 S2 R43prime hS V2 39993463 39995651 S2_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V2
#print axioms LB12.step2
