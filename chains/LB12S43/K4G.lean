import LB12S43.K4P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 4, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S4_prime : ∀ p ∈ S4, p.Prime := by
  simp only [S4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S4_range : ∀ p ∈ S4, 159967589 ≤ p ∧ p ≤ 159969869 := by decide +kernel

theorem V4_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S4, ∀ r ∈ R43, p % r ≠ n r % r := V4

/-- E1-17 R_43# chain, step 4: every even N with 159969869 < N < 319935178 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step4 (N : ℕ) (hN : Even N) (h1 : 159969869 < N) (h2 : N < 319935178) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S4, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S4_prime p hp, by have := S4_range p hp; omega⟩
  have := lemmaC_list R43 S4 R43prime hS V4 159967589 159969869 S4_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V4
#print axioms LB12.step4
