import LB12S43.K5P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 5, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S5_prime : ∀ p ∈ S5, p.Prime := by
  simp only [S5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S5_range : ∀ p ∈ S5, 319932919 ≤ p ∧ p ≤ 319935151 := by decide +kernel

theorem V5_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S5, ∀ r ∈ R43, p % r ≠ n r % r := V5

/-- E1-17 R_43# chain, step 5: every even N with 319935151 < N < 639865838 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step5 (N : ℕ) (hN : Even N) (h1 : 319935151 < N) (h2 : N < 639865838) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S5, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S5_prime p hp, by have := S5_range p hp; omega⟩
  have := lemmaC_list R43 S5 R43prime hS V5 319932919 319935151 S5_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V5
#print axioms LB12.step5
