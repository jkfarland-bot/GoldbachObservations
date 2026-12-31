import LB12S43.K12P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 12, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S12_prime : ∀ p ∈ S12, p.Prime := by
  simp only [S12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S12_range : ∀ p ∈ S12, 40951123943 ≤ p ∧ p ≤ 40951126717 := by decide +kernel

theorem V12_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S12, ∀ r ∈ R43, p % r ≠ n r % r := V12

/-- E1-17 R_43# chain, step 12: every even N with 40951126717 < N < 81902247886 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step12 (N : ℕ) (hN : Even N) (h1 : 40951126717 < N) (h2 : N < 81902247886) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S12, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S12_prime p hp, by have := S12_range p hp; omega⟩
  have := lemmaC_list R43 S12 R43prime hS V12 40951123943 40951126717 S12_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V12
#print axioms LB12.step12
