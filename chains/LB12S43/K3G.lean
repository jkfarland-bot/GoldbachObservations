import LB12S43.K3P0

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 3, SWAR-leaf certificate (chkG). -/

namespace LB12


theorem S3_prime : ∀ p ∈ S3, p.Prime := by
  simp only [S3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S3_range : ∀ p ∈ S3, 79984937 ≤ p ∧ p ≤ 79986919 := by decide +kernel

theorem V3_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S3, ∀ r ∈ R43, p % r ≠ n r % r := V3

/-- E1-17 R_43# chain, step 3: every even N with 79986919 < N < 159969874 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step3 (N : ℕ) (hN : Even N) (h1 : 79986919 < N) (h2 : N < 159969874) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S3, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S3_prime p hp, by have := S3_range p hp; omega⟩
  have := lemmaC_list R43 S3 R43prime hS V3 79984937 79986919 S3_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V3
#print axioms LB12.step3
