import LB13S43.K44P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 44, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S44_prime : ∀ p ∈ S44, p.Prime := by
  simp only [S44, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S44_range : ∀ p ∈ S44, 175883724836862899729 ≤ p ∧ p ≤ 175883724836862906959 := by decide +kernel

theorem V44_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S44, ∀ r ∈ R43, p % r ≠ n r % r := V44

/-- E1-17 R_43# chain, step 44: every even N with 175883724836862906959 < N < 351767449673725799458 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step44 (N : ℕ) (hN : Even N) (h1 : 175883724836862906959 < N) (h2 : N < 351767449673725799458) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S44, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S44_prime p hp, by have := S44_range p hp; omega⟩
  have := lemmaC_list R43 S44 R43prime hS V44 175883724836862899729 175883724836862906959 S44_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V44
#print axioms LB13.step44
