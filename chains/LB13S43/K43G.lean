import LB13S43.K43P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 43, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S43_prime : ∀ p ∈ S43, p.Prime := by
  simp only [S43, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S43_range : ∀ p ∈ S43, 87941862418431453493 ≤ p ∧ p ≤ 87941862418431458659 := by decide +kernel

theorem V43_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S43, ∀ r ∈ R43, p % r ≠ n r % r := V43

/-- E1-17 R_43# chain, step 43: every even N with 87941862418431458659 < N < 175883724836862906986 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step43 (N : ℕ) (hN : Even N) (h1 : 87941862418431458659 < N) (h2 : N < 175883724836862906986) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S43, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S43_prime p hp, by have := S43_range p hp; omega⟩
  have := lemmaC_list R43 S43 R43prime hS V43 87941862418431453493 87941862418431458659 S43_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V43
#print axioms LB13.step43
