import LB13S43.D8P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D8 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD8_prime : ∀ p ∈ SD8, p.Prime := by
  simp only [SD8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD8_range : ∀ p ∈ SD8, 79531 ≤ p ∧ p ≤ 80627 := by decide +kernel

theorem VD8_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD8, ∀ r ∈ R43, p % r ≠ n r % r := VD8

/-- E1-17 R_43# downward chain, step D8: every even N with 80627 < N < 159062 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD8 (N : ℕ) (hN : Even N) (h1 : 80627 < N) (h2 : N < 159062) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD8, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD8_prime p hp, by have := SD8_range p hp; omega⟩
  have := lemmaC_list R43 SD8 R43prime hS VD8 79531 80627 SD8_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD8
#print axioms LB13.stepD8
