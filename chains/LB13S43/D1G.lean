import LB13S43.D1P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D1 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD1_prime : ∀ p ∈ SD1, p.Prime := by
  simp only [SD1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD1_range : ∀ p ∈ SD1, 10000019 ≤ p ∧ p ≤ 10001759 := by decide +kernel

theorem VD1_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD1, ∀ r ∈ R43, p % r ≠ n r % r := VD1

/-- E1-17 R_43# downward chain, step D1: every even N with 10001759 < N < 20000038 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD1 (N : ℕ) (hN : Even N) (h1 : 10001759 < N) (h2 : N < 20000038) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD1, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD1_prime p hp, by have := SD1_range p hp; omega⟩
  have := lemmaC_list R43 SD1 R43prime hS VD1 10000019 10001759 SD1_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD1
#print axioms LB13.stepD1
