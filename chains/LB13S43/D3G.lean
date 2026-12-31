import LB13S43.D3P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D3 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD3_prime : ∀ p ∈ SD3, p.Prime := by
  simp only [SD3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD3_range : ∀ p ∈ SD3, 2501243 ≤ p ∧ p ≤ 2502649 := by decide +kernel

theorem VD3_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD3, ∀ r ∈ R43, p % r ≠ n r % r := VD3

/-- E1-17 R_43# downward chain, step D3: every even N with 2502649 < N < 5002486 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD3 (N : ℕ) (hN : Even N) (h1 : 2502649 < N) (h2 : N < 5002486) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD3, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD3_prime p hp, by have := SD3_range p hp; omega⟩
  have := lemmaC_list R43 SD3 R43prime hS VD3 2501243 2502649 SD3_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD3
#print axioms LB13.stepD3
