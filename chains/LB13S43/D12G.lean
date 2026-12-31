import LB13S43.D12P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D12 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD12_prime : ∀ p ∈ SD12, p.Prime := by
  simp only [SD12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD12_range : ∀ p ∈ SD12, 5897 ≤ p ∧ p ≤ 6761 := by decide +kernel

theorem VD12_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD12, ∀ r ∈ R43, p % r ≠ n r % r := VD12

/-- E1-17 R_43# downward chain, step D12: every even N with 6761 < N < 11794 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD12 (N : ℕ) (hN : Even N) (h1 : 6761 < N) (h2 : N < 11794) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD12, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD12_prime p hp, by have := SD12_range p hp; omega⟩
  have := lemmaC_list R43 SD12 R43prime hS VD12 5897 6761 SD12_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD12
#print axioms LB13.stepD12
