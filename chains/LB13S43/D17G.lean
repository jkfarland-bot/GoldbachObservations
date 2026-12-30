import LB13S43.D17P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D17 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD17_prime : ∀ p ∈ SD17, p.Prime := by
  simp only [SD17, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD17_range : ∀ p ∈ SD17, 839 ≤ p ∧ p ≤ 1483 := by decide +kernel

theorem VD17_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD17, ∀ r ∈ R43, p % r ≠ n r % r := VD17

/-- E1-17 R_43# downward chain, step D17: every even N with 1483 < N < 1678 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD17 (N : ℕ) (hN : Even N) (h1 : 1483 < N) (h2 : N < 1678) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD17, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD17_prime p hp, by have := SD17_range p hp; omega⟩
  have := lemmaC_list R43 SD17 R43prime hS VD17 839 1483 SD17_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD17
#print axioms LB13.stepD17
