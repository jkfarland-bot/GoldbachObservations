import LB13S43.D14P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D14 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD14_prime : ∀ p ∈ SD14, p.Prime := by
  simp only [SD14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD14_range : ∀ p ∈ SD14, 2063 ≤ p ∧ p ≤ 2741 := by decide +kernel

theorem VD14_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD14, ∀ r ∈ R43, p % r ≠ n r % r := VD14

/-- E1-17 R_43# downward chain, step D14: every even N with 2741 < N < 4126 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD14 (N : ℕ) (hN : Even N) (h1 : 2741 < N) (h2 : N < 4126) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD14, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD14_prime p hp, by have := SD14_range p hp; omega⟩
  have := lemmaC_list R43 SD14 R43prime hS VD14 2063 2741 SD14_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD14
#print axioms LB13.stepD14
