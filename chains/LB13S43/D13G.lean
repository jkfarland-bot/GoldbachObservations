import LB13S43.D13P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D13 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD13_prime : ∀ p ∈ SD13, p.Prime := by
  simp only [SD13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD13_range : ∀ p ∈ SD13, 3389 ≤ p ∧ p ≤ 4111 := by decide +kernel

theorem VD13_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD13, ∀ r ∈ R43, p % r ≠ n r % r := VD13

/-- E1-17 R_43# downward chain, step D13: every even N with 4111 < N < 6778 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD13 (N : ℕ) (hN : Even N) (h1 : 4111 < N) (h2 : N < 6778) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD13, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD13_prime p hp, by have := SD13_range p hp; omega⟩
  have := lemmaC_list R43 SD13 R43prime hS VD13 3389 4111 SD13_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD13
#print axioms LB13.stepD13
