import LB13S43.D4P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D4 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD4_prime : ∀ p ∈ SD4, p.Prime := by
  simp only [SD4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD4_range : ∀ p ∈ SD4, 1251329 ≤ p ∧ p ≤ 1252913 := by decide +kernel

theorem VD4_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD4, ∀ r ∈ R43, p % r ≠ n r % r := VD4

/-- E1-17 R_43# downward chain, step D4: every even N with 1252913 < N < 2502658 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD4 (N : ℕ) (hN : Even N) (h1 : 1252913 < N) (h2 : N < 2502658) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD4, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD4_prime p hp, by have := SD4_range p hp; omega⟩
  have := lemmaC_list R43 SD4 R43prime hS VD4 1251329 1252913 SD4_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD4
#print axioms LB13.stepD4
