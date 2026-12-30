import LB13S43.D7P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D7 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD7_prime : ∀ p ∈ SD7, p.Prime := by
  simp only [SD7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD7_range : ∀ p ∈ SD7, 157721 ≤ p ∧ p ≤ 159059 := by decide +kernel

theorem VD7_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD7, ∀ r ∈ R43, p % r ≠ n r % r := VD7

/-- E1-17 R_43# downward chain, step D7: every even N with 159059 < N < 315442 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD7 (N : ℕ) (hN : Even N) (h1 : 159059 < N) (h2 : N < 315442) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD7, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD7_prime p hp, by have := SD7_range p hp; omega⟩
  have := lemmaC_list R43 SD7 R43prime hS VD7 157721 159059 SD7_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD7
#print axioms LB13.stepD7
