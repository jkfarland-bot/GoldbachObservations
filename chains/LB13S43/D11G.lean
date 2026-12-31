import LB13S43.D11P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D11 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD11_prime : ∀ p ∈ SD11, p.Prime := by
  simp only [SD11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD11_range : ∀ p ∈ SD11, 10831 ≤ p ∧ p ≤ 11777 := by decide +kernel

theorem VD11_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD11, ∀ r ∈ R43, p % r ≠ n r % r := VD11

/-- E1-17 R_43# downward chain, step D11: every even N with 11777 < N < 21662 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD11 (N : ℕ) (hN : Even N) (h1 : 11777 < N) (h2 : N < 21662) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD11, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD11_prime p hp, by have := SD11_range p hp; omega⟩
  have := lemmaC_list R43 SD11 R43prime hS VD11 10831 11777 SD11_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD11
#print axioms LB13.stepD11
