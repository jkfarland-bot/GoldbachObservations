import LB13S43.D15P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D15 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD15_prime : ∀ p ∈ SD15, p.Prime := by
  simp only [SD15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD15_range : ∀ p ∈ SD15, 1373 ≤ p ∧ p ≤ 2039 := by decide +kernel

theorem VD15_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD15, ∀ r ∈ R43, p % r ≠ n r % r := VD15

/-- E1-17 R_43# downward chain, step D15: every even N with 2039 < N < 2746 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD15 (N : ℕ) (hN : Even N) (h1 : 2039 < N) (h2 : N < 2746) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD15, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD15_prime p hp, by have := SD15_range p hp; omega⟩
  have := lemmaC_list R43 SD15 R43prime hS VD15 1373 2039 SD15_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD15
#print axioms LB13.stepD15
