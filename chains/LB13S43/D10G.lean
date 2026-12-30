import LB13S43.D10P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D10 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD10_prime : ∀ p ∈ SD10, p.Prime := by
  simp only [SD10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD10_range : ∀ p ∈ SD10, 20707 ≤ p ∧ p ≤ 21647 := by decide +kernel

theorem VD10_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD10, ∀ r ∈ R43, p % r ≠ n r % r := VD10

/-- E1-17 R_43# downward chain, step D10: every even N with 21647 < N < 41414 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD10 (N : ℕ) (hN : Even N) (h1 : 21647 < N) (h2 : N < 41414) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD10, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD10_prime p hp, by have := SD10_range p hp; omega⟩
  have := lemmaC_list R43 SD10 R43prime hS VD10 20707 21647 SD10_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD10
#print axioms LB13.stepD10
