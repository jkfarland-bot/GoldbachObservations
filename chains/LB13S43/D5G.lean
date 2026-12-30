import LB13S43.D5P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D5 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD5_prime : ∀ p ∈ SD5, p.Prime := by
  simp only [SD5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD5_range : ∀ p ∈ SD5, 626477 ≤ p ∧ p ≤ 627901 := by decide +kernel

theorem VD5_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD5, ∀ r ∈ R43, p % r ≠ n r % r := VD5

/-- E1-17 R_43# downward chain, step D5: every even N with 627901 < N < 1252954 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD5 (N : ℕ) (hN : Even N) (h1 : 627901 < N) (h2 : N < 1252954) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD5, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD5_prime p hp, by have := SD5_range p hp; omega⟩
  have := lemmaC_list R43 SD5 R43prime hS VD5 626477 627901 SD5_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD5
#print axioms LB13.stepD5
