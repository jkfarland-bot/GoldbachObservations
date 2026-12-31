import LB13S43.D9P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D9 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD9_prime : ∀ p ∈ SD9, p.Prime := by
  simp only [SD9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD9_range : ∀ p ∈ SD9, 40343 ≤ p ∧ p ≤ 41389 := by decide +kernel

theorem VD9_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD9, ∀ r ∈ R43, p % r ≠ n r % r := VD9

/-- E1-17 R_43# downward chain, step D9: every even N with 41389 < N < 80686 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD9 (N : ℕ) (hN : Even N) (h1 : 41389 < N) (h2 : N < 80686) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD9, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD9_prime p hp, by have := SD9_range p hp; omega⟩
  have := lemmaC_list R43 SD9 R43prime hS VD9 40343 41389 SD9_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD9
#print axioms LB13.stepD9
