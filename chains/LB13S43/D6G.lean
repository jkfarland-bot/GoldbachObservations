import LB13S43.D6P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D6 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD6_prime : ∀ p ∈ SD6, p.Prime := by
  simp only [SD6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD6_range : ∀ p ∈ SD6, 313961 ≤ p ∧ p ≤ 315377 := by decide +kernel

theorem VD6_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD6, ∀ r ∈ R43, p % r ≠ n r % r := VD6

/-- E1-17 R_43# downward chain, step D6: every even N with 315377 < N < 627922 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD6 (N : ℕ) (hN : Even N) (h1 : 315377 < N) (h2 : N < 627922) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD6, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD6_prime p hp, by have := SD6_range p hp; omega⟩
  have := lemmaC_list R43 SD6 R43prime hS VD6 313961 315377 SD6_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD6
#print axioms LB13.stepD6
