import LB13S43.D16P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D16 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD16_prime : ∀ p ∈ SD16, p.Prime := by
  simp only [SD16, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD16_range : ∀ p ∈ SD16, 1021 ≤ p ∧ p ≤ 1663 := by decide +kernel

theorem VD16_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD16, ∀ r ∈ R43, p % r ≠ n r % r := VD16

/-- E1-17 R_43# downward chain, step D16: every even N with 1663 < N < 2042 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD16 (N : ℕ) (hN : Even N) (h1 : 1663 < N) (h2 : N < 2042) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD16, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD16_prime p hp, by have := SD16_range p hp; omega⟩
  have := lemmaC_list R43 SD16 R43prime hS VD16 1021 1663 SD16_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD16
#print axioms LB13.stepD16
