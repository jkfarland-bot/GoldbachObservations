import LB13S43.D2P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# downward chain step D2 (lean/LB-13/down43.txt), residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem SD2_prime : ∀ p ∈ SD2, p.Prime := by
  simp only [SD2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem SD2_range : ∀ p ∈ SD2, 5000881 ≤ p ∧ p ≤ 5002457 := by decide +kernel

theorem VD2_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SD2, ∀ r ∈ R43, p % r ≠ n r % r := VD2

/-- E1-17 R_43# downward chain, step D2: every even N with 5002457 < N < 10001762 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem stepD2 (N : ℕ) (hN : Even N) (h1 : 5002457 < N) (h2 : N < 10001762) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ SD2, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SD2_prime p hp, by have := SD2_range p hp; omega⟩
  have := lemmaC_list R43 SD2 R43prime hS VD2 5000881 5002457 SD2_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.VD2
#print axioms LB13.stepD2
