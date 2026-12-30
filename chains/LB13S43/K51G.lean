import LB13S43.K51P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 51, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S51_prime : ∀ p ∈ S51, p.Prime := by
  simp only [S51, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S51_range : ∀ p ∈ S51, 22513116779118450410087 ≤ p ∧ p ≤ 22513116779118450416579 := by decide +kernel

theorem V51_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S51, ∀ r ∈ R43, p % r ≠ n r % r := V51

/-- E1-17 R_43# chain, step 51: every even N with 22513116779118450416579 < N < 45026233558236900820174 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step51 (N : ℕ) (hN : Even N) (h1 : 22513116779118450416579 < N) (h2 : N < 45026233558236900820174) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S51, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S51_prime p hp, by have := S51_range p hp; omega⟩
  have := lemmaC_list R43 S51 R43prime hS V51 22513116779118450410087 22513116779118450416579 S51_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V51
#print axioms LB13.step51
