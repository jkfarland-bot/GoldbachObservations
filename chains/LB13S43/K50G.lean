import LB13S43.K50P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 50, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S50_prime : ∀ p ∈ S50, p.Prime := by
  simp only [S50, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S50_range : ∀ p ∈ S50, 11256558389559225208303 ≤ p ∧ p ≤ 11256558389559225214429 := by decide +kernel

theorem V50_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S50, ∀ r ∈ R43, p % r ≠ n r % r := V50

/-- E1-17 R_43# chain, step 50: every even N with 11256558389559225214429 < N < 22513116779118450416606 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step50 (N : ℕ) (hN : Even N) (h1 : 11256558389559225214429 < N) (h2 : N < 22513116779118450416606) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S50, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S50_prime p hp, by have := S50_range p hp; omega⟩
  have := lemmaC_list R43 S50 R43prime hS V50 11256558389559225208303 11256558389559225214429 S50_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V50
#print axioms LB13.step50
