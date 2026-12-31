import LB13S43.K29P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 29, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S29_prime : ∀ p ∈ S29, p.Prime := by
  simp only [S29, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S29_range : ∀ p ∈ S29, 5367545313629153 ≤ p ∧ p ≤ 5367545313633103 := by decide +kernel

theorem V29_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S29, ∀ r ∈ R43, p % r ≠ n r % r := V29

/-- E1-17 R_43# chain, step 29: every even N with 5367545313633103 < N < 10735090627258306 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step29 (N : ℕ) (hN : Even N) (h1 : 5367545313633103 < N) (h2 : N < 10735090627258306) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S29, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S29_prime p hp, by have := S29_range p hp; omega⟩
  have := lemmaC_list R43 S29 R43prime hS V29 5367545313629153 5367545313633103 S29_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V29
#print axioms LB13.step29
