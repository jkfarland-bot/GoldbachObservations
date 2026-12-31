import LB13S43.K18P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 18, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S18_prime : ∀ p ∈ S18, p.Prime := by
  simp only [S18, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S18_range : ∀ p ∈ S18, 2620871738899 ≤ p ∧ p ≤ 2620871741951 := by decide +kernel

theorem V18_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S18, ∀ r ∈ R43, p % r ≠ n r % r := V18

/-- E1-17 R_43# chain, step 18: every even N with 2620871741951 < N < 5241743477798 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step18 (N : ℕ) (hN : Even N) (h1 : 2620871741951 < N) (h2 : N < 5241743477798) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S18, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S18_prime p hp, by have := S18_range p hp; omega⟩
  have := lemmaC_list R43 S18 R43prime hS V18 2620871738899 2620871741951 S18_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V18
#print axioms LB13.step18
