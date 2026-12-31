import LB13S43.K40P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 40, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S40_prime : ∀ p ∈ S40, p.Prime := by
  simp only [S40, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S40_range : ∀ p ∈ S40, 10992732802303936309 ≤ p ∧ p ≤ 10992732802303941541 := by decide +kernel

theorem V40_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S40, ∀ r ∈ R43, p % r ≠ n r % r := V40

/-- E1-17 R_43# chain, step 40: every even N with 10992732802303941541 < N < 21985465604607872618 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step40 (N : ℕ) (hN : Even N) (h1 : 10992732802303941541 < N) (h2 : N < 21985465604607872618) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S40, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S40_prime p hp, by have := S40_range p hp; omega⟩
  have := lemmaC_list R43 S40 R43prime hS V40 10992732802303936309 10992732802303941541 S40_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V40
#print axioms LB13.step40
