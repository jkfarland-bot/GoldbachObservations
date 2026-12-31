import LB13S43.K39P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 39, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S39_prime : ∀ p ∈ S39, p.Prime := by
  simp only [S39, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S39_range : ∀ p ∈ S39, 5496366401151970801 ≤ p ∧ p ≤ 5496366401151977311 := by decide +kernel

theorem V39_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S39, ∀ r ∈ R43, p % r ≠ n r % r := V39

/-- E1-17 R_43# chain, step 39: every even N with 5496366401151977311 < N < 10992732802303941602 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step39 (N : ℕ) (hN : Even N) (h1 : 5496366401151977311 < N) (h2 : N < 10992732802303941602) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S39, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S39_prime p hp, by have := S39_range p hp; omega⟩
  have := lemmaC_list R43 S39 R43prime hS V39 5496366401151970801 5496366401151977311 S39_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V39
#print axioms LB13.step39
