import LB13S43.K49P0
import LB13S43.K49P1

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 49, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem V49 : Univ (filt S49 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V49_3_1
  · exact Or.inr V49_3_2

theorem S49_prime : ∀ p ∈ S49, p.Prime := by
  simp only [S49, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S49_range : ∀ p ∈ S49, 5628279194779612607227 ≤ p ∧ p ≤ 5628279194779612613353 := by decide +kernel

theorem V49_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S49, ∀ r ∈ R43, p % r ≠ n r % r := V49

/-- E1-17 R_43# chain, step 49: every even N with 5628279194779612613353 < N < 11256558389559225214454 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step49 (N : ℕ) (hN : Even N) (h1 : 5628279194779612613353 < N) (h2 : N < 11256558389559225214454) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S49, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S49_prime p hp, by have := S49_range p hp; omega⟩
  have := lemmaC_list R43 S49 R43prime hS V49 5628279194779612607227 5628279194779612613353 S49_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V49
#print axioms LB13.step49
