import LB12S43.K9P0
import LB12S43.K9P1

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 9, SWAR-leaf certificate (chkG). -/

namespace LB12

set_option maxHeartbeats 0 in
theorem V9 : Univ (filt S9 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V9_3_1
  · exact Or.inr V9_3_2

theorem S9_prime : ∀ p ∈ S9, p.Prime := by
  simp only [S9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S9_range : ∀ p ∈ S9, 5118892843 ≤ p ∧ p ≤ 5118895217 := by decide +kernel

theorem V9_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S9, ∀ r ∈ R43, p % r ≠ n r % r := V9

/-- E1-17 R_43# chain, step 9: every even N with 5118895217 < N < 10237785686 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step9 (N : ℕ) (hN : Even N) (h1 : 5118895217 < N) (h2 : N < 10237785686) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S9, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S9_prime p hp, by have := S9_range p hp; omega⟩
  have := lemmaC_list R43 S9 R43prime hS V9 5118892843 5118895217 S9_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB12

#print axioms LB12.V9
#print axioms LB12.step9
