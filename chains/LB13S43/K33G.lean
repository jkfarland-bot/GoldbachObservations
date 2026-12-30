import LB13S43.K33P0
import LB13S43.K33P1

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 33, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12

set_option maxHeartbeats 0 in
theorem V33 : Univ (filt S33 []) (rsOf R43 []) := by
  apply branch_univ _ _ 3 (by decide +kernel) (by decide) (by decide +kernel)
  intro a ha
  interval_cases a
  · exact Or.inl (by decide +kernel)
  · exact Or.inr V33_3_1
  · exact Or.inr V33_3_2

theorem S33_prime : ∀ p ∈ S33, p.Prime := by
  simp only [S33, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S33_range : ∀ p ∈ S33, 85880725018004801 ≤ p ∧ p ≤ 85880725018008727 := by decide +kernel

theorem V33_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S33, ∀ r ∈ R43, p % r ≠ n r % r := V33

/-- E1-17 R_43# chain, step 33: every even N with 85880725018008727 < N < 171761450036009602 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step33 (N : ℕ) (hN : Even N) (h1 : 85880725018008727 < N) (h2 : N < 171761450036009602) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S33, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S33_prime p hp, by have := S33_range p hp; omega⟩
  have := lemmaC_list R43 S33 R43prime hS V33 85880725018004801 85880725018008727 S33_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V33
#print axioms LB13.step33
