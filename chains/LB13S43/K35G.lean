import LB13S43.K35P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 35, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S35_prime : ∀ p ∈ S35, p.Prime := by
  simp only [S35, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S35_range : ∀ p ∈ S35, 343522900072002631 ≤ p ∧ p ≤ 343522900072008431 := by decide +kernel

theorem V35_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S35, ∀ r ∈ R43, p % r ≠ n r % r := V35

/-- E1-17 R_43# chain, step 35: every even N with 343522900072008431 < N < 687045800144005262 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step35 (N : ℕ) (hN : Even N) (h1 : 343522900072008431 < N) (h2 : N < 687045800144005262) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S35, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S35_prime p hp, by have := S35_range p hp; omega⟩
  have := lemmaC_list R43 S35 R43prime hS V35 343522900072002631 343522900072008431 S35_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V35
#print axioms LB13.step35
