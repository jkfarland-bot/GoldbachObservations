import LB13S43.K36P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 36, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S36_prime : ∀ p ∈ S36, p.Prime := by
  simp only [S36, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S36_range : ∀ p ∈ S36, 687045800144000593 ≤ p ∧ p ≤ 687045800144005259 := by decide +kernel

theorem V36_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S36, ∀ r ∈ R43, p % r ≠ n r % r := V36

/-- E1-17 R_43# chain, step 36: every even N with 687045800144005259 < N < 1374091600288001186 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step36 (N : ℕ) (hN : Even N) (h1 : 687045800144005259 < N) (h2 : N < 1374091600288001186) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S36, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S36_prime p hp, by have := S36_range p hp; omega⟩
  have := lemmaC_list R43 S36 R43prime hS V36 687045800144000593 687045800144005259 S36_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V36
#print axioms LB13.step36
