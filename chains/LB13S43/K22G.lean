import LB13S43.K22P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 22, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S22_prime : ∀ p ∈ S22, p.Prime := by
  simp only [S22, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S22_range : ∀ p ∈ S22, 41933947766611 ≤ p ∧ p ≤ 41933947770311 := by decide +kernel

theorem V22_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S22, ∀ r ∈ R43, p % r ≠ n r % r := V22

/-- E1-17 R_43# chain, step 22: every even N with 41933947770311 < N < 83867895533222 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step22 (N : ℕ) (hN : Even N) (h1 : 41933947770311 < N) (h2 : N < 83867895533222) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S22, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S22_prime p hp, by have := S22_range p hp; omega⟩
  have := lemmaC_list R43 S22 R43prime hS V22 41933947766611 41933947770311 S22_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V22
#print axioms LB13.step22
