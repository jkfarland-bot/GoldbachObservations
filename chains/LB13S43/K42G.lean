import LB13S43.K42P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 42, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S42_prime : ∀ p ∈ S42, p.Prime := by
  simp only [S42, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S42_range : ∀ p ∈ S42, 43970931209215729337 ≤ p ∧ p ≤ 43970931209215735303 := by decide +kernel

theorem V42_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S42, ∀ r ∈ R43, p % r ≠ n r % r := V42

/-- E1-17 R_43# chain, step 42: every even N with 43970931209215735303 < N < 87941862418431458674 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step42 (N : ℕ) (hN : Even N) (h1 : 43970931209215735303 < N) (h2 : N < 87941862418431458674) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S42, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S42_prime p hp, by have := S42_range p hp; omega⟩
  have := lemmaC_list R43 S42 R43prime hS V42 43970931209215729337 43970931209215735303 S42_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V42
#print axioms LB13.step42
