import LB13S43.K45P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 45, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S45_prime : ∀ p ∈ S45, p.Prime := by
  simp only [S45, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S45_range : ∀ p ∈ S45, 351767449673725793189 ≤ p ∧ p ≤ 351767449673725799209 := by decide +kernel

theorem V45_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S45, ∀ r ∈ R43, p % r ≠ n r % r := V45

/-- E1-17 R_43# chain, step 45: every even N with 351767449673725799209 < N < 703534899347451586378 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step45 (N : ℕ) (hN : Even N) (h1 : 351767449673725799209 < N) (h2 : N < 703534899347451586378) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S45, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S45_prime p hp, by have := S45_range p hp; omega⟩
  have := lemmaC_list R43 S45 R43prime hS V45 351767449673725793189 351767449673725799209 S45_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V45
#print axioms LB13.step45
