import LB13S43.K46P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 46, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S46_prime : ∀ p ∈ S46, p.Prime := by
  simp only [S46, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S46_range : ∀ p ∈ S46, 703534899347451581147 ≤ p ∧ p ≤ 703534899347451586319 := by decide +kernel

theorem V46_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S46, ∀ r ∈ R43, p % r ≠ n r % r := V46

/-- E1-17 R_43# chain, step 46: every even N with 703534899347451586319 < N < 1407069798694903162294 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step46 (N : ℕ) (hN : Even N) (h1 : 703534899347451586319 < N) (h2 : N < 1407069798694903162294) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S46, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S46_prime p hp, by have := S46_range p hp; omega⟩
  have := lemmaC_list R43 S46 R43prime hS V46 703534899347451581147 703534899347451586319 S46_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V46
#print axioms LB13.step46
