import LB13S43.K38P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 38, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S38_prime : ∀ p ∈ S38, p.Prime := by
  simp only [S38, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S38_range : ∀ p ∈ S38, 2748183200575988657 ≤ p ∧ p ≤ 2748183200575993723 := by decide +kernel

theorem V38_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S38, ∀ r ∈ R43, p % r ≠ n r % r := V38

/-- E1-17 R_43# chain, step 38: every even N with 2748183200575993723 < N < 5496366401151977314 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step38 (N : ℕ) (hN : Even N) (h1 : 2748183200575993723 < N) (h2 : N < 5496366401151977314) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S38, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S38_prime p hp, by have := S38_range p hp; omega⟩
  have := lemmaC_list R43 S38 R43prime hS V38 2748183200575988657 2748183200575993723 S38_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V38
#print axioms LB13.step38
