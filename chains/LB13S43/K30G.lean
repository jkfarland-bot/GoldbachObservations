import LB13S43.K30P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 30, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S30_prime : ∀ p ∈ S30, p.Prime := by
  simp only [S30, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S30_range : ∀ p ∈ S30, 10735090627254061 ≤ p ∧ p ≤ 10735090627258301 := by decide +kernel

theorem V30_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S30, ∀ r ∈ R43, p % r ≠ n r % r := V30

/-- E1-17 R_43# chain, step 30: every even N with 10735090627258301 < N < 21470181254508122 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step30 (N : ℕ) (hN : Even N) (h1 : 10735090627258301 < N) (h2 : N < 21470181254508122) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S30, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S30_prime p hp, by have := S30_range p hp; omega⟩
  have := lemmaC_list R43 S30 R43prime hS V30 10735090627254061 10735090627258301 S30_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V30
#print axioms LB13.step30
