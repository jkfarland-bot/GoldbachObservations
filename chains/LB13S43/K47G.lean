import LB13S43.K47P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 47, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S47_prime : ∀ p ∈ S47, p.Prime := by
  simp only [S47, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S47_range : ∀ p ∈ S47, 1407069798694903156579 ≤ p ∧ p ≤ 1407069798694903162201 := by decide +kernel

theorem V47_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S47, ∀ r ∈ R43, p % r ≠ n r % r := V47

/-- E1-17 R_43# chain, step 47: every even N with 1407069798694903162201 < N < 2814139597389806313158 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step47 (N : ℕ) (hN : Even N) (h1 : 1407069798694903162201 < N) (h2 : N < 2814139597389806313158) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S47, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S47_prime p hp, by have := S47_range p hp; omega⟩
  have := lemmaC_list R43 S47 R43prime hS V47 1407069798694903156579 1407069798694903162201 S47_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V47
#print axioms LB13.step47
