import LB13S43.K24P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 24, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S24_prime : ∀ p ∈ S24, p.Prime := by
  simp only [S24, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S24_range : ∀ p ∈ S24, 167735791054939 ≤ p ∧ p ≤ 167735791058573 := by decide +kernel

theorem V24_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S24, ∀ r ∈ R43, p % r ≠ n r % r := V24

/-- E1-17 R_43# chain, step 24: every even N with 167735791058573 < N < 335471582109878 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step24 (N : ℕ) (hN : Even N) (h1 : 167735791058573 < N) (h2 : N < 335471582109878) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S24, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S24_prime p hp, by have := S24_range p hp; omega⟩
  have := lemmaC_list R43 S24 R43prime hS V24 167735791054939 167735791058573 S24_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V24
#print axioms LB13.step24
