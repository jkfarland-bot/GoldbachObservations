import LB13S43.K48P0

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain step 48, residue-cached SWAR-leaf certificate (chkH). -/

namespace LB13
open LB12


theorem S48_prime : ∀ p ∈ S48, p.Prime := by
  simp only [S48, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S48_range : ∀ p ∈ S48, 2814139597389806306693 ≤ p ∧ p ≤ 2814139597389806313127 := by decide +kernel

theorem V48_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ S48, ∀ r ∈ R43, p % r ≠ n r % r := V48

/-- E1-17 R_43# chain, step 48: every even N with 2814139597389806313127 < N < 5628279194779612613386 has a prime p, N/2 < p < N, gcd(N - p, 43#) = 1. -/
theorem step48 (N : ℕ) (hN : Even N) (h1 : 2814139597389806313127 < N) (h2 : N < 5628279194779612613386) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have hS : ∀ p ∈ S48, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S48_prime p hp, by have := S48_range p hp; omega⟩
  have := lemmaC_list R43 S48 R43prime hS V48 2814139597389806306693 2814139597389806313127 S48_range N hN h1 (by omega)
  rwa [R43prod] at this

end LB13

#print axioms LB13.V48
#print axioms LB13.step48
