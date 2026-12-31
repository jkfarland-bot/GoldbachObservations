import LB13S43.Chain53_3
import LB14S53.E4G
import LB14S53.E5G

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain, steps 1 (LB-12), 2-3 (LB-13) and 4-5 (LB-14) combined. -/

namespace LB13
open LB12

/-- E1-19 R_53# through step 5: every even N with 2e7 <= N <= 639840876 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem chain53_5 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 639840876) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  rcases lt_or_ge N 159964700 with h | h
  · exact chain53_3 N hN h1 (by omega)
  rcases lt_or_ge N 319923022 with h' | h'
  · exact e19step4 N hN (by omega) (by omega)
  · exact e19step5 N hN (by omega) (by omega)

end LB13

#print axioms LB13.chain53_5
