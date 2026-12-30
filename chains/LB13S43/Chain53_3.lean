import LB12S43.E1G
import LB13S43.E2G
import LB13S43.E3G

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain, steps 1 (LB-12) and 2-3 (LB-13) combined. -/

namespace LB13
open LB12

/-- E1-19 R_53# through step 3: every even N with 2e7 <= N <= 159964700 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem chain53_3 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 159964700) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  rcases lt_or_ge N 39994677 with h | h
  · exact e19step1 N hN (by omega) (by omega)
  rcases lt_or_ge N 79984741 with h' | h'
  · exact e19step2 N hN (by omega) (by omega)
  · exact e19step3 N hN (by omega) (by omega)

end LB13

#print axioms LB13.chain53_3
