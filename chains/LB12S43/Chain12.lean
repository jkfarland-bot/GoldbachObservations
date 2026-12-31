import LB12S43.K1G
import LB12S43.K2G
import LB12S43.K3G
import LB12S43.K4G
import LB12S43.K5G
import LB12S43.K6G
import LB12S43.K7G
import LB12S43.K8G
import LB12S43.K9G
import LB12S43.K10G
import LB12S43.K11G
import LB12S43.K12G

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43# chain, steps 1..12 combined. -/

namespace LB12

/-- E1-17 (R1), the R_43# chain through step 12: every even N with 2e7 <= N <= 81902247884 has a prime p with N/2 < p < N and gcd(N - p, 43#) = 1. -/
theorem chain43_12 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 81902247884) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  rcases lt_or_ge N 39995674 with h1 | h1
  · exact step1 N hN (by omega) h1
  rcases lt_or_ge N 79986926 with h2 | h2
  · exact step2 N hN (by omega) h2
  rcases lt_or_ge N 159969874 with h3 | h3
  · exact step3 N hN (by omega) h3
  rcases lt_or_ge N 319935178 with h4 | h4
  · exact step4 N hN (by omega) h4
  rcases lt_or_ge N 639865838 with h5 | h5
  · exact step5 N hN (by omega) h5
  rcases lt_or_ge N 1279727194 with h6 | h6
  · exact step6 N hN (by omega) h6
  rcases lt_or_ge N 2559450046 with h7 | h7
  · exact step7 N hN (by omega) h7
  rcases lt_or_ge N 5118895234 with h8 | h8
  · exact step8 N hN (by omega) h8
  rcases lt_or_ge N 10237785686 with h9 | h9
  · exact step9 N hN (by omega) h9
  rcases lt_or_ge N 20475566198 with h10 | h10
  · exact step10 N hN (by omega) h10
  rcases lt_or_ge N 40951126738 with h11 | h11
  · exact step11 N hN (by omega) h11
  exact step12 N hN (by omega) (by omega)

end LB12

#print axioms LB12.chain43_12
