import LB14S53.Chain53_5
import LB14S53.E6G
import LB14S53.E7G
import LB14S53.E8G
import LB14S53.E9G
import LB14S53.E10G
import LB14S53.E11G
import LB14S53.E12G
import LB14S53.E13G
import LB14S53.E14G
import LB14S53.E15G
import LB14S53.E16G
import LB14S53.E17G
import LB14S53.E18G

/-! LB-15, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# chain, steps 1-5 (LB-12/13/14) and 6-18 (LB-15). -/

namespace LB13
open LB12

/-- E1-19 R_53# through step 18: every even N with 2e7 <= N <= 4638034167133 has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem chain53_18 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 4638034167133) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  rcases le_or_gt N 639840876 with h | h
  · exact chain53_5 N hN h1 h
  rcases le_or_gt N 1279674513 with h | h
  · exact e19step6 N hN (by omega) (by omega)
  rcases le_or_gt N 2559343441 with h | h
  · exact e19step7 N hN (by omega) (by omega)
  rcases le_or_gt N 5118682005 with h | h
  · exact e19step8 N hN (by omega) (by omega)
  rcases le_or_gt N 10237357765 with h | h
  · exact e19step9 N hN (by omega) (by omega)
  rcases le_or_gt N 19767110881 with h | h
  · exact e19step10 N hN (by omega) (by omega)
  rcases le_or_gt N 38560091545 with h | h
  · exact e19step11 N hN (by omega) (by omega)
  rcases le_or_gt N 75612984645 with h | h
  · exact e19step12 N hN (by omega) (by omega)
  rcases le_or_gt N 149086904965 with h | h
  · exact e19step13 N hN (by omega) (by omega)
  rcases le_or_gt N 295574094501 with h | h
  · exact e19step14 N hN (by omega) (by omega)
  rcases le_or_gt N 586814555877 with h | h
  · exact e19step15 N hN (by omega) (by omega)
  rcases le_or_gt N 1167048073737 with h | h
  · exact e19step16 N hN (by omega) (by omega)
  rcases le_or_gt N 2325684956413 with h | h
  · exact e19step17 N hN (by omega) (by omega)
  exact e19step18 N hN (by omega) (by omega)

end LB13

#print axioms LB13.chain53_18
