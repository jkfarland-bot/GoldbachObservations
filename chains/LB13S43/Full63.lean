import LB12S43.Chain12
import LB13S43.K13G
import LB13S43.K14G
import LB13S43.K15G
import LB13S43.K16G
import LB13S43.K17G
import LB13S43.K18G
import LB13S43.K19G
import LB13S43.K20G
import LB13S43.K21G
import LB13S43.K22G
import LB13S43.K23G
import LB13S43.K24G
import LB13S43.K25G
import LB13S43.K26G
import LB13S43.K27G
import LB13S43.K28G
import LB13S43.K29G
import LB13S43.K30G
import LB13S43.K31G
import LB13S43.K32G
import LB13S43.K33G
import LB13S43.K34G
import LB13S43.K35G
import LB13S43.K36G
import LB13S43.K37G
import LB13S43.K38G
import LB13S43.K39G
import LB13S43.K40G
import LB13S43.K41G
import LB13S43.K42G
import LB13S43.K43G
import LB13S43.K44G
import LB13S43.K45G
import LB13S43.K46G
import LB13S43.K47G
import LB13S43.K48G
import LB13S43.K49G
import LB13S43.K50G
import LB13S43.K51G
import LB13S43.K52G
import LB13S43.K53G
import LB13S43.K54G
import LB13S43.K55G
import LB13S43.K56G
import LB13S43.K57G
import LB13S43.K58G
import LB13S43.K59G
import LB13S43.K60G
import LB13S43.K61G
import LB13S43.K62G
import LB13S43.K63G
import LB13S43.D1G
import LB13S43.D2G
import LB13S43.D3G
import LB13S43.D4G
import LB13S43.D5G
import LB13S43.D6G
import LB13S43.D7G
import LB13S43.D8G
import LB13S43.D9G
import LB13S43.D10G
import LB13S43.D11G
import LB13S43.D12G
import LB13S43.D13G
import LB13S43.D14G
import LB13S43.D15G
import LB13S43.D16G
import LB13S43.D17G
import LB13S43.Base

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43#: chain steps 1..63 (LB-12 steps 1-12, LB-13 13-63),
downward chain D1..D17 (LB-13/down43.txt) and the finite base, combined. -/

namespace LB13
open LB12

/-- the R_43# chain through step 63. -/
theorem chain43_63 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 184427452654538345699932640) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  rcases lt_or_ge N 81902247885 with h | h
  · exact chain43_12 N hN h1 (by omega)
  rcases lt_or_ge N 163804490054 with h13 | h13
  · exact step13 N hN (by omega) h13
  rcases lt_or_ge N 327608973446 with h14 | h14
  · exact step14 N hN (by omega) h14
  rcases lt_or_ge N 655217940526 with h15 | h15
  · exact step15 N hN (by omega) h15
  rcases lt_or_ge N 1310435874106 with h16 | h16
  · exact step16 N hN (by omega) h16
  rcases lt_or_ge N 2620871741998 with h17 | h17
  · exact step17 N hN (by omega) h17
  rcases lt_or_ge N 5241743477798 with h18 | h18
  · exact step18 N hN (by omega) h18
  rcases lt_or_ge N 10483486948262 with h19 | h19
  · exact step19 N hN (by omega) h19
  rcases lt_or_ge N 20966973889034 with h20 | h20
  · exact step20 N hN (by omega) h20
  rcases lt_or_ge N 41933947770322 with h21 | h21
  · exact step21 N hN (by omega) h21
  rcases lt_or_ge N 83867895533222 with h22 | h22
  · exact step22 N hN (by omega) h22
  rcases lt_or_ge N 167735791058578 with h23 | h23
  · exact step23 N hN (by omega) h23
  rcases lt_or_ge N 335471582109878 with h24 | h24
  · exact step24 N hN (by omega) h24
  rcases lt_or_ge N 670943164211786 with h25 | h25
  · exact step25 N hN (by omega) h25
  rcases lt_or_ge N 1341886328414582 with h26 | h26
  · exact step26 N hN (by omega) h26
  rcases lt_or_ge N 2683772656820362 with h27 | h27
  · exact step27 N hN (by omega) h27
  rcases lt_or_ge N 5367545313633134 with h28 | h28
  · exact step28 N hN (by omega) h28
  rcases lt_or_ge N 10735090627258306 with h29 | h29
  · exact step29 N hN (by omega) h29
  rcases lt_or_ge N 21470181254508122 with h30 | h30
  · exact step30 N hN (by omega) h30
  rcases lt_or_ge N 42940362509008498 with h31 | h31
  · exact step31 N hN (by omega) h31
  rcases lt_or_ge N 85880725018008742 with h32 | h32
  · exact step32 N hN (by omega) h32
  rcases lt_or_ge N 171761450036009602 with h33 | h33
  · exact step33 N hN (by omega) h33
  rcases lt_or_ge N 343522900072008526 with h34 | h34
  · exact step34 N hN (by omega) h34
  rcases lt_or_ge N 687045800144005262 with h35 | h35
  · exact step35 N hN (by omega) h35
  rcases lt_or_ge N 1374091600288001186 with h36 | h36
  · exact step36 N hN (by omega) h36
  rcases lt_or_ge N 2748183200575993738 with h37 | h37
  · exact step37 N hN (by omega) h37
  rcases lt_or_ge N 5496366401151977314 with h38 | h38
  · exact step38 N hN (by omega) h38
  rcases lt_or_ge N 10992732802303941602 with h39 | h39
  · exact step39 N hN (by omega) h39
  rcases lt_or_ge N 21985465604607872618 with h40 | h40
  · exact step40 N hN (by omega) h40
  rcases lt_or_ge N 43970931209215735346 with h41 | h41
  · exact step41 N hN (by omega) h41
  rcases lt_or_ge N 87941862418431458674 with h42 | h42
  · exact step42 N hN (by omega) h42
  rcases lt_or_ge N 175883724836862906986 with h43 | h43
  · exact step43 N hN (by omega) h43
  rcases lt_or_ge N 351767449673725799458 with h44 | h44
  · exact step44 N hN (by omega) h44
  rcases lt_or_ge N 703534899347451586378 with h45 | h45
  · exact step45 N hN (by omega) h45
  rcases lt_or_ge N 1407069798694903162294 with h46 | h46
  · exact step46 N hN (by omega) h46
  rcases lt_or_ge N 2814139597389806313158 with h47 | h47
  · exact step47 N hN (by omega) h47
  rcases lt_or_ge N 5628279194779612613386 with h48 | h48
  · exact step48 N hN (by omega) h48
  rcases lt_or_ge N 11256558389559225214454 with h49 | h49
  · exact step49 N hN (by omega) h49
  rcases lt_or_ge N 22513116779118450416606 with h50 | h50
  · exact step50 N hN (by omega) h50
  rcases lt_or_ge N 45026233558236900820174 with h51 | h51
  · exact step51 N hN (by omega) h51
  rcases lt_or_ge N 90052467116473801625918 with h52 | h52
  · exact step52 N hN (by omega) h52
  rcases lt_or_ge N 180104934232947603237038 with h53 | h53
  · exact step53 N hN (by omega) h53
  rcases lt_or_ge N 360209868465895206459586 with h54 | h54
  · exact step54 N hN (by omega) h54
  rcases lt_or_ge N 720419736931790412905398 with h55 | h55
  · exact step55 N hN (by omega) h55
  rcases lt_or_ge N 1440839473863580825794086 with h56 | h56
  · exact step56 N hN (by omega) h56
  rcases lt_or_ge N 2881678947727161651576926 with h57 | h57
  · exact step57 N hN (by omega) h57
  rcases lt_or_ge N 5763357895454323303136222 with h58 | h58
  · exact step58 N hN (by omega) h58
  rcases lt_or_ge N 11526715790908646606259706 with h59 | h59
  · exact step59 N hN (by omega) h59
  rcases lt_or_ge N 23053431581817293212502654 with h60 | h60
  · exact step60 N hN (by omega) h60
  rcases lt_or_ge N 46106863163634586424993282 with h61 | h61
  · exact step61 N hN (by omega) h61
  rcases lt_or_ge N 92213726327269172849972786 with h62 | h62
  · exact step62 N hN (by omega) h62
  exact step63 N hN (by omega) (by omega)

/-- the downward chain: 1483 < N < 2e7. -/
theorem down43 (N : ℕ) (hN : Even N) (h1 : 1483 < N) (h2 : N < 20000000) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  rcases lt_or_ge N 1678 with h17 | h17
  · exact stepD17 N hN (by omega) h17
  rcases lt_or_ge N 2042 with h16 | h16
  · exact stepD16 N hN (by omega) h16
  rcases lt_or_ge N 2746 with h15 | h15
  · exact stepD15 N hN (by omega) h15
  rcases lt_or_ge N 4126 with h14 | h14
  · exact stepD14 N hN (by omega) h14
  rcases lt_or_ge N 6778 with h13 | h13
  · exact stepD13 N hN (by omega) h13
  rcases lt_or_ge N 11794 with h12 | h12
  · exact stepD12 N hN (by omega) h12
  rcases lt_or_ge N 21662 with h11 | h11
  · exact stepD11 N hN (by omega) h11
  rcases lt_or_ge N 41414 with h10 | h10
  · exact stepD10 N hN (by omega) h10
  rcases lt_or_ge N 80686 with h9 | h9
  · exact stepD9 N hN (by omega) h9
  rcases lt_or_ge N 159062 with h8 | h8
  · exact stepD8 N hN (by omega) h8
  rcases lt_or_ge N 315442 with h7 | h7
  · exact stepD7 N hN (by omega) h7
  rcases lt_or_ge N 627922 with h6 | h6
  · exact stepD6 N hN (by omega) h6
  rcases lt_or_ge N 1252954 with h5 | h5
  · exact stepD5 N hN (by omega) h5
  rcases lt_or_ge N 2502658 with h4 | h4
  · exact stepD4 N hN (by omega) h4
  rcases lt_or_ge N 5002486 with h3 | h3
  · exact stepD3 N hN (by omega) h3
  rcases lt_or_ge N 10001762 with h2 | h2
  · exact stepD2 N hN (by omega) h2
  exact stepD1 N hN (by omega) (by omega)

/-- E1-17 (R1) for 43#, every even N from 4 to 184427452654538345699932640: a prime p with N/2 < p < N and gcd(N - p, 43#) = 1 exists iff N is not in E_43#. -/
theorem e17_43 (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) (hT : N ≤ 184427452654538345699932640) :
    (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030) ↔ N ∉ E43 := by
  constructor
  · intro h hE; exact base_neg N hE h
  · intro hE
    rcases le_or_gt N 1483 with h | h
    · exact base_pos N hN h4 h hE
    rcases lt_or_ge N 20000000 with h' | h'
    · exact down43 N hN h h'
    · exact chain43_63 N hN h' hT

end LB13

#print axioms LB13.chain43_63
#print axioms LB13.down43
#print axioms LB13.e17_43
