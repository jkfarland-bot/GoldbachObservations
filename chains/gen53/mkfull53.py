# Write LB14S53/Chain53_<K>.lean (chain53_18 + steps 19..K) and LB14S53/Full53.lean (downward chain F1..F20, Base53,
# and the full R_53# theorem e19_53 up to the top of step K). Bounds are read from the generated E<k>G / F<k>G files.
# usage: python3 mkfull53.py K [dir]
import os, re, sys
GEN = os.path.dirname(os.path.abspath(__file__))
K = int(sys.argv[1]); D = sys.argv[2] if len(sys.argv) > 2 else os.path.join(GEN, '..', 'LB14S53') + '/'
M = '32589158477190044730'
def bounds(f, nm):
    s = open(D + f).read()
    m = re.search(r'theorem %s \(N : ℕ\) \(hN : Even N\) \(h1 : (\d+) < N\) \(h2 : N < (\d+)\)' % nm, s)
    return int(m.group(1)), int(m.group(2))
st = {k: bounds('E%dG.lean' % k, 'e19step%d' % k) for k in range(19, K + 1)}
prev = 4638034167133
for k in range(19, K + 1):
    assert st[k][0] <= prev, (k, st[k], prev)   # step k starts at or below the previous top
    prev = st[k][1] - 1
top = prev
L = ['import LB14S53.Chain53_18'] + ['import LB14S53.E%dG' % k for k in range(19, K + 1)]
L += ['', '/-! v22 run15h_1229 (chains/gen53/mkfull53.py). E1-19 R_53# chain, steps 1-18 (LB-12..LB-16) and 19-%d (chains/gen53). -/' % K, '',
      'namespace LB13', 'open LB12', '',
      '/-- E1-19 R_53# through step %d: every even N with 2e7 <= N <= %d has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/' % (K, top),
      'theorem chain53_%d (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ %d) :' % (K, top),
      '    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) %s := by' % M,
      '  rcases le_or_gt N 4638034167133 with h | h',
      '  · exact chain53_18 N hN h1 h']
for k in range(19, K):
    L += ['  rcases le_or_gt N %d with h | h' % (st[k][1] - 1), '  · exact e19step%d N hN (by omega) (by omega)' % k]
L += ['  exact e19step%d N hN (by omega) (by omega)' % K, '', 'end LB13', '', '#print axioms LB13.chain53_%d' % K]
open(D + 'Chain53_%d.lean' % K, 'w').write('\n'.join(L) + '\n')
# downward chain
nd = len(open(os.path.join(GEN, 'down53.txt')).read().splitlines()) // 2
sd = {j: bounds('F%dG.lean' % j, 'stepF%d' % j) for j in range(1, nd + 1)}
assert sd[1][1] >= 20000000, sd[1]
for j in range(2, nd + 1): assert sd[j][1] > sd[j - 1][0], j
base = sd[nd][0]
dn = []
for j in range(nd, 1, -1):
    dn += ['  rcases lt_or_ge N %d with h%d | h%d' % (sd[j][1], j, j), '  · exact stepF%d N hN (by omega) h%d' % (j, j)]
dn += ['  exact stepF1 N hN (by omega) (by omega)']
F = ['import LB14S53.Chain53_%d' % K] + ['import LB14S53.F%dG' % j for j in range(1, nd + 1)] + ['import LB14S53.Base53', '',
     '/-! v22 run15h_1229 (chains/gen53/mkfull53.py). E1-19 THEOREM R_53#, finite part: chain steps 1-%d, downward chain F1-F%d, base. -/' % (K, nd), '',
     'namespace LB13', 'open LB12', '',
     '/-- the downward chain: %d < N < 2e7. -/' % base,
     'theorem down53 (N : ℕ) (hN : Even N) (h1 : %d < N) (h2 : N < 20000000) :' % base,
     '    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) %s := by' % M] + dn + ['',
     '/-- E1-19 for 53#, every even N from 4 to %d: a prime p with N/2 < p < N and gcd(N - p, 53#) = 1 exists iff N is not in E_53#. -/' % top,
     'theorem e19_53 (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) (hT : N ≤ %d) :' % top,
     '    (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) %s) ↔ N ∉ E53 := by' % M,
     '  constructor',
     '  · intro h hE; exact base53_neg N hE h',
     '  · intro hE',
     '    rcases le_or_gt N %d with h | h' % base,
     '    · exact base53_pos N hN h4 h hE',
     '    rcases lt_or_ge N 20000000 with h\' | h\'',
     '    · exact down53 N hN h h\'',
     '    · exact chain53_%d N hN h\' hT' % K, '', 'end LB13', '',
     '#print axioms LB13.down53', '#print axioms LB13.e19_53']
open(D + 'Full53.lean', 'w').write('\n'.join(F) + '\n')
print('chain53_%d top' % K, top, 'base', base)
