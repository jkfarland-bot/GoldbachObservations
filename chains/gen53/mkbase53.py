# Write LB14S53/Base53.lean: the finite base 4 <= N <= 1663 of R_53# (template: LB-13 base.tmpl for 43#).
import os, sys
GEN = os.path.dirname(os.path.abspath(__file__)); B = sys.argv[1] if len(sys.argv) > 1 else os.path.join(GEN, '..', 'LB14S53') + '/'
TOP = int(open(os.path.join(GEN, 'down53.txt')).read().splitlines()[-2].split()[-1])
P = [p for p in range(2, TOP + 1) if all(p % d for d in range(2, int(p ** .5) + 1))]
E = [10,16,22,26,28,34,36,40,46,50,52,56,58,64,66,70,76,78,82,86,88,92,94,96,100,106,112,116,118,122,124,136]
M = 32589158477190044730
from math import gcd
ex = [N for N in range(4, TOP + 1, 2) if not any(N < 2 * p < 2 * N and gcd(N - p, M) == 1 for p in P)]
assert ex == E, ex
T = open(os.path.join(GEN, 'base.tmpl')).read()
open(B + 'Base53.lean', 'w').write(T.replace('@E@', ', '.join(map(str, E))).replace('@P@', ', '.join(map(str, P))).replace('@TOP1@', str(TOP + 1)).replace('@TOP@', str(TOP)))
print(TOP, len(P))
