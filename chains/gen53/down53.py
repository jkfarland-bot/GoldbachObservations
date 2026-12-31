# Downward chain below step 1 of sets53.txt for R_53# (same recipe as LB-13's 43# chain, gen/downchain.py):
# D_j = the K smallest primes above hi_(j-1)/2, K minimal (step 5) universal under the 'look' search. Writes down53.txt.
import sys, os, bisect
GEN = os.path.dirname(os.path.abspath(__file__))
sys.argv = ['x']
exec(open(os.path.join(GEN, 'search53.py')).read())
def primes_upto(n):
    b = bytearray([1]) * (n + 1); b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]: b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]
P = primes_upto(20000000)
def minK(t, K0=60, K1=400, step=5):
    for K in range(K0, K1, step):
        i = bisect.bisect_right(P, t); S = P[i:i + K]
        if S[0] <= 53 or S[-1] >= 2 * S[0]: return None
        try: tree, st = search(S, H['look'])
        except Exception: continue
        return K, S, st
fn = os.path.join(GEN, 'down53.txt')
prev = open(fn).read().splitlines() if os.path.exists(fn) else []
hi = max(getset(1)); j = 0
for i in range(0, len(prev), 2):  # resume after the sets already found
    j += 1; hi = max(map(int, prev[i + 1].split()[1:]))
out = open(fn, 'a')
while True:
    r = minK(hi // 2)
    if r is None: print('stop at hi', hi, flush=True); break
    K, S, st = r; j += 1
    assert 2 * min(S) > hi and max(S) < 2 * min(S)
    out.write('step %d K %d lo %d hi %d\nset1 %s\n' % (j, K, min(S), max(S), ' '.join(map(str, S)))); out.flush()
    print(j, K, min(S), max(S), st, flush=True)
    hi = max(S)
