# LB-13: candidate prime factors for Mathlib `primality` (cert := .search { factors := [...] }): every prime factor > 2^30
# of p - 1, recursively of q - 1 for such q (sympy factorint; the hints are only tried as divisors, Lean certifies everything).
import sympy
def hints(S,bound=1<<30):
    out=set(); todo=list(S); seen=set()
    while todo:
        n=todo.pop()
        if n in seen: continue
        seen.add(n)
        for q in sympy.factorint(n-1):
            if q>bound and q not in out: out.add(q); todo.append(q)
    return sorted(out)
