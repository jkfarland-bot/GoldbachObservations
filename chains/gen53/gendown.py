# chains/gen53/gendown.py: gen.py for the downward chain (down53.txt); names F<k>, SF<k>, SCF<k>, VF<k>, stepF<k>. usage: python3 gendown.py k filebudget declbudget [outdir]
# LB-14 gen7 (copy of LB-13 gen6, own paths, primality hints as gen4): LB-12 gen53 (E1-19 R_53#) with the residue-cached leaf checker chkH (LB13S43.C53); names E<k>, T<k>, W<k>, e19step<k>.
# Modules: LB14S53/E<k>D, E<k>P<i>, E<k>G (namespace LB13, as LB-13).  usage: gen7.py k filebudget declbudget
import sys, os
GEN=os.path.dirname(os.path.abspath(__file__))
argv=sys.argv[1:]; sys.argv=['x']
exec(open(os.path.join(GEN,'search53.py')).read())
k=int(argv[0]); FB=float(argv[1]); DB=float(argv[2])
B=argv[3] if len(argv)>3 else os.path.join(GEN,'..','LB14S53')+'/'
_d=open(os.path.join(GEN,'down53.txt')).read().splitlines()
S=list(map(int,_d[2*(k-1)+1].split()[1:])); assert _d[2*(k-1)].startswith('step %d '%k)
M=masks(S); tree,st=search(S,H['look'])
def work(t,U,rs):
    u=pc(U)
    if t[0]=='L': return u*len(rs)+8*len(rs)
    r=t[1]; rest=[x for x in rs if x!=r]
    return u*r+u+r+sum(work(c,U&~M[r][a],rest) for a,c in enumerate(t[2]) if c is not None)
def lit(t,U,rs):
    if t[0]=='L':
        ms=[max(pc(U&m) for m in M[r]) for r in rs]; assert sum(ms)<pc(U)
        return '.leaf [%s]'%', '.join(map(str,ms))
    r=t[1]; rest=[x for x in rs if x!=r]
    return '.node %d [%s]'%(r,', '.join('.leaf []' if c is None else lit(c,U&~M[r][a],rest) for a,c in enumerate(t[2])))
def pstr(path): return '[' + ', '.join('(%d, %d)'%ra for ra in path) + ']'
def name(path): return 'VF%d'%k + ''.join('_%d_%d'%ra for ra in reversed(path))
def stmt(path): return 'Univ (filt SF%d %s) (rsOf R53 %s)'%(k,pstr(path),pstr(path))
def branch(nm,path,r,t):
    lines=[('  · exact Or.inl (by decide +kernel)' if c is None else '  · exact Or.inr %s'%name([(r,a)]+path)) for a,c in enumerate(t[2])]
    return ('set_option maxHeartbeats 0 in\ntheorem %s : %s := by\n  apply branch_univ _ _ %d (by decide +kernel) (by decide) (by decide +kernel)\n'
            '  intro a ha\n  interval_cases a\n%s\n'%(nm,stmt(path),r,'\n'.join(lines)))
def emit(t,U,rs,path,out,cnt):
    w=work(t,U,rs); nm=name(path)
    if w<=DB or t[0]=='L':
        out.append('noncomputable def C%s : Cert2 := %s\n'%(nm,lit(t,U,rs)))
        out.append('set_option maxHeartbeats 0 in\n/-- %d units, %d elements. -/\ntheorem %s : %s :=\n'
                   '  chkH_univ53 SCF%d SF%d SCF%d_map SCF%d_good %s C%s (by decide +kernel)\n'%(w,pc(U),nm,stmt(path),k,k,k,k,pstr(path),nm))
        cnt[0]+=1; return
    r=t[1]; rest=[x for x in rs if x!=r]
    for a,c in enumerate(t[2]):
        if c is not None: emit(c,U&~M[r][a],rest,[(r,a)]+path,out,cnt)
    out.append(branch(nm,path,r,t))
roots=[]; glue=[]
def split(t,U,rs,path):
    w=work(t,U,rs)
    if w<=FB or t[0]=='L': roots.append((w,t,U,rs,path)); return
    r=t[1]; rest=[x for x in rs if x!=r]
    for a,c in enumerate(t[2]):
        if c is not None: split(c,U&~M[r][a],rest,[(r,a)]+path)
    glue.append(branch(name(path),path,r,t))
split(tree,(1<<len(S))-1,list(R),[])
bins=[]
for it in sorted(roots,key=lambda x:-x[0]):
    for b in bins:
        if b[0]+it[0]<=FB: b[0]+=it[0]; b[1].append(it); break
    else: bins.append([it[0],[it]])
hdr='/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides. E1-19 R_53# downward chain step D%d (chains/gen53/down53.txt), residue-cached SWAR-leaf certificate (chkH). -/\n'%k
lo,hi=min(S),max(S)
OFF=[sum(R[:j]) for j in range(len(R))]
def Q(p): return sum(1<<(16*(OFF[j]+p%r)) for j,r in enumerate(R))
open(B+'F%dD.lean'%k,'w').write('import LB13S43.C53\n\n'+hdr+'\nnamespace LB13\nopen LB12\n\ndef SF%d : List ℕ := [%s]\n\n/-- residue cache: (p, pkA R53 [p]). -/\ndef SCF%d : List (ℕ × ℕ) := [%s]\n\ntheorem SCF%d_map : SCF%d.map Prod.fst = SF%d := by decide +kernel\n\ntheorem SCF%d_good : Good R53 SCF%d := goodB_sound _ _ (by decide +kernel)\n\nend LB13\n'%(k,', '.join(map(str,S)),k,', '.join('(%d, %d)'%(p,Q(p)) for p in S),k,k,k,k,k))
info=[]
for i,(w,items) in enumerate(bins):
    out=[]; cnt=[0]
    for (wi,t,U,rs,path) in items: emit(t,U,rs,path,out,cnt)
    open(B+'F%dP%d.lean'%(k,i),'w').write('import LB14S53.F%dD\n\n'%k+hdr+'\nnamespace LB13\nopen LB12\n\n'+'\n'.join(out)+'\nend LB13\n')
    info.append('F%dP%d work %d roots %d decls %d'%(k,i,w,len(items),cnt[0]))
exec(open(os.path.join(GEN,'hints.py')).read())
HT=hints(S) if hi>10**18 else []
pr='refine ⟨%s⟩ <;> primality'%', '.join(['?_']*len(S)) + ('' if not HT else ' (cert := .search { factors := [%s] })'%', '.join(map(str,HT)))
tail='''
theorem SF%(k)d_prime : ∀ p ∈ SF%(k)d, p.Prime := by
  simp only [SF%(k)d, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  %(pr)s

theorem SF%(k)d_range : ∀ p ∈ SF%(k)d, %(lo)d ≤ p ∧ p ≤ %(hi)d := by decide +kernel

theorem VF%(k)d_explicit : ∀ n : ℕ → ℕ, ∃ p ∈ SF%(k)d, ∀ r ∈ R53, p %% r ≠ n r %% r := VF%(k)d

/-- E1-19 R_53# chain, step %(k)d: every even N with %(hi)d < N < %(lo2)d has a prime p, N/2 < p < N, gcd(N - p, 53#) = 1. -/
theorem stepF%(k)d (N : ℕ) (hN : Even N) (h1 : %(hi)d < N) (h2 : N < %(lo2)d) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 32589158477190044730 := by
  have hS : ∀ p ∈ SF%(k)d, p.Prime ∧ p ≠ 2 := fun p hp => ⟨SF%(k)d_prime p hp, by have := SF%(k)d_range p hp; omega⟩
  have := lemmaC_list R53 SF%(k)d R53prime hS VF%(k)d %(lo)d %(hi)d SF%(k)d_range N hN h1 (by omega)
  rwa [R53prod] at this
'''%dict(k=k,pr=pr,lo=lo,hi=hi,lo2=2*lo)
open(B+'F%dG.lean'%k,'w').write(''.join('import LB14S53.F%dP%d\n'%(k,i) for i in range(len(bins)))+'\n'+hdr+'\nnamespace LB13\nopen LB12\n\n'+'\n'.join(glue)+tail+'\nend LB13\n\n#print axioms LB13.VF%d\n#print axioms LB13.stepF%d\n'%(k,k))
sys.stderr.write('step %d |S| %d lo %d hi %d tree %s total %d\n'%(k,len(S),lo,hi,st,work(tree,(1<<len(S))-1,list(R)))+'\n'.join(info)+'\nglue nodes %d\n'%len(glue))
