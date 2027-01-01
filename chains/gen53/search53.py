# LB-11: dynamic-branching certificate search for universality of a chain set (43# chain).
import re,sys,time,os
src=open(os.path.join(GEN,'sets53.txt')).read().splitlines()
def getset(k):
    for i,l in enumerate(src):
        if l.startswith('step %d '%k): return list(map(int,src[i+1].split()[1:]))
R=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def masks(S):
    M={r:[0]*r for r in R}
    for i,p in enumerate(S):
        for r in R: M[r][p%r]|=1<<i
    return M
pc=int.bit_count
def search(S,heur,limit=10**7):
    M=masks(S); stats=dict(nodes=0,leaves=0,work=0)
    def node(U,rs,depth):
        stats['nodes']+=1
        u=pc(U)
        if u==0: raise Exception('not universal')
        mc={r:max(pc(U&m) for m in M[r]) for r in rs}
        stats['work']+=u*len(rs)
        if sum(mc.values())<u: stats['leaves']+=1; return ('L',)
        # choose coordinate
        r=heur(U,rs,mc,M)
        rest=[x for x in rs if x!=r]
        ch=[]
        for a in range(r):
            V=U&~M[r][a]
            if V==U: ch.append(None); continue   # empty class: skipped (dominated)
            ch.append(node(V,rest,depth+1))
        return ('B',r,ch)
    t=time.time(); tree=node((1<<len(S))-1,list(R),0)
    stats['time']=round(time.time()-t,1); return tree,stats
H={
 'static':lambda U,rs,mc,M: rs[0],
 'maxcls':lambda U,rs,mc,M: max(rs,key=lambda r:(mc[r],-r)),
 'maxcls_ratio':lambda U,rs,mc,M: max(rs,key=lambda r:mc[r]*r),
 'small':lambda U,rs,mc,M: min(rs),
 'large':lambda U,rs,mc,M: max(rs),
}

def look(U,rs,mc,M):
    # 1-step lookahead: for each candidate r, sum over children of excess (bound - size + 1, if >= 0)
    best=None
    for r in rs:
        rest=[x for x in rs if x!=r]; score=0
        for a in range(r):
            V=U&~M[r][a]
            if V==U: continue
            v=pc(V); b=sum(max(pc(V&m) for m in M[x]) for x in rest)
            if b>=v: score+=1+ (b-v)
        key=(score,r)
        if best is None or key<best[0]: best=(key,r)
    return best[1]
H['look']=look
def look2(U,rs,mc,M):
    best=None
    for r in rs:
        rest=[x for x in rs if x!=r]; score=0
        for a in range(r):
            V=U&~M[r][a]
            if V==U: continue
            v=pc(V); b=sum(max(pc(V&m) for m in M[x]) for x in rest)
            if b>=v: score+=1
        key=(score,r)
        if best is None or key<best[0]: best=(key,r)
    return best[1]
H['look2']=look2

if __name__=='__main__' and len(sys.argv)>2:
    k=int(sys.argv[1]); S=getset(k)
    for h in sys.argv[2:]:
        tree,st=search(S,H[h]); print(k,len(S),h,st,flush=True)
