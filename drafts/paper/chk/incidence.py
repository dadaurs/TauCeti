# checks the inequality of unit A4 on M = prod Z/p^nu, p=2,3
import itertools,sys
def run(p,nu,mu):
    els=list(itertools.product(*[range(p**a) for a in nu]))
    n0=[i for i,a in enumerate(nu) if a>0]
    r=sum(1 for m in mu if m>0)
    zero=tuple(0 for _ in nu)
    def smul(c,x): return tuple(c*a%p**e for a,e in zip(x,nu))
    def add(x,y): return tuple((a+b)%p**e for a,b,e in zip(x,y,nu))
    pk=[set(smul(p**k,x) for x in els) for k in range(max(nu)+3)]
    import math
    ln=lambda s: round(math.log(len(s),p))
    d=len(n0)-r
    if d<0: return 0
    # subspaces of M/pM of dim d, given by spans
    seen=set();cnt=0
    reps=list(itertools.product(range(p),repeat=len(nu)))
    for gens in itertools.combinations(reps,d):
        P=set(pk[1])
        for g in gens:
            P=set(add(x,smul(c,g)) for x in P for c in range(p))
        if ln(P)!=ln(els)-r: continue
        fz=frozenset(P)
        if fz in seen: continue
        seen.add(fz);cnt+=1
        # length P/p^k P
        ok1=ln(P)==sum(m-1 for m in mu if m>0)
        for k in range(max(max(mu),max(nu))+2):
            pkP=set(smul(p**k,x) for x in P)
            if ln(P)-ln(pkP) < sum(min(k,max(m-1,0)) for m in mu): ok1=False
        ok2=True
        for k in range(max(max(mu),max(nu))+2):
            Q=[x for x in P if smul(p**k,x) in (pk[k+1] if k+1<len(pk) else {zero})]
            lhs=sum(min(k,max(m-1,0)) for m in mu)+sum(max(v-k,0) for v in nu)+len(n0)
            rhs=sum(mu)+sum(1 for v in nu if v>k)+ln(Q)-ln(pk[1])
            if lhs>rhs: ok2=False
        assert ok1==ok2,(p,nu,mu,gens)
    return cnt
tot=0
for p in (2,3):
  for nu in [(2,1),(1,1),(2,2),(1,1,1),(2,1,1),(3,1),(3,),(2,2,1)] :
    if p==3 and sum(nu)>4: continue
    s=sum(nu)
    for mu in itertools.product(range(s+1),repeat=3):
      if sum(mu)==s: tot+=run(p,nu,mu)
print("ok",tot)
