import itertools, random, sys
p=3
def run(lam):
    mods=[p**l for l in lam]; Q=list(itertools.product(*[range(m) for m in mods])); d=sum(lam); zero=(0,)*len(lam)
    add=lambda x,y:tuple((a+b)%m for a,b,m in zip(x,y,mods)); sm=lambda c,x:tuple(c*a%m for a,m in zip(x,mods))
    idx={}; 
    for i,l in enumerate(lam):
        for m in range(l): idx[(i,m)]=len(idx)
    def val(a,m):
        v=0
        while a%p==0: a//=p; v+=1
        return v
    def level(x): return min(val(a,m) for a,m in zip(x,mods) if a)
    def sym(x):
        l=level(x); r=[0]*d
        for i,(a,m) in enumerate(zip(x,mods)):
            if a and val(a,m)==l: r[idx[(i,l)]]=(a//p**l)%p
        return r
    def det(M):
        M=[r[:] for r in M]; D=1; n=len(M)
        for c in range(n):
            q=next((r for r in range(c,n) if M[r][c]%p),None)
            if q is None: return 0
            if q!=c: M[c],M[q]=M[q],M[c]; D=-D
            D=D*M[c][c]%p; inv=pow(M[c][c],-1,p)
            for r in range(c+1,n):
                f=M[r][c]*inv%p
                M[r]=[(a-f*b)%p for a,b in zip(M[r],M[c])]
        return D%p
    span=lambda S,x: frozenset(add(s,sm(c,x)) for s in S for c in range(p))
    def minimal(S): # subgroups T>S of index p, with generator
        seen={}
        for x in Q:
            if x not in S and sm(p,x) in S:
                T=span(S,x)
                seen.setdefault(T,x)
        return list(seen.items())
    flags=[]
    def rec(ch,gens):
        if len(gens)==d: flags.append((tuple(ch),tuple(gens))); return
        for T,x in minimal(ch[-1]): rec(ch+[T],gens+[x])
    rec([frozenset([zero])],[])
    def iota(f):
        ch,g=f; rows=[]
        for i,x in enumerate(g):
            best=max((add(x,s) for s in ch[i]),key=level); rows.append(sym(best))
        return det(rows)
    I=[iota(f) for f in flags]; assert all(I)
    byk={}; bad=0; n=0
    for a,(ch,g) in enumerate(flags):
        for j in range(1,d): byk.setdefault((j,ch[:j]+ch[j+1:]),[]).append(a)
    for (j,_),L in byk.items():
        for a in L:
            for b in L:
                if a==b: continue
                ch,g=flags[a]; ch2,g2=flags[b]; S=ch[j-1]
                # g[j-1]^g[j] = c g2[j-1]^g2[j] in P=ch[j+1]/S : write g's in basis g2
                def co(x):
                    for u in range(p):
                        for v in range(p):
                            if add(x,sm(-u,g2[j-1])) and add(add(x,sm(-u,g2[j-1])),sm(-v,g2[j])) in S: return u,v
                u,v=co(g[j-1]); s,t=co(g[j]); c=(u*t-v*s)%p
                n+=1; bad+= (I[a]-c*I[b])%p!=0
    # later generators are common representatives only if equal; compare via same generators for other steps
    return len(flags),n,bad
for lam in [(2,1),(1,1),(2,1,1),(2,2),(3,1),(1,1,1)]:
    print(lam,run(lam)); sys.stdout.flush()
