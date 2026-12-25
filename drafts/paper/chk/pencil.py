import itertools
def test(q,N,n,flagdims):
    V=list(itertools.product(range(q),repeat=N))
    def span(g):
        S={(0,)*N}
        for v in g:
            if v not in S: S={tuple((a+c*b)%q for a,b in zip(s,v)) for s in S for c in range(q)}
        return frozenset(S)
    subs=lambda k:{span(c) for c in itertools.combinations(V[1:],k) if len(span(c))==q**k}
    dim=lambda S:{q**i:i for i in range(N+1)}[len(S)]
    E=[tuple(int(i==j) for j in range(N)) for i in range(N)]
    Fl=[span(E[:k]) for k in flagdims]
    G=subs(n); Hs=subs(n-1); cnt=0
    for a in itertools.product(*[range(min(n,k)+1) for k in flagdims]):
        X=[F for F in G if all(dim(F&W)>=b for W,b in zip(Fl,a))]
        assert X
        for F in X:
            for F2 in X:
                if F==F2: continue
                W=next(W for W in Fl+[frozenset(V)] if not (F2&W)<=F)
                v=next(iter((F2&W)-F))
                for H in Hs:
                    if H<=F and (F&F2)<=H:
                        u=next(iter(F-H))
                        for t in range(q):
                            Ft=span(list(H)+[tuple((x+t*y)%q for x,y in zip(u,v))]); assert all(dim(Ft&Z)>=b for Z,b in zip(Fl,a)); cnt+=1
                        Ft=span(list(H)+[v]); assert all(dim(Ft&Z)>=b for Z,b in zip(Fl,a)); assert dim(Ft&F2)>dim(F&F2)
    return cnt
print(test(2,4,2,[1,2,3]),test(3,3,2,[1,2]),test(2,4,3,[1,3]))
