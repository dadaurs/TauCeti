import sys,re
for f in sys.argv[1:]:
    L=open(f).read().split('\n'); st=None
    for i,l in enumerate(L+['x']):
        if re.match(r'^(@\[|private |theorem |lemma |def |noncomputable |abbrev |instance |/--|/-!|end|section|variable|include|omit|namespace|x)',l):
            if st is not None:
                n=i-st[0]-1
                if n>30: print(f,st[0]+1,n,st[1][:60])
            st=(i,l) if re.match(r'^(private |theorem |lemma |def |noncomputable )',l) else None
