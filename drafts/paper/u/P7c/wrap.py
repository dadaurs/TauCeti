import sys,textwrap,re
for f in sys.argv[1:]:
    L=open(f).read().split('\n'); out=[]; i=0; com=False
    while i<len(L):
        # paragraph inside a doc comment
        l=L[i]
        if '/--' in l or '/-!' in l: com=True
        if com:
            j=i
            while j<len(L) and L[j].strip() and '-/' not in L[j] and (j==i or not L[j].startswith('* ')): j+=1
            if j<len(L) and '-/' in L[j] and L[j].strip()!='-/': j+=1
            j=max(j,i+1); P=L[i:j]
            if any(len(x)>100 for x in P):
                ind='  ' if P[0].startswith('* ') else ''
                P=textwrap.wrap(' '.join(x.strip() for x in P),100,subsequent_indent=ind,break_long_words=False,break_on_hyphens=False)
            out+=P; i=j
            if any('-/' in x for x in P): com=False
        else: out.append(l); i+=1
    open(f,'w').write('\n'.join(out))
