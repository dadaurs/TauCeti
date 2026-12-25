#!/usr/bin/env python3
"""flow.py files...: rewrap too long lines inside doc comments (/-- -/ and /-! -/)."""
import sys,re
def flow(s):
    L=s.split('\n'); i=0; inside=False
    while i<len(L):
        l=L[i]
        st=l.lstrip()
        if st.startswith('/--') or st.startswith('/-!'): inside=True
        if inside and len(l)>100:
            cut=l.rfind(' ',0,101)
            # keep code spans whole
            while l[:cut].count('`')%2==1: cut=l.rfind(' ',0,cut)
            head,tail=l[:cut],l[cut+1:]
            ind=re.match(r'\s*',l).group(0)
            if st.startswith('* '): ind+='  '
            L[i]=head
            nxt=L[i+1] if i+1<len(L) else ''
            closed=l.rstrip().endswith('-/')
            if not closed and nxt.strip() and not nxt.lstrip().startswith(('* ','#','-/')) :
                L[i+1]=ind+tail+' '+nxt.lstrip()
            else: L.insert(i+1,ind+tail)
        if l.rstrip().endswith('-/'): inside = False if len(l)<=100 else True
        i+=1
    return '\n'.join(L)
for f in sys.argv[1:]:
    s=open(f).read(); t=flow(s)
    if s!=t: open(f,'w').write(t); print('flowed',f)
