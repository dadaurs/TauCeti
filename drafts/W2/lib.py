D='/tmp/claude-0/s/646376591868/scratchpad/W2/'
Q=D+'final/TauCeti/Algebra/Category/ModuleCat/FiniteProjective/Descent/'
H='''/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

'''
def sub(s,prs):
    for x,y in prs:
        assert s.count(x)>=1,x
        s=s.replace(x,y)
    return s
def body(f,a,b):
    s=open(D+'ren_'+f+'.txt').read()
    i=s.index(a); return s[i:s.index(b,i)]
