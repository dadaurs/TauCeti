D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('comp_preimage _ (Spec.map g.hom)','comp_preimage (U k).property.fromSpec (Spec.map g.hom)')
rep('        trace_state\n','')
rep('  refine forall_congr\' fun k ↦ ?_\n  rw [restrict_pullback]\n','  refine forall_congr\' fun k ↦ ?_\n  stop\n  rw [restrict_pullback]\n')
open(f,'w').write(s)
