D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('perfectSections p _ (U k)','perfectSections p (Spec K.obj) (U k)')
rep('  refine forall_congr\' fun k ↦ ?_\n  stop\n','  refine forall_congr\' fun k ↦ ?_\n')
rep('  refine ((M.bijective_restrict_iso_hom t (y','  stop\n  refine ((M.bijective_restrict_iso_hom t (y')
open(f,'w').write(s)
