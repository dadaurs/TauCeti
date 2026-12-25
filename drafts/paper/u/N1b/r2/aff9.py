D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('''    refine (M.restrict_restrict (d k) g₁ rfl h₁ m').trans
      (Eq.trans ?_ (M.restrict_restrict (d l) g₂ rfl h₂ m').symm)
    simp only [H]
''','''    have hw : (perfectPoints p Y).map (d k ≫ g₁) z = w :=
      (Functor.map_comp_apply _ _ _ z).trans h₁
    exact (M.restrict_restrict_of_comp_eq rfl rfl h₁ hw m').trans
      (M.restrict_restrict_of_comp_eq H.symm rfl h₂ hw m').symm
''')
open(f,'w').write(s)
