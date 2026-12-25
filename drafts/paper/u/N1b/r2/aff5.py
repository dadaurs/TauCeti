D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('(IsAffineOpen.fromSpec_top _)','IsAffineOpen.fromSpec_top')
rep('((IsAffineOpen.fromSpec_top.trans','(IsAffineOpen.fromSpec_top.trans') if '((IsAffineOpen.fromSpec_top.trans' in s else None
rep('(le_top : W k ≤ T)','(show W k ≤ T from le_top (α := (Spec B.obj).Opens))')
rep('(fun _ ↦ le_top) hW.ge','(fun _ ↦ le_top (α := (Spec B.obj).Opens)) hW.ge')
rep('''        rw [Scheme.Hom.comp_preimage]
        exact (U k).property.fromSpec_preimage_self.ge)
''','''        rw [Scheme.Hom.comp_preimage _ (Spec.map g.hom)]
        exact (U k).property.fromSpec_preimage_self.ge)
''')
open(f,'w').write(s)
