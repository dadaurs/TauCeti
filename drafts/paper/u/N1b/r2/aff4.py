D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('rw [← h, F.map_hom_inv_id_apply]','''
    rw [← h, ← Functor.map_comp_apply, e.hom_inv_id, Functor.map_id_apply]''')
rep('y = x := by \n','y = x := by\n')
rep('''  · rw [(e (W k)).eq_symm_apply, he]
''','''  · rw [(e (W k)).eq_symm_apply]
    exact iff_of_eq (congrArg (· = s k) (he V (W k) (hWV k) t).symm)
''')
rep('(map_perfectSectionsMap_fromSpec h)\n  -- `B`','(map_perfectSectionsMap_fromSpec (p := p) h)\n  -- `B`')
rep('''((U k).property.fromSpec ≫ Spec.map g.hom)
        (Scheme.Hom.comp_preimage _ _ _ ▸ (U k).property.fromSpec_preimage_self.ge)
''','''((U k).property.fromSpec ≫ Spec.map g.hom) (by
        rw [Scheme.Hom.comp_preimage]
        exact (U k).property.fromSpec_preimage_self.ge)
''')
open(f,'w').write(s)
