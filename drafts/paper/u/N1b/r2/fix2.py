D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
s=open(D+'AffineOpens.lean').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('''  exact hφ'


''','''  exact hφ'

''')
rep('''omit [Fact p.Prime] [Y.IsPerfect p] in
/-- A cover of `Spec K` by affine opens, each of which a point `z : Spec K ⟶ Y` landing in the opens
`V` and `V'` maps into an affine open contained in both. -/
private theorem iSup_affineOpens_le_preimage_inf_eq_top {K : PerfAlg.{u} p} (z : Spec K.obj ⟶ Y)
    {V''','''/-- If a morphism `z : X ⟶ Y` lands in the opens `V` and `V'`, then the affine opens of `X` which
`z` maps into an affine open contained in both cover `X`. -/
private theorem iSup_affineOpens_le_preimage_inf_eq_top {X Y : Scheme.{u}} (z : X ⟶ Y)
    {V''')
rep('U : {U : (Spec K.obj).affineOpens //\n      ∃ W','U : {U : X.affineOpens //\n      ∃ W')
rep('''omit [Fact p.Prime] [Y.IsPerfect p] in
/-- A point which factors through the chart of an affine open lands in this open. -/
private theorem top_le_preimage_of_comp_fromSpec_eq {V''','''/-- A morphism which factors through the chart of an affine open lands in this open. -/
private theorem top_le_preimage_of_comp_fromSpec_eq {X Y : Scheme.{u}} {V''')
rep('''{g : Spec A.obj ⟶ Spec Γ(Y, V)} {z : Spec A.obj ⟶ Y}''','''{g : X ⟶ Spec Γ(Y, V)} {z : X ⟶ Y}''')
rep('''  refine ⟨_, _, f, hM.isDescentFamily_of_iSup_eq_top y y.iSup_affineOpens_le_preimage_eq_top hf,
    fun ⟨W, V, hV⟩ ↦ ?_⟩
  exact ⟨V, exists_map_fromSpec_eq y hV (hf ⟨W, V, hV⟩)⟩
''','''  exact ⟨_, _, f, hM.isDescentFamily_of_iSup_eq_top y y.iSup_affineOpens_le_preimage_eq_top hf,
    fun ⟨W, V, hV⟩ ↦ ⟨V, exists_map_fromSpec_eq y hV (hf ⟨W, V, hV⟩)⟩⟩
''')
open(D+'AffineOpens.lean','w').write(s)
s=open(D+'Gluing.lean').read()
rep('''    (sectionsEquivValue (p := p) E V).trans <|
      .ofBijective (PointModule.appAt i.hom _).hom (PointModule.bijective_appAt_hom i _)
''','''    (sectionsEquivValue (p := p) E V).trans <| .ofBijective
      (PointModule.appAt (A := perfectSections p Y V) i.hom V.property.fromSpec).hom
      (PointModule.bijective_appAt_hom i _)
''')
open(D+'Gluing.lean','w').write(s)
