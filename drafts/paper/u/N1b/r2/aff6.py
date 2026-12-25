D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
i=s.index('  refine ((M.bijective_restrict_iso_hom t'); j=s.index('omit [Y.IsPerfect p] in\n/-- **Elements of Cartesian modules descend')
s=s[:i]+'''  have H := (hM.pullback (perfectPointsMap p y)).existsUnique_restrict_perfectSectionsMap_eq
    (V := T) (fun _ ↦ le_top (α := (Spec B.obj).Opens)) hW.ge s fun k l D h h' ↦
      (restrict_pullback _ M _ _ _).trans <| (hs k l _ _ _ _ _ _ <| ObjectProperty.hom_ext _ <|
        Spec.map_injective ((hfD h).trans (hfD h').symm)).trans (restrict_pullback _ M _ _ _).symm
  refine ((M.bijective_restrict_iso_hom t (y := T.property.fromSpec ≫ y)
    congr($ht ≫ y)).existsUnique_iff.trans (existsUnique_congr fun m ↦ ?_)).mpr H
  refine forall_congr' fun k ↦ ?_
  rw [restrict_pullback]
  exact iff_of_eq (congrArg (· = s k) (M.restrict_restrict_of_comp_eq (htW k) _ _ _ m).symm)

'''+s[j:]
rep('''        exact (U k).property.fromSpec_preimage_self.ge)
''','''        trace_state
        exact (U k).property.fromSpec_preimage_self.ge)
''')
open(f,'w').write(s)
