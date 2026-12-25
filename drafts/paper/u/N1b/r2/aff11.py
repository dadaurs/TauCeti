D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('''  · rw [(e (W k)).eq_symm_apply]
    exact iff_of_eq (congrArg (· = s k) (he' (hWV k) t).symm)
''','''  · exact (iff_of_eq (congrArg (· = s k) (he' (hWV k) t).symm)).trans
      (e (W k)).eq_symm_apply.symm
''')
rep('''    rw [(e (W k)).apply_symm_apply, (e (W l)).apply_symm_apply]
    exact hs k l ⟨D, hD⟩ _ _
''','''    exact (congrArg (M.restrict _ _) ((e (W k)).apply_symm_apply (s k))).trans
      ((hs k l ⟨D, hD⟩ _ _).trans
        (congrArg (M.restrict _ _) ((e (W l)).apply_symm_apply (s l))).symm)
''')
i=s.index('  refine ((M.bijective_restrict_iso_hom t'); j=s.index('omit [Y.IsPerfect p] in\n/-- **Elements of Cartesian modules descend')
s=s[:i]+'''  have H := hM.existsUnique_restrict_perfectSectionsMap_eq y (V := T) hWT hW.ge s
    fun k l D h h' ↦ hs k l _ _ _ _ _ _ <| ObjectProperty.hom_ext _ <|
      Spec.map_injective ((hfD h).trans (hfD h').symm)
  refine (existsUnique_congr fun m ↦ forall_congr' fun k ↦
    iff_of_eq (congrArg (· = s k) ?_)).mp ((M.bijective_restrict_iso_hom t
      (y := T.property.fromSpec ≫ y) congr($ht ≫ y)).existsUnique_iff.mp H)
  exact M.restrict_restrict_of_comp_eq (htW k) _ _ _ m

'''+s[j:]
open(f,'w').write(s)
