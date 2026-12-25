D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
s=open(D+'AffineOpens.lean').read()
i=s.index('end IsCartesian\n\nend PointModule\n')
s=s[:i]+'''/-- Morphisms of Cartesian modules on a perfect scheme agree if they agree at the affine opens. -/
theorem hom_ext_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian) {φ ψ : N ⟶ M}
    (h : ∀ (V : Y.affineOpens) (v), appAt (A := perfectSections p Y V) φ V.property.fromSpec v =
      appAt (A := perfectSections p Y V) ψ V.property.fromSpec v) : φ = ψ :=
  (existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (appAt (A := perfectSections p Y V) ψ V.property.fromSpec).hom)
    (fun _ _ h ↦ appAt_restrict ψ _ (map_perfectSectionsMap_fromSpec h)) hN hM).unique h
      fun _ _ ↦ rfl

'''+s[i:]
a='''* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`: morphisms of Cartesian modules
  are glued from their components at the affine opens.
'''
assert a in s
s=s.replace(a,'''* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`,
  `TauCeti.PointModule.IsCartesian.hom_ext_of_affineOpens`: morphisms of Cartesian modules are glued
  from their components at the affine opens, and determined by them.
''')
open(D+'AffineOpens.lean','w').write(s)
s=open(D+'Gluing.lean').read()
i=s.index('  -- The composites agree with'); j=s.index('/-- **Quasi-coherent sheaves on a perf')
s=s[:i]+'''  refine ⟨⟨φ, ψ, hN.hom_ext_of_affineOpens hN fun V v ↦ ?_,
    hM.hom_ext_of_affineOpens hM fun V v ↦ ?_⟩⟩
  · exact (congrArg _ (hφ V v)).trans ((hψ V _).trans ((e V).symm_apply_apply v))
  · exact (congrArg _ (hψ V v)).trans ((hφ V _).trans ((e V).apply_symm_apply v))

'''+s[j:]
a='''    (sectionsEquivValue E V).trans (((PresheafOfModules.evaluation _ _).mapIso i).toLinearEquiv)
'''
assert a in s
s=s.replace(a,'''    (sectionsEquivValue (p := p) E V).trans <|
      .ofBijective (PointModule.appAt i.hom _).hom (PointModule.bijective_appAt_hom i _)
''')
open(D+'Gluing.lean','w').write(s)
