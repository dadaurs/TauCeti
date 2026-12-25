def ed(f,*prs):
    s=open(f).read()
    for a,b in prs:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
ed('Points.lean',
('''points `Spec Γ(Y, V) ⟶ Y` of the affine opens `V` of `Y`. For this the file provides the objects
`TauCeti.perfectSections p Y V` of `TauCeti.PerfAlg p`, the factorization of a point landing in `V`
(`AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_fromSpec_eq`) and the maps of perfect rings given by the affine opens
of `Spec A` (`AlgebraicGeometry.IsAffineOpen.exists_specMap_eq_fromSpec`).
''','''points `Spec Γ(Y, V) ⟶ Y` of the affine opens `V` of `Y`. For this the file provides the objects
`TauCeti.perfectSections p Y V` of `TauCeti.PerfAlg p`, the factorization of a point landing in `V`
(`AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_fromSpec_eq`) and the maps of perfect rings
given by the affine opens of `Spec A` (`AlgebraicGeometry.IsAffineOpen.exists_specMap_eq_fromSpec`).
'''),
('''comp_app {B : PerfAlg.{u} p} (η : perfectPoints p Y ⟶ perfectPoints p Z)
    (f''','''comp_app {B : PerfAlg.{u} p}
    (η : perfectPoints p Y ⟶ perfectPoints p Z) (f'''))
ed('Basic.lean',
('''The value at `x` is identified with `Γ(Spec A, x^* E)` by `AlgebraicGeometry.Scheme.Modules.pointModuleValue`. The scalars
`A`, the transition maps and the maps induced by morphisms of `𝒪_Y`-modules are described through
this identification, and these descriptions are all that is needed to compute with
`TauCeti.pointModuleFunctor`.
''','''The value at `x` is identified with `Γ(Spec A, x^* E)` by
`AlgebraicGeometry.Scheme.Modules.pointModuleValue`. The scalars `A`, the transition maps and the
maps induced by morphisms of `𝒪_Y`-modules are described through this identification, and these
descriptions are all that is needed to compute with `TauCeti.pointModuleFunctor`.
'''),
('''pointModuleValue E x`: the identification of `Γ(Spec A, x^* E)` with the value at `x`.
''','''pointModuleValue E x`: the identification of
  `Γ(Spec A, x^* E)` with the value at `x`.
'''),
('''restrict_pointModuleValue`, `AlgebraicGeometry.Scheme.Modules.Hom.appAt_pointModuleFunctor_map`: the transition maps
  are the restriction maps of the big site, and `φ : E ⟶ E'` acts through `x^* φ`.
''','''restrict_pointModuleValue`,
  `AlgebraicGeometry.Scheme.Modules.Hom.appAt_pointModuleFunctor_map`: the transition maps are the
  restriction maps of the big site, and `φ : E ⟶ E'` acts through `x^* φ`.
'''),
('''pullbackSectionsLE`: the transition maps carry pullbacks of
  local sections of `E` to pullbacks.
''','''pullbackSectionsLE`: the transition
  maps carry pullbacks of local sections of `E` to pullbacks.
'''))
ed('Sections.lean',('''pointModuleSectionsEquiv`: the sections of the module of points of `E` are the global
  sections of `E`, with values given by `AlgebraicGeometry.Scheme.Modules.eval_pointModuleSectionsEquiv_symm`.
''','''pointModuleSectionsEquiv`: the sections of the module of
  points of `E` are the global sections of `E`, with values given by
  `AlgebraicGeometry.Scheme.Modules.eval_pointModuleSectionsEquiv_symm`.
'''),
('''f rfl
        (E.pointModuleValue x a) =''','''f rfl (E.pointModuleValue x a) ='''),
('''f rfl
        (E.pointModuleValue x b)) :''','''f rfl
        (E.pointModuleValue x b)) :'''))
ed('Pullback.lean',('''_eval`: its effect on pullbacks of local sections
  and on global sections.
''','''_eval`: its effect on
  pullbacks of local sections and on global sections.
'''),('(E : Y.Modules) (y : Spec A.obj ⟶ Y\')\n\n/-- The value of','(E : Y.Modules)\n  (y : Spec A.obj ⟶ Y\')\n\n/-- The value of'),
('open TauCeti\nvariable','open TauCeti\n\nvariable') if 'open TauCeti\nvariable' in open('Pullback.lean').read() else ('open TauCeti\n','open TauCeti\n'))
ed('FullyFaithful.lean',('_map, ← pointModuleValue_pullbackSectionsLE_preimage_app,\n      S','_map,\n      ← pointModuleValue_pullbackSectionsLE_preimage_app, S'),
('_app, Scheme.Modules.Hom.appAt_pointModuleFunctor_map,\n      S','_app,\n      Scheme.Modules.Hom.appAt_pointModuleFunctor_map, S'))
