import re,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
def sub(s,*prs):
    for a,b in prs:
        assert a in s,a
        s=s.replace(a,b)
    return s
S='AlgebraicGeometry.Scheme.Modules.'; H='AlgebraicGeometry.Scheme.Hom.'
def val(s):
    P='((Scheme.Modules.pullback '
    s=re.sub(r"(?<![.\w])pointModuleValue \(\(Scheme\.Modules\.pullback (\w)\)\.obj E\)",r"((Scheme.Modules.pullback \1).obj E).pointModuleValue",s)
    s=re.sub(r"(?<![.\w])pointModuleValue ((?:\(\w := [^()]*\) )+)(E'?)(?=[ )])",lambda m:f"{m[2]}.pointModuleValue {m[1].strip()}",s)
    s=re.sub(r"(?<![.\w])pointModuleValue (E'?)(?=[ )])",r"\1.pointModuleValue",s)
    return s
def docs(s):
    for n in ['pointModuleValue','restrict_pointModuleValue','restrict_pointModuleValue_pullbackSectionsLE','pointModuleSectionsEquiv','eval_pointModuleSectionsEquiv_symm']:
        s=re.sub(r'`TauCeti\.'+n+r'(?=[` ])','`'+S+n,s)
    s=s.replace('`TauCeti.appAt_pointModuleFunctorPullbackIso','`'+H+'appAt_pointModuleFunctorPullbackIso')
    return s.replace('`TauCeti.appAt_pointModuleFunctor_map','`'+S+'Hom.appAt_pointModuleFunctor_map')
# Points
s=open('Points.lean').read()
i=s.index('  -- The affine opens of `Spec A` mapping'); j=s.index('  refine Scheme.hom_ext_of_isOpenCover_fromSpec hκ')
s=s[:i]+s[j:]
s=sub(s,('  refine Scheme.hom_ext_of_isOpenCover_fromSpec hκ fun ⟨W, V, hWV⟩ ↦ ?_','''  -- It is enough to compare on the affine opens of `Spec A` mapping into an affine open of `Y`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec x.iSup_affineOpens_le_preimage_eq_top
    fun ⟨W, V, hWV⟩ ↦ ?_'''),
('import TauCeti.AlgebraicGeometry.Cover.Open\n','import TauCeti.AlgebraicGeometry.Cover.Open\nimport TauCeti.AlgebraicGeometry.Scheme.Opens\n'),
('''⟨inferInstance, by
    rw [← map_natCast (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom,
      Scheme.IsPerfect.natCast_eq_zero, map_zero]⟩⟩''','''⟨inferInstance,
    Scheme.natCast_app_eq_zero Scheme.IsPerfect.natCast_eq_zero U⟩⟩'''),
('instance isPerfect_Spec_obj','instance PerfAlg.isPerfect_Spec'),
('theorem exists_specMap_comp_fromSpec_eq','theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_fromSpec_eq'),
(' [Y.IsPerfect p] {V : Y.Opens} (hV : IsAffineOpen V)\n    (x : Spec A.obj ⟶ Y)',' [Y.IsPerfect p]\n    {V : Y.Opens} (hV : IsAffineOpen V) (x : Spec A.obj ⟶ Y)'),
('theorem exists_specMap_eq_fromSpec (A : PerfAlg.{u} p) {W : (Spec A.obj).Opens}\n    (hW','theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_specMap_eq_fromSpec\n    {W : (Spec A.obj).Opens} (hW'),
('theorem specMap_comp_app','private theorem perfectPoints_specMap_comp_app'),
('specMap_comp_app, hk, ← hf, specMap_comp_app]','perfectPoints_specMap_comp_app, hk, ← hf,\n    perfectPoints_specMap_comp_app]'),
('[reassoc_of% e, specMap','[reassoc_of% e, perfectPoints_specMap'),
('exists_specMap_eq_fromSpec A W.property','W.property.exists_specMap_eq_fromSpec'),
('exists_specMap_comp_fromSpec_eq (A := perfectSections p (Spec A.obj) W)\n    V.property (W','V.property.exists_specMap_comp_fromSpec_eq\n    (A := perfectSections p (Spec A.obj) W) (W'),
('exists_specMap_comp_fromSpec_eq (A := perfectSections p Y V) W.property\n      V.p','W.property.exists_specMap_comp_fromSpec_eq (A := perfectSections p Y V)\n      V.p'),
('(`TauCeti.exists_specMap_comp','(`AlgebraicGeometry.IsAffineOpen.exists_specMap_comp'),
('(`TauCeti.exists_specMap_eq','(`AlgebraicGeometry.IsAffineOpen.exists_specMap_eq'),
)
open('Points.lean','w').write(s)
# Basic
s=docs(val(open('Basic.lean').read()))
s=sub(s,('variable {Y : Scheme.{u}} (E : Y.Modules) {A B','''end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

variable {p : ℕ} {Y : Scheme.{u}} (E : Y.Modules) {A B'''),
('theorem appAt_pointModuleFunctor_map','theorem Hom.appAt_pointModuleFunctor_map'),
('\nend TauCeti\n\n','\nEND TauCeti\n\n'),('\nend TauCeti\n','\nend AlgebraicGeometry.Scheme.Modules\n'),('END T','end T'))
open('Basic.lean','w').write(s)
# Sections
s=docs(val(open('Sections.lean').read()))
i=s.index('section Sections\n'); s,t=s[:i],s[i:]
t=sub(t,('section Sections\n\nvariable [Y.IsPerfect p] (E)\n\n','variable (E) in\n'),('Bijective (toPoint','Bijective (toPoint'),
 ('theorem bijective_toPointModuleSections :','theorem bijective_toPointModuleSections [Y.IsPerfect p] :'),
 ('/-- **Global','''end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
  {A : PerfAlg.{u} p}

/-- **Global'''),('end Sections\n\nend TauCeti','end AlgebraicGeometry.Scheme.Modules'),
 ('(pointModuleSectionsEquiv (p := p) E','(E.pointModuleSectionsEquiv (p := p)'))
s=re.sub(r'(?<![.\w])restrict_pointModuleValue_pullbackSectionsLE E',r'E.restrict_pointModuleValue_pullbackSectionsLE',s)
s=re.sub(r'(?<=[\[ ])restrict_pointModuleValue(?=[,\]_])',r'Scheme.Modules.restrict_pointModuleValue',s)
s=sub(s,('exists_specMap_eq_fromSpec A hW','hW.exists_specMap_eq_fromSpec'),('exists_specMap_comp_fromSpec_eq hV x','hV.exists_specMap_comp_fromSpec_eq x'))
open('Sections.lean','w').write(s+t)
# Pullback
s=docs(val(open('Pullback.lean').read()))
s=re.sub(r"(?<![.\w])restrict_pointModuleValue (E'?)",r'\1.restrict_pointModuleValue',s)
s=sub(s,('rw [smul_pointModuleValue]','rw [Scheme.Modules.smul_pointModuleValue]'),('← smul_pointModuleValue','← Scheme.Modules.smul_pointModuleValue'),
('[appAt_pointModuleFunctor_map','[Scheme.Modules.Hom.appAt_pointModuleFunctor_map'),
(', appAt_pointModuleFunctor_map',',\n    Scheme.Modules.Hom.appAt_pointModuleFunctor_map'),
('.obj E)) (fun _ y ↦ pullbackValueEquiv g E y) _ y a','.obj E))\n    (fun _ y ↦ pullbackValueEquiv g E y) _ y a'),
('section\n\nvariable {A : PerfAlg.{u} p} (g','''end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

variable {p : ℕ} {Y Y' : Scheme.{u}} {A : PerfAlg.{u} p} (g'''),
('_hom (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :\n    P','_hom\n    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :\n    P'),
('\nend\n\nend TauCeti','\nend AlgebraicGeometry.Scheme.Hom'),
('((pointModuleSectionsEquiv (p := p) E)','((E.pointModuleSectionsEquiv (p := p))'),
('''      PointModule.eval ((pointModuleSectionsEquiv (p := p) _).symm (g.pullbackSections E ⊤ s)) y := by
''','''      PointModule.eval
        ((((Scheme.Modules.pullback g).obj E).pointModuleSectionsEquiv (p := p)).symm
          (g.pullbackSections E ⊤ s)) y := by
'''),
('(eval_pointModuleSectionsEquiv_symm E','(E.eval_pointModuleSectionsEquiv_symm'),
('(eval_pointModuleSectionsEquiv_symm _','(Scheme.Modules.eval_pointModuleSectionsEquiv_symm _'),
)
open('Pullback.lean','w').write(s)
# FF
s=docs(val(open('FullyFaithful.lean').read()))
s=sub(s,('(restrict_pointModuleValue_pullbackSectionsLE E ','(E.restrict_pointModuleValue_pullbackSectionsLE '),
('← appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE x E','← x.appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE E'),
('appAt_pointModuleFunctor_map','Scheme.Modules.Hom.appAt_pointModuleFunctor_map'))
open('FullyFaithful.lean','w').write(s)
s=open('AffineGluing.lean').read()
s=sub(s,("fun V V' ↦ sections_ext_of_isAffineOpen fun W hW hWV ↦ by","fun V V' ↦\n      sections_ext_of_isAffineOpen fun W hW hWV ↦ by"))
open('AffineGluing.lean','w').write(s)
