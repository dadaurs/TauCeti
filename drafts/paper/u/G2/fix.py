import re
def sub(f,ps):
    s=open(f).read()
    for a,b in ps:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
d='TauCeti/AlgebraicGeometry/Grassmannian/Perfect/'
sub(d+'Projective.lean',[("""  let Q : FiniteLocallyFreeSheaf.FixedRank X r :=
    ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 hE⟩
""",""),("""    (SheafOfModules.isInvertible _).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant Q) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj Q)
""","""    eqToIso (FiniteLocallyFreeSheaf.det_obj E) ≪≫ (locallyConstantExteriorPowerIso E.rank hE).app _
""")])
n='appAt_pointModuleGrassmannianQuotientπ'
sub(d+'Functor.lean',[("""submodules of `Γ(Spec A, x^* E)` whose quotient is projective of rank `k`. The scheme `X` need not
be perfect.
""","""submodules of `Γ(Spec A, x^* E)` whose quotient is finite projective of rank `k`. The scheme `X`
need not be perfect.
"""),("""  with values given by `TauCeti.appAt_pointModuleGrassmannianQuotientπ`.
""","""  with values given by
  `AlgebraicGeometry.Scheme.Modules.appAt_pointModuleGrassmannianQuotientπ`.
"""),("\ntheorem "+n+"\n","\ntheorem _root_.AlgebraicGeometry.Scheme.Modules."+n+"\n"),
("  rw ["+n+", ← hu","  rw [E."+n+", ← hu")])
sub('TauCeti/RingTheory/Perfect/PointModule/UniversalQuotient.lean',[
("""`F` over `A` and every submodule `P` of `M_x` with `M_x ⧸ P` projective of rank `r`, there is a
unique point `y` of `F'` over `x` such that `P` is the kernel of `q_y : M_x → N_y`
""","""`F` over `A` and every submodule `P` of `M_x` with `M_x ⧸ P` finite projective of rank `r`, there is
a unique point `y` of `F'` over `x` such that `P` is the kernel of `q_y : M_x → N_y`
"""),("""`q_y : M_x → N_y` to the submodules of `M_x` whose quotient is projective of rank `r`. The condition
`F(𝟙) x = π y` says that `y` lies over `x`, and `M.restrict (𝟙 A)` identifies `M_x` with
`M_{π y}`. -/""","""`q_y : M_x → N_y` to the submodules of `M_x` whose quotient is finite projective of rank `r`. The
condition `F(𝟙) x = π y` says that `y` lies over `x`, and `M.restrict (𝟙 A)` identifies `M_x` with
`M_{π y}`. -/""")])
