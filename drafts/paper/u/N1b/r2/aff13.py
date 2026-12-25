D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
i=s.index('/-!\n# Modules on'); j=s.index('## References')
s=s[:i]+'''/-!
# Modules on the functor of points of a perfect scheme and its affine opens

Let `Y` be a perfect scheme. The affine opens `V` of `Y` give points `Spec Γ(Y, V) ⟶ Y` of `Y` on
perfect rings, and every point `Spec A ⟶ Y` factors through one of them locally on `Spec A`. So
Cartesian modules on the functor of points of `Y` are controlled by their values at these points.
For a Cartesian module `M`, these values are the sections of a quasi-coherent sheaf on `Y` over the
affine opens (`TauCeti.PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv`), because `M` is
compatible with base change to basic opens. A morphism between Cartesian modules is given by linear
maps between the values at the affine opens which are compatible with restriction to smaller affine
opens (`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`). No finiteness or flatness
of the modules is needed.

The second statement is proved by descent of elements. For a point `y : Spec B ⟶ Y`, the
quasi-coherent sheaf on `Spec B` given by the pullback of `M` along `y` shows that elements of `M`
glue along covers of `Spec B` by affine opens
(`TauCeti.PointModule.IsCartesian.isDescentFamily_of_iSup_eq_top`), so
`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily` applies.

## Main declarations

* `TauCeti.perfectSectionsMap`: the restriction maps between the rings of sections of a perfect
  scheme, as maps of perfect rings.
* `TauCeti.PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv`: the quasi-coherent sheaf
  whose sections over the affine opens are the values of a Cartesian module.
* `TauCeti.PointModule.IsCartesian.isDescentFamily_of_iSup_eq_top`: elements of Cartesian modules
  descend along affine open covers.
* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`: morphisms of Cartesian modules
  are glued from their components at the affine opens.

'''+s[j:]
s=s.replace('private theorem isDescentFamily_of_iSup_eq_top','theorem isDescentFamily_of_iSup_eq_top')
open(f,'w').write(s)
f=D+'HomGluing.lean'
s=open(f).read()
a='''this family, also after base change along any `g : B ⟶ K`. An example is a finite v-covering family,
if the values of `M` are flat
(`TauCeti.PointModule.IsCartesian.isDescentFamily_of_isVCover`). -/
'''
assert a in s
open(f,'w').write(s)
