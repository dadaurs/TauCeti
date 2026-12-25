f='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/HomGluing.lean'
s=open(f).read()
i=s.index('/-!\n# Gluing'); j=s.index('## References')
s=s[:i]+'''/-!
# Gluing morphisms of Cartesian modules

Let `F` be a functor from perfect rings in which `p = 0` to types, let `N` be a Cartesian module on
`F`, for instance a vector bundle, and let `M` be a module on `F`. Let `x i ∈ F(A i)` be points
which cover `F`, in the sense that every point of `F` is a pullback of one of them on a family along
which elements of `M` descend (`TauCeti.PointModule.IsDescentFamily`). Then a morphism `N ⟶ M` is
the same as a family of linear maps `θ i : N_{x i} → M_{x i}` whose base changes agree wherever the
pullbacks of two of the points `x i` coincide
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily`).

If `M` is Cartesian with flat values, then elements of `M` descend along finite v-covering families,
so this applies to points `x i` which cover `F` for the v-topology
(`TauCeti.PointModule.IsVCovering`). Because perfect rings are reduced, the condition on the `θ i`
has to be checked over perfect fields only in this case
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`).

For the proof, say that `m ∈ M_y` is the image of `n ∈ N_y` if this holds for the base changes of
the maps `θ i`, at all points under `y` which are pullbacks of an `x i`. Images are unique, because
the elements of `M_y` are determined on a descent family, and they exist on such a family, hence
everywhere by descent of elements. They are linear and compatible with the transition maps because
of their uniqueness.

As in `TauCeti.PointModule.restrict`, the image of an element of `N_x` under a transition map
`N_x → N_y` belongs to a restriction of scalars of `N_y`. The `show` terms below read it as an
element of the `B`-module `N_y`.

## Main declarations

* `TauCeti.PointModule.IsCartesian.existsUnique_linearMap`: the universal property of the transition
  maps of a Cartesian module.
* `TauCeti.PointModule.IsDescentFamily`: families of maps of perfect rings along which the elements
  of a module descend.
* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily`: morphisms from a Cartesian
  module are glued along descent families.
* `TauCeti.PointModule.IsVCovering`: families of points of `F` which cover `F` for the v-topology.
* `TauCeti.PointModule.IsCartesian.hom_ext_of_isVCovering`,
  `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`: morphisms of Cartesian modules
  with flat target are determined on a v-covering family of points, and can be glued.

'''+s[j:]
s=s.replace('''/-- A finite family of maps of perfect rings which is jointly a v-cover is a descent family for every
Cartesian module with flat values. -/''','''/-- A finite family of maps of perfect rings which is jointly a v-cover is a descent family for
every Cartesian module with flat values. -/''')
s=s.replace('''two of the points coincide. The condition says that a linear map which
''','XX')
open(f,'w').write(s)
