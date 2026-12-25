s=open('Ample2.lean').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r('''let `A` be a perfect ring of characteristic
`p`. This''','''let `A` be a perfect ring in which
`p = 0`. This''')
r('''`x^* L^{⊗m} ⊗ y^* L^{⊗m}`. If `A` is a field and `s` and `t` have no common zero at `x` or `y`, this
says that the points `[s(x) : t(x)]` and `[s(y) : t(y)]` of the projective line are different.
''','''`x^* L^{⊗m} ⊗ y^* L^{⊗m}`. If `A` is a field, this says that the points `[s(x) : t(x)]` and
`[s(y) : t(y)]` of the projective line are defined and different.
''')
i=s.index('For the separation, `Y`'); j=s.index('## Main results')
s=s[:i]+'''For the separation, `Y` is separated and maps to perfect fields detect the elements of `A`, so `x`
and `y` stay different after a map from `A` to some perfect field. This reduces the statement to
points with values in a field. In that case choose a section `s` of a power of `L` whose
nonvanishing locus `Y_s` is affine and contains the image of `x`. If `s` vanishes at `y`, then `s`
and any section `t` of the same power with `t(y) ≠ 0` separate `x` and `y`. Otherwise `x` and `y`
both land in the affine open `Y_s`, so some function `r` on `Y_s` has different values at `x` and
`y`. For large `n` the section `r • s ^ n` over `Y_s` extends to `Y`, and together with `s ^ n` it
separates `x` and `y`.

'''+s[j:]
r('''between values of sections is preserved by the transition
maps. -/''','''between values of sections is preserved by the
transition maps. -/''')
r('''separate the points with values in a perfect
ring.** If `L` is ample on `Y` and `x ≠ y` are points of `Y` with values in a perfect ring `A`, there
are sections `s` and `t` of a positive power of `L` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)`. -/''','''separate the points with values in a perfect
ring.** If `L` is ample on `Y` and `x ≠ y` are points of `Y` with values in a perfect ring `A`,
there are sections `s` and `t` of a positive power of `L` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)`. -/''')
open('Ample.lean','w').write(s)
open('NoSep.lean','w').write(s.replace('import TauCeti.LinearAlgebra.TensorProduct.Separation\n',''))
c=open('Check.lean').read()
c=c.replace('hL.exists_pointModule_eval_tmul_ne hK hxy','hL.exists_pointModule_eval_tmul_ne hxy')
open('Check.lean','w').write(c)
