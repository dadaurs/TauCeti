p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
r('''  have hx := x.nonvanishingLocus_pullbackSections s
  rw [(AddEquiv.map_eq_zero_iff _).mp h, nonvanishingLocus_zero] at hx
  exact (hx.ge hq).elim
''','''  have hx := (x.nonvanishingLocus_pullbackSections s).symm.trans
    ((congrArg _ ((AddEquiv.map_eq_zero_iff _).mp h)).trans (nonvanishingLocus_zero _))
  exact (hx.le hq).elim
''')
r("(x : (perfectPoints p Y).obj A)","(x : Spec A.obj ⟶ Y)")
r("{x y : (perfectPoints p Y).obj K}","{x y : Spec K.obj ⟶ Y}")
r("h ((x : Spec A.obj ⟶ Y) q)","h (x q)")
i=s.index("For the separation, choose"); j=s.index("## Main results")
s=s[:i]+'''For the separation, choose a section `s` of a power of `L` whose nonvanishing locus `Y_s` is affine
and contains the image of `x`. If `s` vanishes at `y`, then `s` separates `x` and `y` from any
section `t` of the same power with `t(y) ≠ 0`. Otherwise `x` and `y` both land in the affine open
`Y_s`, so some function `r` on `Y_s` has different values at `x` and `y`. For large `n` the section
`r • s ^ n` over `Y_s` extends to `Y`, and together with `s ^ n` it separates `x` and `y`.

'''+s[j:]
r("then `s` separates `x` and `y` from any\nsection `t` of the same power with `t(y) ≠ 0`.","then `s` and any section `t` of the same\npower with `t(y) ≠ 0` separate `x` and `y`.")
open(p,'w').write(s)
