src=open('/tmp/claude-0/s/646376591868/scratchpad/paper/u/A5rev/Fix.lean').read()
def r(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
r("/-- one. -/","""/-- Let `z` be a vector of `D`, over an extension of `K`, that lies in `H + ⟨w⟩` but not in `H`. Then
`H + ⟨w⟩` meets `D` in dimension one more than `H` does. -/""")
r("/-- two -/","""/-- Over an extension of `K`, adjoining a vector to `H` does not lower the dimension of the
intersection with `D`. -/""")
r("""for one partial flag. This file shows that two points of the locus are joined by a chain of lines
inside it.
""","""for one partial flag. This file proves the inductive step for joining two points of the locus by a
chain of lines inside it: there is a line through the first point, inside the locus, that contains a
point closer to the second.
""")
i=src.index("in a strictly larger subspace than `F` does. Iterating"); j=src.index("## References")
src=src[:i]+"""in a strictly larger subspace than `F` does. Neither the theorem nor its proof assumes that `V` is
finite-dimensional. Dimensions are `finrank`s, however, so the hypotheses force `a i = 0` when
`F ∩ C i` or `F' ∩ C i` is infinite-dimensional, and the theorem says nothing about such an `i`.

The intended use, which is not formalised here, is to iterate this step for `F` and `F'` of the same
finite dimension: it joins `F` to `F'` by finitely many pencils in the locus, so a function on the
locus that is constant along pencils is constant.

"""+src[j:]
r("""`K`, still meets each `C i` in dimension at least `a i`. -/""","""`K`, still meets each `C i` in dimension at least `a i`.

Dimensions are `finrank`s, so the hypotheses force `a i = 0` when `F ∩ C i` or `F' ∩ C i` is
infinite-dimensional. -/""")
open('/tmp/claude-0/s/646376591868/scratchpad/paper/u/A5/New.lean','w').write(src)
