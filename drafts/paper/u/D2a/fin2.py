D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/D2a/'
s=open(D+'Fin.lean').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(a[:80],s.count(a))
    s=s.replace(a,b)
rep("/-- For a perfect ring `A` in which `p = 0`, the zeroth coordinate is an isomorphism `W(A) ⧸ p ≃ A`. -/","/-- For a perfect ring `A` in which `p = 0`, the zeroth coordinate gives an isomorphism\n`W(A) ⧸ p ≃ A`. -/")
rep("variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q] [Module (WittVector p A) Q]","variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q]\n  [Module (WittVector p A) Q]")
rep("""/-- Let `F` and `G` be Demazure filtrations, of any types, of a `W(A)`-module `Q` for the ideal `(p)`.
An isomorphism of their determinant lines is *canonical* if at every perfect field `K` under `A` it
is compatible""","""/-- Let `F` and `G` be Demazure filtrations, of any types, of a `W(A)`-module `Q` for the ideal
`(p)`. An isomorphism of their determinant lines is *canonical* if at every perfect field `K` under
`A` it is compatible""")
rep("[Algebra (WittVector p A) (𝕎 K)] (φ : A →+* K) (_ : algebraMap (WittVector p A) (𝕎 K) = WittVector.map φ),","[Algebra (𝕎 A) (𝕎 K)] (φ : A →+* K) (_ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ),")
rep("theorem IsCanonicalDetLineEquiv.of_forall_detLineBaseChangeEquiv {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine}\n    (he","theorem IsCanonicalDetLineEquiv.of_forall_detLineBaseChangeEquiv\n    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he")
rep("""/-- Over a perfect ring in which `p = 0`, an element of the determinant line of `F` corresponds to at
most one element of the determinant line of `G`, since perfect fields detect elements. -/""","""/-- Over a perfect ring in which `p = 0`, an element of the determinant line of `F` corresponds to
at most one element of the determinant line of `G`, since perfect fields detect elements. -/""")
rep("""/-- Over a perfect ring in which `p = 0`, there is a canonical isomorphism if every element of either
determinant""","""/-- Over a perfect ring in which `p = 0`, there is a canonical isomorphism if every element of
either determinant""")
rep("""/-- Homomorphisms `A → K` and `B → K` are compatible if they induce homomorphisms from `W(A) ⧸ p` and
`W(B) ⧸ p` which are. -/""","""/-- Homomorphisms `A → K` and `B → K` are compatible if they induce homomorphisms from `W(A) ⧸ p`
and `W(B) ⧸ p` which are. -/""")
rep("""_of_perfectField p (natCast_quotient_eq_zero hI) (P := G.detLine)
      (fun""","""_of_perfectField p (natCast_quotient_eq_zero hI)
      (P := G.detLine) (fun""")
rep("""/-- **Existence of canonical isomorphisms is local for the v-topology.** Let `A` be a perfect ring in
which `p = 0`, and""","""/-- **Existence of canonical isomorphisms is local for the v-topology.** Let `A` be a perfect ring
in which `p = 0`, and""")
# 𝕎 outside variable commands
out=[];inv=False
for l in s.split("\n"):
    if l.startswith("variable"): inv=True
    elif inv and not l.startswith("  "): inv=False
    out.append(l if inv or l.startswith("local") else l.replace("(WittVector p A)","(𝕎 A)").replace("(WittVector p K)","(𝕎 K)").replace("WittVector p A ⧸ I","𝕎 A ⧸ I").replace("(p : WittVector p A)","(p : 𝕎 A)"))
s="\n".join(out)
for i,l in enumerate(s.split("\n")):
    if len(l)>100: print(i+1,len(l),l)
open('/home/user/TauCeti/TauCeti/RingTheory/WittVector/DeterminantLine/Canonical.lean','w').write(s)
