import sys
p='/home/user/TauCeti/TauCeti/RingTheory/Length/ScalarMultiple.lean'
s=open(p).read()
def cut(a,b,new=''):
    global s
    assert s.count(a)==1,a
    i=s.index(a); j=s.index(b,i); s=s[:i]+new+s[j:]
cut("* `LinearMap.length_map_quotient_comap_subtype`","* `TauCeti.length_quotient_smul_top")
cut("/-- A linear map `f` induces","/-- For submodules `K ≤ P` of")
cut("  have hmap (N","  -- Both sides")
cut("  have hker := (a","  rw [length_quotient_eq_length_quotient_comap_subtype_add h,","""  have hker : Module.length R (↥(a • P) ⧸ (a • K).comap (a • P).subtype) =
      Module.length R (↥P ⧸ ((a • K).comap (a • LinearMap.id)).comap P.subtype) :=
    (((a • LinearMap.id).submoduleMap P).length_quotient_comap_of_surjective
      (LinearMap.submoduleMap_surjective _ P) _).symm
""")
assert s.count("(hmap K).le")==1
s=s.replace("(hmap K).le","(map_lsmul_eq_smul K a).le")
open(p,'w').write(s)
p=sys.argv[1]+'/CHANGES.md'; c=open(p).read()
o="""(length of `P ⧸ a P`),
  `LinearMap.length_map_quotient_comap_subtype f P Q` (`f(P) ⧸ Q` and `P ⧸ f⁻¹ Q` have the same length, any linear `f`).
"""
assert c.count(o)==1
open(p,'w').write(c.replace(o,"(length of `P ⧸ a P`).\n"))
p=sys.argv[1]+'/u/A4/NOTES.md'; c=open(p).read()
i=c.index("DEFERRED: "); j=c.index("Demazure.lean `non")
open(p,'w').write(c[:i]+"REVIEW FIX: length_map_quotient_comap_subtype and hmap removed, now via LinearMap.length_quotient_comap_of_surjective\nand TauCeti.map_lsmul_eq_smul.\nDEFERRED: "+c[j:])
