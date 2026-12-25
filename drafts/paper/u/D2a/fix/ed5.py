import sys
f=sys.argv[1]+'/CHANGES.md'; s=open(f).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("* `exists_isCanonicalDetLineEquiv_of_refines`: `[H.HasFiniteProjectiveGradedPieces]` dropped (it follows), otherwise as stated.",
"""* `exists_isCanonicalDetLineEquiv_of_refines hI F G H h₀ hh hF hG` (CHANGED in the repair round): no indexing functions `s`, `t`. Hypotheses `h₀ : H.N 0 = ⊤`, `hh : H.N h = ⊥`,
  `hF : ∀ i < h, ∃ j, H.N i = F.N j`, `hG : ∀ i < h, ∃ j, H.N i = G.N j`. From the Stmts83 form: `hF := fun i hi ↦ ⟨s i, hF i hi.le⟩`; no monotonicity is needed.
  `[H.HasFiniteProjectiveGradedPieces]` dropped (it follows).""")
r("`hB : p = 0` dropped, `hinj` new (see above).","`hB : p = 0` dropped, `hinj` new (see above), `[∀ k, PerfectRing (B k) p]` dropped (repair round): any rings `B k`.")
r("* `RingTheory/RingHom/VCover/PerfectField.lean` (any ring `A` with `p = 0`): `Module.Flat.eq_of_forall_perfectField_one_tmul_eq` (perfect fields detect elements of flat modules),",
"""* `exists_adicDet_semilinearMap`: the bounds `G.N 0 = ⊤`, `G.N h = ⊥` are no longer hypotheses.
* `RingTheory/Flat/Reduced/PerfectField.lean`: `Module.Flat.eq_of_forall_perfectField_one_tmul_eq` (perfect fields detect elements of flat modules over reduced rings).
* `RingTheory/RingHom/VCover/PerfectRefinement.lean`: `RingHom.IsVCover.exists_perfectRing_isPRadical p hf hB` (a finite v-covering family is refined by perfect rings `C k`,
  `B k → C k` `p`-radical).
* `RingTheory/RingHom/VCover/PerfectField.lean`:""")
r("(v-descent of elements, compatibility checked at perfect fields),","(v-descent of elements for reduced `B k`, compatibility checked at perfect fields),")
r("`RingHom.IsVCover.exists_perfectField_comp_eq` (`A → K`","`RingHom.exists_perfectField_comp_eq p hf φ` (`hf`: surjective on spectra, from `IsVCover.comap_surjective`; `A → K`")
open(f,'w').write(s)
