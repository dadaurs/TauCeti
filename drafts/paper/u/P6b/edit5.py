p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
i=s.index("/-- If a section of a line bundle is nowhere zero on"); j=s.index("/-- A point with values in a field at which a section")
s=s[:i]+s[j:]
i=s.index("/-- A point `x` of `Y` with values in a field lands in every"); j=s.index("/-- **A function on the nonvanishing locus of a section is a quot")
s=s[:i]+r'''/-- A point of `Y` with values in a field lands in every open that contains its image. -/
private theorem top_le_preimage_of_mem {K : CommRingCat.{u}} (hK : IsField K) {x : Spec K ⟶ Y}
    {U : Y.Opens} {q : Spec K} (hq : x q ∈ U) : ⊤ ≤ x ⁻¹ᵁ U := by
  let := hK.toField
  -- The points of `Spec K` are by definition the points of the prime spectrum of `K`.
  have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact fun q' _ ↦ Subsingleton.elim q q' ▸ hq

'''+s[j:]
r('''  have : Epi hZ.fromSpec := by
    have : IsIso (⊤ : Z.Opens).ι := inferInstanceAs (IsIso Z.topIso.hom)
    rw [← hZ.isoSpec_inv_ι]
    infer_instance
''','''  have : IsIso hZ.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
''')
i=s.index("/-- The value at `x` of a section of a line bundle is nonzero"); j=s.index("/-- Let `x` and `y` be points with values in a field landing")
s=s[:i]+r'''/-- The value at `x` of a section of a line bundle is nonzero if the image of `x` contains a point
at which the section does not vanish. -/
private theorem pointModuleValue_pullbackSections_ne_zero {M : InvertibleSheaf Y}
    {s : Γ(M.obj, ⊤)} {A : PerfAlg.{u} p} {x : Spec A.obj ⟶ Y} {q : Spec A.obj}
    (hq : x q ∈ M.obj.nonvanishingLocus s) :
    M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ s) ≠ 0 := by
  intro h
  have hx := x.nonvanishingLocus_pullbackSections s
  rw [(AddEquiv.map_eq_zero_iff _).mp h, nonvanishingLocus_zero] at hx
  exact (hx.ge hq).elim

'''+s[j:]
r('''  have H' := PointModule.smul_tmul_injective hK
    (pointModuleValue_pullbackSections_ne_zero (hx.trans (x.preimage_mono hs)))
    (pointModuleValue_pullbackSections_ne_zero (hy.trans (y.preimage_mono hs))) H
''','''  obtain ⟨q⟩ : Nonempty (Spec K.obj) := inferInstance
  have H' := PointModule.smul_tmul_injective hK
    (pointModuleValue_pullbackSections_ne_zero (hs (hx (TopologicalSpace.Opens.mem_top q))))
    (pointModuleValue_pullbackSections_ne_zero (hs (hy (TopologicalSpace.Opens.mem_top q)))) H
''')
r('''  obtain ⟨z, hz⟩ := exists_forall_mem_imp_top_le hK x
  obtain ⟨s, hs, hs'⟩ := h z
  by''','''  obtain ⟨q⟩ : Nonempty (Spec K.obj) := inferInstance
  obtain ⟨s, hs, hs'⟩ := h (x q)
  by''')
r('''    obtain ⟨w, hw⟩ := exists_forall_mem_imp_top_le hK y
    obtain ⟨t, ht, -⟩ := h w
''','''    obtain ⟨t, ht, -⟩ := h (y q)
''')
r('''    exact tmul_ne_zero
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hz _ hs))
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hw _ ht))
''','''    exact tmul_ne_zero (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) hs)
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) ht)
''')
r('''some function `r` on `Y_s` separates `x` and `y`.
''','''some function `r` on `Y_s` separates `x` and `y`.
    have hx := top_le_preimage_of_mem hK hs
''')
s=s.replace("(hz _ hs)","hx")
r('''hs₁ ht hK
      hx hy hr⟩''','''hs₁ ht hK
      hx hy hr⟩''')
i=s.index("/-- **Sections of powers of an ample line bundle generate it"); j=s.index("/-- **Sections of powers of an ample line bundle separate")
s=s[:i]+r'''/-- **Sections of powers of an ample line bundle are nonzero at a given point.** If `L` is ample on
`Y`, then for every point `x : Spec A ⟶ Y` with values in a nonzero perfect ring `A` some section of
a positive power of `L` is nonzero at `x`. If `A` is a field, this section generates the power of
`L` at `x`. -/
theorem IsAmple.exists_pointModule_eval_ne_zero (hL : (LineBundleClass.mk L).IsAmple)
    {A : PerfAlg.{u} p} [Nontrivial A.obj] (x : (perfectPoints p Y).obj A) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 := by
  obtain ⟨m, hm, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨q⟩ : Nonempty (Spec A.obj) := inferInstance
  obtain ⟨s, hs, -⟩ := h ((x : Spec A.obj ⟶ Y) q)
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  exact ⟨m, hm, σ, fun h0 ↦ pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow m) hs
    ((hσ A x).symm.trans h0)⟩

'''+s[j:]
r("tmul_ne (hL : (LineBundleClass.mk L).IsAmple) (hK : IsField K.obj)\n    {x","tmul_ne (hL : (LineBundleClass.mk L).IsAmple)\n    {K : PerfAlg.{u} p} (hK : IsField K.obj) {x")
r("variable {p : ℕ} {L : InvertibleSheaf Y} {K : PerfAlg.{u} p}","variable {p : ℕ} {L : InvertibleSheaf Y}")
# docs
i=s.index("# Ample line bundles separate"); j=s.index("## References")
s=s[:i]+r'''# Ample line bundles separate the points with values in a field

Let `L` be an ample line bundle on a scheme `Y`, and let `K` be a perfect field of characteristic
`p`. This file shows that at every point `x : Spec K ⟶ Y` some section of a power `L^{⊗m}`, `m > 0`,
is nonzero, and that these sections separate the points with values in `K`: if `x ≠ y`, there are
sections `s` and `t` of some `L^{⊗m}` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)` in
`x^* L^{⊗m} ⊗ y^* L^{⊗m}`. In other words, `[s(x) : t(x)]` and `[s(y) : t(y)]` are not the same
point of the projective line, or one of them is not defined.

The points and the values of sections are those of the module of points
(`TauCeti.pointModuleFunctor`) of `L^{⊗m}`. In this form the results can be moved along an
isomorphism from the functor of points of `Y` to a functor described by linear algebra. The scheme
`Y` need not be perfect.

For the separation, choose a section `s` of a power of `L` whose nonvanishing locus `Y_s` is affine
and contains the image of `x`. If `s` vanishes at `y`, then `s` and any section `t` of the same power
with `t(y) ≠ 0` separate `x` and `y`. Otherwise `x` and `y` both land in the affine open `Y_s`, so
some function `r` on `Y_s` has different values at `x` and `y`. For large `n` the section `r • s ^ n`
over `Y_s` extends to `Y`, and together with `s ^ n` it separates `x` and `y`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_ne_zero`: at every
  point, some section of a power of an ample line bundle is nonzero.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pointModule_eval_tmul_ne`: sections of
  powers of an ample line bundle separate the points with values in a field.

'''+s[j:]
open(p,'w').write(s)
