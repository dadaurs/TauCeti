p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
r('''end PointModule

namespace''','''/-- If `L` is ample and `x ≠ y` are points with values in a field, there are sections `s` and `t` of
a positive power of `L` with `x^* s ⊗ y^* t ≠ x^* t ⊗ y^* s`. -/
private theorem exists_pointModuleValue_tmul_ne {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x y : Spec K.obj ⟶ Y} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : Γ(tensorPow L.obj m, ⊤),
      (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ s) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ t) ≠
        (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ t) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ s) := by
  have := hK.nontrivial
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  -- Choose an affine nonvanishing locus `Y_s` in which `x` lands.
  obtain ⟨D, hD, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨z, hz⟩ := exists_forall_mem_imp_top_le hK x
  obtain ⟨s, hs, hs'⟩ := h z
  by_cases hsy : (tensorPow L.obj D).pointModuleValue y (y.pullbackSections _ ⊤ s) = 0
  · -- If `s` vanishes at `y`, take a section `t` which does not.
    obtain ⟨w, hw⟩ := exists_forall_mem_imp_top_le hK y
    obtain ⟨t, ht, -⟩ := h w
    refine ⟨D, hD, s, t, ?_⟩
    rw [hsy, TensorProduct.tmul_zero]
    let := hK.toField
    exact tmul_ne_zero
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hz _ hs))
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hw _ ht))
  · -- Otherwise `y` lands in `Y_s` too, and some function `r` on `Y_s` separates `x` and `y`.
    have hy := top_le_of_pullbackSections_ne_zero (M := L.objTensorPow D) hK
      fun h0 ↦ hsy ((congrArg _ h0).trans (map_zero _))
    obtain ⟨r, hr⟩ : ∃ r, x.appLE _ ⊤ (hz _ hs) r ≠ y.appLE _ ⊤ hy r := by
      by_contra! H
      exact hxy (eq_of_appLE_eq hs' (hz _ hs) hy (CommRingCat.hom_ext (RingHom.ext H)))
    obtain ⟨m, hm, s', t, hs₁, ht⟩ := exists_map_eq_smul_map L hD s r
    exact ⟨m, hm, s', t, pointModuleValue_tmul_ne_of_map_eq_smul (M := L.objTensorPow m) hs₁ ht hK
      (hz _ hs) hy hr⟩

end PointModule

namespace''')
i=s.rindex("  have := hK.nontrivial\n  have := hL.compact"); j=s.index("end LineBundleClass")
s=s[:i]+r'''  obtain ⟨m, hm, s, t, h⟩ := exists_pointModuleValue_tmul_ne hL hK hxy
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  obtain ⟨τ, hτ⟩ := exists_section_eval_eq (p := p) _ t
  refine ⟨m, hm, σ, τ, ?_⟩
  rwa [hσ, hσ, hτ, hτ]

'''+s[j:]
s=s.replace("(L^{⊗ m n}","(L^{⊗ m n}")
open(p,'w').write(s)
