p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
r('''end PointModule

namespace''','''/-- The value at `x` of a section of a line bundle is nonzero if the section vanishes nowhere on the
image of `x`. -/
private theorem pointModuleValue_pullbackSections_ne_zero {M : InvertibleSheaf Y}
    {s : Γ(M.obj, ⊤)} {A : PerfAlg.{u} p} [Nontrivial A.obj] {x : Spec A.obj ⟶ Y}
    (h : ⊤ ≤ x ⁻¹ᵁ M.obj.nonvanishingLocus s) :
    M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ s) ≠ 0 :=
  fun h0 ↦ pullbackSections_ne_zero_of_top_le h ((AddEquiv.map_eq_zero_iff _).mp h0)

/-- Let `x` and `y` be points with values in a field landing in an open `V`, and let `s` and `t` be
sections of a line bundle such that `s` vanishes nowhere on `V` and `t = r • s` there. If the
function `r` has different values at `x` and `y`, then `s` and `t` separate `x` and `y`. -/
private theorem pointModuleValue_tmul_ne_of_map_eq_smul {M : InvertibleSheaf Y} {V : Y.Opens}
    {s t : Γ(M.obj, ⊤)} {r : Γ(Y, V)} (hs : V ≤ M.obj.nonvanishingLocus s)
    (h : M.obj.presheaf.map V.leTop.op t = r • M.obj.presheaf.map V.leTop.op s)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) {x y : Spec K.obj ⟶ Y} (hx : ⊤ ≤ x ⁻¹ᵁ V)
    (hy : ⊤ ≤ y ⁻¹ᵁ V) (hr : x.appLE V ⊤ hx r ≠ y.appLE V ⊤ hy r) :
    M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ s) ⊗ₜ[K.obj]
        M.obj.pointModuleValue y (y.pullbackSections M.obj ⊤ t) ≠
      M.obj.pointModuleValue x (x.pullbackSections M.obj ⊤ t) ⊗ₜ[K.obj]
        M.obj.pointModuleValue y (y.pullbackSections M.obj ⊤ s) := by
  have := hK.nontrivial
  rw [pointModuleValue_pullbackSections_eq_smul h x hx,
    pointModuleValue_pullbackSections_eq_smul h y hy, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  intro H
  have H' := PointModule.smul_tmul_injective hK
    (pointModuleValue_pullbackSections_ne_zero (hx.trans (x.preimage_mono hs)))
    (pointModuleValue_pullbackSections_ne_zero (hy.trans (y.preimage_mono hs))) H
  exact hr ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso K.obj).hom).injective H').symm

end PointModule

namespace''')
r('''  refine ⟨m, hm, σ, fun h0 ↦ ?_⟩
  exact pullbackSections_ne_zero_of_top_le (M := L.objTensorPow m) (hz _ hs)
    ((AddEquiv.map_eq_zero_iff _).mp ((hσ K x).symm.trans h0))
''','''  exact ⟨m, hm, σ, fun h0 ↦ pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow m)
    (hz _ hs) ((hσ K x).symm.trans h0)⟩
''')
i=s.index("  have := hK.nontrivial\n  let := hK.toField\n  have := hL"); j=s.index("end LineBundleClass")
s=s[:i]+r'''  have := hK.nontrivial
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  -- It is enough to find sections on `Y`.
  suffices H : ∃ m > 0, ∃ s t : Γ(tensorPow L.obj m, ⊤),
      (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ s) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ t) ≠
        (tensorPow L.obj m).pointModuleValue x (x.pullbackSections _ ⊤ t) ⊗ₜ[K.obj]
          (tensorPow L.obj m).pointModuleValue y (y.pullbackSections _ ⊤ s) by
    obtain ⟨m, hm, s, t, h⟩ := H
    obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
    obtain ⟨τ, hτ⟩ := exists_section_eval_eq (p := p) _ t
    refine ⟨m, hm, σ, τ, ?_⟩
    rwa [hσ, hσ, hτ, hτ]
  -- Choose an affine nonvanishing locus `Y_s` in which `x` lands.
  obtain ⟨D, hD, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨z, hz⟩ := exists_forall_mem_imp_top_le hK x
  obtain ⟨s, hs, hs'⟩ := h z
  by_cases hsy : y.pullbackSections (tensorPow L.obj D) ⊤ s = 0
  · -- If `s` vanishes at `y`, take a section `t` which does not.
    obtain ⟨w, hw⟩ := exists_forall_mem_imp_top_le hK y
    obtain ⟨t, ht, -⟩ := h w
    refine ⟨D, hD, s, t, ?_⟩
    rw [hsy, map_zero, TensorProduct.tmul_zero]
    let := hK.toField
    exact tmul_ne_zero
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hz _ hs))
      (pointModuleValue_pullbackSections_ne_zero (M := L.objTensorPow D) (hw _ ht))
  · -- Otherwise `y` lands in `Y_s` too, and some function `r` on `Y_s` separates `x` and `y`.
    have hy := top_le_of_pullbackSections_ne_zero (M := L.objTensorPow D) hK hsy
    obtain ⟨r, hr⟩ : ∃ r, x.appLE _ ⊤ (hz _ hs) r ≠ y.appLE _ ⊤ hy r := by
      by_contra! H
      exact hxy (eq_of_appLE_eq hs' (hz _ hs) hy (CommRingCat.hom_ext (RingHom.ext H)))
    obtain ⟨m, hm, s', t, hs₁, ht⟩ := exists_map_eq_smul_map L hD s r
    exact ⟨m, hm, s', t, pointModuleValue_tmul_ne_of_map_eq_smul (M := L.objTensorPow m) hs₁ ht hK
      (hz _ hs) hy hr⟩

'''+s[j:]
open(p,'w').write(s)
