p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
i=s.index("/-- A morphism from a nonempty scheme with a single"); j=s.index("/-- **A function on the nonvanishing")
s=s[:i]+r'''/-- A point `x` of `Y` with values in a field lands in every open containing its image. -/
private theorem exists_forall_mem_imp_top_le {K : CommRingCat.{u}} (hK : IsField K)
    (x : Spec K ⟶ Y) : ∃ z : Y, ∀ U : Y.Opens, z ∈ U → ⊤ ≤ x ⁻¹ᵁ U := by
  let := hK.toField
  let q : Spec K := (default : PrimeSpectrum K)
  refine ⟨x q, fun U hU q' _ ↦ ?_⟩
  -- The points of `Spec K` are by definition the points of the prime spectrum of `K`.
  have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact Subsingleton.elim q q' ▸ hU

'''+s[j:]
r("    have : IsIso (⊤ : Z.Opens).ι := inferInstance\n","    have : IsIso (⊤ : Z.Opens).ι := inferInstanceAs (IsIso Z.topIso.hom)\n")
r('''  rw [← hV t, h, map_smulₛₗ, hV, E.pointModuleValue_smul]
  rfl
''','''  rw [← hV t, h, map_smulₛₗ, hV]
  exact E.pointModuleValue_smul x _ _
''')
s=s.replace("(hL : (mk L).IsAmple)","(hL : (LineBundleClass.mk L).IsAmple)")
i=s.index("  let := hK.toField\n  obtain ⟨m, hm, h⟩")
j=s.index("/-- **Sections of powers of an ample line bundle separate")
s=s[:i]+r'''  have := hK.nontrivial
  obtain ⟨m, hm, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨z, hz⟩ := exists_forall_mem_imp_top_le hK x
  obtain ⟨s, hs, -⟩ := h z
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  refine ⟨m, hm, σ, fun h0 ↦ ?_⟩
  exact pullbackSections_ne_zero_of_top_le (M := L.objTensorPow m) (hz _ hs)
    ((AddEquiv.map_eq_zero_iff _).mp ((hσ K x).symm.trans h0))

'''+s[j:]
r("  sorry\n",r'''  have := hK.nontrivial
  let := hK.toField
  have := hL.compactSpace
  have := hL.quasiSeparatedSpace
  obtain ⟨D, hD, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨z, hz⟩ := exists_forall_mem_imp_top_le hK x
  obtain ⟨s, hs, hs'⟩ := h z
  have hx := hz _ hs
  by_cases hsy : y.pullbackSections (tensorPow L.obj D) ⊤ s = 0
  · -- If `s` vanishes at `y`, take a section `t` which does not.
    obtain ⟨w, hw⟩ := exists_forall_mem_imp_top_le hK y
    obtain ⟨t, ht, -⟩ := h w
    sorry
  · sorry
''')
open(p,'w').write(s)
