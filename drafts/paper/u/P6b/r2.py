s=open('rev/W.lean').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r('''import TauCeti.AlgebraicGeometry.Scheme.SectionValue
''','''import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
''')
i=s.index('# Ample line bundles'); j=s.index('The points and the values of sections')
s=s[:i]+'''# Ample line bundles separate the points with values in a perfect ring

Let `L` be an ample line bundle on a scheme `Y`, and let `A` be a perfect ring of characteristic
`p`. This file shows that at every point `x : Spec A ⟶ Y`, for `A ≠ 0`, some section of a power
`L^{⊗m}`, `m > 0`, is nonzero, and that these sections separate the points with values in `A`: if
`x ≠ y`, there are sections `s` and `t` of some `L^{⊗m}` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)` in
`x^* L^{⊗m} ⊗ y^* L^{⊗m}`. If `A` is a field and `s` and `t` have no common zero at `x` or `y`, this
says that the points `[s(x) : t(x)]` and `[s(y) : t(y)]` of the projective line are different.

'''+s[j:]
r('''For the separation, choose a section''','''For the separation, `Y` is separated and maps to perfect fields detect the elements of `A`, so `x`
and `y` stay different after a map from `A` to some perfect field. This reduces the statement to
points with values in a field. In that case choose a section''')
r('''  powers of an ample line bundle separate the points with values in a field.
''','''  powers of an ample line bundle separate the points with values in a perfect ring.
''')
r('''/-! ### Sections on the scheme -/
''','''/-! ### Points with values in fields -/

/-- Two different points of a separated scheme with values in a perfect ring stay different after a
map to some perfect field. -/
private theorem exists_isField_specMap_comp_ne {p : ℕ} [Fact p.Prime] [Y.IsSeparated]
    {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ Y} (hxy : x ≠ y) :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      Spec.map φ.hom ≫ x ≠ Spec.map φ.hom ≫ y := by
  by_contra! H
  refine hxy (ext_of_isSeparated_of_jointly_injective (Limits.terminal.from Y)
    (Limits.terminal.hom_ext _ _) (ι := Σ K : {K : PerfAlg.{u} p // IsField K.obj}, A ⟶ K.val)
    (fun i ↦ i.2.hom) (fun r hr ↦ ?_) fun i ↦ H _ i.1.property i.2)
  exact PerfAlg.eq_of_forall_isField fun K hK φ ↦ (hr ⟨⟨K, hK⟩, φ⟩).trans (map_zero _).symm

/-! ### Sections on the scheme -/
''')
r('''/-- A global section `s` of `E` gives''','''/-- An identity `s(x) ⊗ t(y) = t(x) ⊗ s(y)` between values of sections is preserved by the transition
maps. -/
private theorem eval_tmul_eval_eq_of_map_eq {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    {s t : M.sections} {A B : PerfAlg.{u} p} (f : A ⟶ B) {x y : F.obj A} {x' y' : F.obj B}
    (hx : F.map f x = x') (hy : F.map f y = y')
    (H : (PointModule.eval s x ⊗ₜ[A.obj] PointModule.eval t y : M.value x ⊗[A.obj] M.value y) =
      PointModule.eval t x ⊗ₜ[A.obj] PointModule.eval s y) :
    (PointModule.eval s x' ⊗ₜ[B.obj] PointModule.eval t y' : M.value x' ⊗[B.obj] M.value y') =
      PointModule.eval t x' ⊗ₜ[B.obj] PointModule.eval s y' := by
  have h := congrArg (TensorProduct.map
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hx))
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hy))) H
  simpa only [TensorProduct.map_tmul, ModuleCat.semilinearMapAddEquiv_symm_apply_apply,
    PointModule.restrict_eval] using h

/-- A global section `s` of `E` gives''')
i=s.index('/-- **Sections of powers of an ample line bundle are nonzero'); j=s.index('theorem IsAmple.exists_pointModule_eval_ne_zero')
s=s[:i]+'''/-- **Some section of a power of an ample line bundle is nonzero at a given point.** If `L` is ample
on `Y`, then for every point `x : Spec A ⟶ Y` with values in a nonzero perfect ring `A` some section
of a positive power of `L` is nonzero at `x`. -/
'''+s[j:]
i=s.index('/-- **Sections of powers of an ample line bundle separate')
s=s[:i]+'''/-- **Sections of powers of an ample line bundle separate the points with values in a perfect
ring.** If `L` is ample on `Y` and `x ≠ y` are points of `Y` with values in a perfect ring `A`, there
are sections `s` and `t` of a positive power of `L` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)`. -/
theorem IsAmple.exists_pointModule_eval_tmul_ne [Fact p.Prime]
    (hL : (LineBundleClass.mk L).IsAmple) {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ Y}
    (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[A.obj] PointModule.eval t y :
        _ ⊗[A.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[A.obj] PointModule.eval s y := by
  have := hL.isSeparated
  obtain ⟨K, hK, φ, hφ⟩ := exists_isField_specMap_comp_ne hxy
  obtain ⟨m, hm, s, t, h⟩ := exists_pointModuleValue_tmul_ne hL hK hφ
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  obtain ⟨τ, hτ⟩ := exists_section_eval_eq (p := p) _ t
  rw [← hσ, ← hσ, ← hτ, ← hτ] at h
  exact ⟨m, hm, σ, τ, fun H ↦ h (eval_tmul_eval_eq_of_map_eq φ rfl rfl H)⟩

end LineBundleClass

end TauCeti.AlgebraicGeometry
'''
r('''      x.sectionValue r •
        E.pointModuleValue x (x.pullbackSections E ⊤ s) := by''','''      x.sectionValue r • E.pointModuleValue x (x.pullbackSections E ⊤ s) := by''')
open('Ample2.lean','w').write(s)
