p='/tmp/claude-0/s/646376591868/scratchpad/paper/u/P6b/Ample.lean'
s=open(p).read()
a=s.index("/-- **A function on the nonvanishing locus of a section is a quotient")
s=s[:a]+r'''/-- **A function on the nonvanishing locus of a section is a quotient of sections.** For a section
`s` of a positive power of `L` and a function `r` on its nonvanishing locus `Y_s`, there are
sections `s'` and `t` of a positive power of `L` such that `s'` vanishes nowhere on `Y_s` and
`t = r • s'` there. -/
private theorem exists_map_eq_smul_map [CompactSpace Y] [QuasiSeparatedSpace Y]
    (L : InvertibleSheaf Y) {D : ℕ} (hD : 0 < D) (s : Γ(tensorPow L.obj D, ⊤))
    (r : Γ(Y, (tensorPow L.obj D).nonvanishingLocus s)) :
    ∃ m > 0, ∃ s' t : Γ(tensorPow L.obj m, ⊤),
      (tensorPow L.obj D).nonvanishingLocus s ≤ (tensorPow L.obj m).nonvanishingLocus s' ∧
      (tensorPow L.obj m).presheaf.map ((tensorPow L.obj D).nonvanishingLocus s).leTop.op t =
        r • (tensorPow L.obj m).presheaf.map
          ((tensorPow L.obj D).nonvanishingLocus s).leTop.op s' := by
  obtain ⟨n, hn, t, ht⟩ := ((Filter.eventually_gt_atTop 0).and
    (eventually_exists_map_eq_smul_tensorPowSection (by simpa using isCompact_univ)
      (by simpa using isQuasiSeparated_univ) s r)).exists
  -- Move `s ^ n` and the extension `t` of `r • s ^ n` along `(L^{⊗ D})^{⊗ n} ≅ L^{⊗ (D * n)}`.
  let φ := tensorPowMulIso L.obj D n
  refine ⟨D * n, Nat.mul_pos hD hn, φ.hom.app ⊤ (tensorPowSection s n), φ.hom.app ⊤ t, ?_, ?_⟩
  · rw [nonvanishingLocus_hom_app, nonvanishingLocus_tensorPowSection _ hn]
  · have hφ (z) := (φ.hom.mapPresheaf.naturality_apply
      ((tensorPow L.obj D).nonvanishingLocus s).leTop.op z).symm
    refine (hφ t).trans ((congrArg _ ht).trans ((φ.hom.app_smul _ _).trans ?_))
    rw [← map_tensorPowSection]
    exact congrArg (r • ·) (hφ _).symm

/-- Points of `Y` landing in an affine open `V` are equal if they agree on the functions on `V`. -/
private theorem eq_of_appLE_eq {Z : Scheme.{u}} [IsAffine Z] {x y : Z ⟶ Y} {V : Y.Opens}
    (hV : IsAffineOpen V) (hx : ⊤ ≤ x ⁻¹ᵁ V) (hy : ⊤ ≤ y ⁻¹ᵁ V)
    (h : x.appLE V ⊤ hx = y.appLE V ⊤ hy) : x = y := by
  have hZ := isAffineOpen_top Z
  have : Epi hZ.fromSpec := by
    have : IsIso (⊤ : Z.Opens).ι := inferInstance
    rw [← hZ.isoSpec_inv_ι]
    infer_instance
  rw [← cancel_epi hZ.fromSpec, ← hV.SpecMap_appLE_fromSpec x hZ hx,
    ← hV.SpecMap_appLE_fromSpec y hZ hy, h]

/-! ### Sections of the module of points -/

section PointModule

variable {p : ℕ}

/-- A global section `s` of `E` gives a section of the module of points of `E`, with value `x^* s`
at `x`. -/
private theorem exists_section_eval_eq (E : Y.Modules) (s : Γ(E, ⊤)) :
    ∃ σ : ((pointModuleFunctor p Y).obj E).sections, ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y),
      PointModule.eval σ x = E.pointModuleValue x (x.pullbackSections E ⊤ s) :=
  ⟨PointModule.mkSection (fun _ x ↦ E.pointModuleValue x (x.pullbackSectionsLE E ⊤ ⊤ le_top s))
      fun _ _ f _ _ h ↦ E.restrict_pointModuleValue_pullbackSectionsLE f h _ _ s,
    fun _ x ↦ (PointModule.eval_mkSection (F := perfectPoints p Y) _ _ x).trans
      (congrArg _ (x.pullbackSectionsLE_top E s))⟩

/-- If `t = r • s` on an open `V`, then `x^* t = r(x) • x^* s` for every point `x` landing in
`V`. -/
private theorem pointModuleValue_pullbackSections_eq_smul {E : Y.Modules} {V : Y.Opens}
    {s t : Γ(E, ⊤)} {r : Γ(Y, V)}
    (h : E.presheaf.map V.leTop.op t = r • E.presheaf.map V.leTop.op s) {A : PerfAlg.{u} p}
    (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ V) :
    E.pointModuleValue x (x.pullbackSections E ⊤ t) =
      (Scheme.ΓSpecIso A.obj).hom (x.appLE V ⊤ hx r) •
        E.pointModuleValue x (x.pullbackSections E ⊤ s) := by
  have hV (z : Γ(E, ⊤)) : x.pullbackSectionsLE E V ⊤ hx (E.presheaf.map V.leTop.op z) =
      x.pullbackSections E ⊤ z :=
    (x.pullbackSectionsLE_map E ⊤ ⊤ le_top V.leTop hx z).trans (x.pullbackSectionsLE_top E z)
  rw [← hV t, h, map_smulₛₗ, hV, E.pointModuleValue_smul]
  rfl

end PointModule

namespace LineBundleClass

variable {p : ℕ} {L : InvertibleSheaf Y} {K : PerfAlg.{u} p}

/-- **Sections of powers of an ample line bundle generate it at the points with values in a
field.** If `L` is ample on `Y`, then for every point `x : Spec K ⟶ Y` with values in a perfect
field `K` some section of a positive power of `L` is nonzero at `x`. -/
theorem IsAmple.exists_pointModule_eval_ne_zero (hL : (mk L).IsAmple) (hK : IsField K.obj)
    (x : (perfectPoints p Y).obj K) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 := by
  let := hK.toField
  obtain ⟨m, hm, h⟩ := L.exists_common_power_nonvanishing_cover hL
  obtain ⟨s, hs, -⟩ := h (Scheme.Hom.base x default)
  obtain ⟨σ, hσ⟩ := exists_section_eval_eq (p := p) _ s
  refine ⟨m, hm, σ, ?_⟩
  rw [hσ, Ne, map_eq_zero_iff _ (AddEquiv.injective _)]
  exact pullbackSections_ne_zero_of_top_le (M := L.objTensorPow m) (top_le_preimage_of_mem hs)

/-- **Sections of powers of an ample line bundle separate the points with values in a field.** If
`L` is ample on `Y` and `x ≠ y` are points of `Y` with values in a perfect field `K`, there are
sections `s` and `t` of a positive power of `L` with `s(x) ⊗ t(y) ≠ t(x) ⊗ s(y)`. -/
theorem IsAmple.exists_pointModule_eval_tmul_ne (hL : (mk L).IsAmple) (hK : IsField K.obj)
    {x y : (perfectPoints p Y).obj K} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[K.obj] PointModule.eval t y :
        _ ⊗[K.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[K.obj] PointModule.eval s y := by
  sorry

end LineBundleClass

end TauCeti.AlgebraicGeometry
'''
open(p,'w').write(s)
