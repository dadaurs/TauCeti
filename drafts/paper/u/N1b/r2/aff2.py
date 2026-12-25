D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
s=open(D+'AffineOpens.lean').read()
i=s.index('omit [Y.IsPerfect p] in\n/-- **Elements of Cartesian modules descend'); j=s.index('end PointModule.IsCartesian\n\nnamespace')
new='''omit [Fact p.Prime] [Y.IsPerfect p] in
/-- The transition maps along isomorphisms are bijective. -/
private theorem _root_.TauCeti.PointModule.bijective_restrict_of_isIso
    (M : PointModule (perfectPoints p Y)) (f : A ⟶ B) [IsIso f] {x : Spec A.obj ⟶ Y}
    {y : Spec B.obj ⟶ Y} (h : (perfectPoints p Y).map f x = y) :
    Function.Bijective (M.restrict f h) := by
  subst h
  have h' : (perfectPoints p Y).map (inv f) ((perfectPoints p Y).map f x) = x := by
    rw [← Functor.map_comp_apply, IsIso.hom_inv_id, Functor.map_id_apply]
  refine Function.bijective_iff_has_inverse.mpr ⟨M.restrict (inv f) h', fun m ↦ ?_, fun m ↦ ?_⟩
  · refine (M.restrict_restrict f (inv f) rfl h' m).trans ?_
    simp only [IsIso.hom_inv_id, M.restrict_id]
  · refine (M.restrict_restrict (inv f) f h' rfl m).trans ?_
    simp only [IsIso.inv_hom_id, M.restrict_id]

omit [Y.IsPerfect p] in
/-- Elements of the values of a Cartesian module glue along an affine open cover of `Spec B`. -/
private theorem existsUnique_restrict_eq_of_iSup_eq_top {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) {y : Spec B.obj ⟶ Y} {κ : Type u} {W : κ → (Spec B.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) {f : ∀ k, B ⟶ perfectSections p (Spec B.obj) (W k)}
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec)
    {z : ∀ k, (perfectPoints p Y).obj (perfectSections p (Spec B.obj) (W k))}
    (hz : ∀ k, (perfectPoints p Y).map (f k) y = z k) (s : ∀ k, M.value (z k))
    (hs : ∀ k l (E : PerfAlg.{u} p) (g₁ : perfectSections p (Spec B.obj) (W k) ⟶ E)
      (g₂ : perfectSections p (Spec B.obj) (W l) ⟶ E) (w : (perfectPoints p Y).obj E)
      (h₁ : (perfectPoints p Y).map g₁ (z k) = w) (h₂ : (perfectPoints p Y).map g₂ (z l) = w),
      f k ≫ g₁ = f l ≫ g₂ → M.restrict g₁ h₁ (s k) = M.restrict g₂ h₂ (s l)) :
    ∃! m : M.value y, ∀ k, M.restrict (f k) (hz k) m = s k := by
  let T : (Spec B.obj).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain rfl : z = fun k ↦ (W k).property.fromSpec ≫ y :=
    funext fun k ↦ (hz k).symm.trans congr($(hf k) ≫ y)
  have hfD {k} (D : (Spec B.obj).affineOpens) (h : D ≤ W k) :
      Spec.map (f k ≫ perfectSectionsMap p h).hom = D.property.fromSpec :=
    (Spec.map_comp _ _).trans <| congr(_ ≫ $(hf k)).trans (map_perfectSectionsMap_fromSpec h)
  -- `B` is identified with the sections over the largest open.
  obtain ⟨t, ht⟩ := T.property.exists_specMap_eq_fromSpec
  have : IsIso t := by
    sorry
  have hty : (perfectPoints p Y).map t y = T.property.fromSpec ≫ y := congr($ht ≫ y)
  refine ((M.bijective_restrict_of_isIso t hty).existsUnique_iff.trans (existsUnique_congr fun m ↦
    forall_congr' fun k ↦ ?_)).mpr <| (hM.pullback (perfectPointsMap p y)
      ).existsUnique_restrict_perfectSectionsMap_eq (V := T) (fun k ↦ le_top) hW.ge s
        fun k l D h h' ↦ hs k l _ _ _ _ _ _ <| ?_
  · sorry
  · ext1
    exact Spec.map_injective ((hfD D h).trans (hfD D h').symm)

omit [Y.IsPerfect p] in
/-- **Elements of Cartesian modules descend along affine open covers.** For a point
`y : Spec B ⟶ Y`, the restriction maps from `B` to the sections over the members of a cover of
`Spec B` by affine opens are a descent family for every Cartesian module on the functor of points
of `Y`. -/
private theorem isDescentFamily_of_iSup_eq_top {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) (y : Spec B.obj ⟶ Y) {κ : Type u} {W : κ → (Spec B.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) {f : ∀ k, B ⟶ perfectSections p (Spec B.obj) (W k)}
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec) : M.IsDescentFamily y f where
  exists_restrict_eq hz s hs := (hM.existsUnique_restrict_eq_of_iSup_eq_top hW hf hz s hs).exists
  eq_of_restrict_eq {K} g z _ m m' h := by
    -- The preimages of the affine opens `W k` are an affine open cover of `Spec K`.
    let U (k : κ) : (Spec K.obj).affineOpens :=
      ⟨Spec.map g.hom ⁻¹ᵁ (W k).val, (W k).property.preimage _⟩
    have hU : ⨆ k, (U k).val = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hW, Scheme.Hom.preimage_top]
    choose d hd using fun k ↦ (U k).property.exists_specMap_eq_fromSpec
    choose c hc using fun k ↦ (W k).property.exists_specMap_comp_fromSpec_eq (p := p)
      (A := perfectSections p _ (U k)) ((U k).property.fromSpec ≫ Spec.map g.hom)
        (U k).property.fromSpec_preimage_self.ge
    have e (k : κ) : g ≫ d k = f k ≫ c k := by
      ext1
      refine Spec.map_injective ?_
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        Spec.map_comp, Spec.map_comp, hf, hc, hd]
    refine (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd (fun _ ↦ rfl)
      (fun k ↦ M.restrict (d k) rfl m') fun k l E g₁ g₂ w h₁ h₂ H ↦ ?_).unique
      (fun k ↦ h k _ (d k) (c k) _ rfl (e k)) fun _ ↦ rfl
    refine (M.restrict_restrict (d k) g₁ rfl h₁ m').trans
      (Eq.trans ?_ (M.restrict_restrict (d l) g₂ rfl h₂ m').symm)
    simp only [H]

'''
s=s[:i]+new+s[j:]
open(D+'AffineOpens.lean','w').write(s)
