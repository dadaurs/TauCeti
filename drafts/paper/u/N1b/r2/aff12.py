D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('''/-! ### Values at the affine opens -/
''','''/-- For a point `y : Spec B ⟶ Y`, and an affine open `W` of `Spec B` which `y` maps into an affine
open `V` of `Y`, the restriction of `y` to `W` is a pullback of the point `Spec Γ(Y, V) ⟶ Y`. -/
private theorem exists_map_fromSpec_eq (y : Spec B.obj ⟶ Y) {W : (Spec B.obj).affineOpens}
    {V : Y.affineOpens} (h : W.val ≤ y ⁻¹ᵁ V.val) {f : B ⟶ perfectSections p (Spec B.obj) W}
    (hf : Spec.map f.hom = W.property.fromSpec) :
    ∃ a : perfectSections p Y V ⟶ perfectSections p (Spec B.obj) W,
      (perfectPoints p Y).map a V.property.fromSpec = (perfectPoints p Y).map f y := by
  obtain ⟨a, ha⟩ := V.property.exists_specMap_comp_fromSpec_eq
    (A := perfectSections p (Spec B.obj) W) (W.property.fromSpec ≫ y) (by
      rw [Scheme.Hom.comp_preimage, ← W.property.fromSpec_preimage_self]
      exact W.property.fromSpec.preimage_mono h)
  exact ⟨a, ha.trans congr($hf.symm ≫ y)⟩

/-! ### Values at the affine opens -/
''')
i=s.index('    choose c hc using fun k ↦ (W k)'); j=s.index('    refine (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd (fun _ ↦ rfl)\n')
s=s[:i]+'''    choose c hc using fun k ↦ exists_map_fromSpec_eq (Spec.map g.hom) (W := U k) le_rfl (hd k)
    have e (k : κ) : g ≫ d k = f k ≫ c k := by
      ext1
      refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
      exact ((hc k).symm.trans congr(_ ≫ $((hf k).symm))).trans (Spec.map_comp _ _).symm
'''+s[j:]
rep('omit [Y.IsPerfect p] in\n/-- A cover of `Spec K`','omit [Fact p.Prime] [Y.IsPerfect p] in\n/-- A cover of `Spec K`')
i=s.index('  choose d hd using fun U : {U'); j=s.index('include hθ in\n/-- **Morphisms of')
s=s[:i]+'''  choose d hd using fun U : {U : (Spec A.obj).affineOpens //
    ∃ W : Y.affineOpens, W.val ≤ V.val ∧ W.val ≤ V'.val ∧ U.val ≤ z ⁻¹ᵁ W.val} ↦
      U.val.property.exists_specMap_eq_fromSpec
  -- It suffices to compare over affine opens `U` of `Spec A` which `z` maps into an affine open `W`
  -- contained in `V` and `V'`.
  refine (hM.isDescentFamily_of_iSup_eq_top z hU hd).eq_of_restrict_eq (𝟙 A)
    ((perfectPoints p Y).map_id_apply _) fun ⟨U, W, hWV, hWV', hUW⟩ L s c w hw e ↦ ?_
  obtain ⟨q, hq⟩ := exists_map_fromSpec_eq z hUW (hd ⟨U, W, hWV, hWV', hUW⟩)
  have hqw : (perfectPoints p Y).map (q ≫ c) W.property.fromSpec = w := by
    rw [Functor.map_comp_apply, hq, ← Functor.map_comp_apply, ← e, Category.id_comp, hw]
  have haw : (perfectPoints p Y).map (a ≫ s) V.property.fromSpec = w := by
    rw [Functor.map_comp_apply, ha, hw]
  have hbw : (perfectPoints p Y).map (b ≫ s) V'.property.fromSpec = w := by
    rw [Functor.map_comp_apply, hb, hw]
  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha hw haw hφ
  have H := (map_restrict_of_le hθ hN hWV' (b ≫ s) (q ≫ c) hbw hqw ψ).mpr
    ((map_restrict_of_le hθ hN hWV (a ≫ s) (q ≫ c) haw hqw ψ).mp hψ') v
  exact (hψ _).symm.trans <| (congrArg ψ (N.restrict_restrict b s hb hw v)).trans <|
    H.trans (M.restrict_restrict b s hb hw _).symm

'''+s[j:]
i=s.index('  obtain ⟨a, ha⟩ := V.property.exists_specMap_comp_fromSpec_eq\n    (A := perfectSections p (Spec B.obj) W) (W.property.fromSpec ≫ y) (by', s.index('/-- **Morphisms of Cartesian modules on')); j=s.index('end IsCartesian\n\nend PointModule\n')
s=s[:i]+'''  exact ⟨V, exists_map_fromSpec_eq y hV (hf ⟨W, V, hV⟩)⟩

'''+s[j:]
open(f,'w').write(s)
