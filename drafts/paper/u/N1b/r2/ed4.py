D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'HomGluing.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
i=s.index('/-- A linear map between the values at `z` which extends `θ i` is'); j=s.index('section DescentFamily')
s=s[:i]+s[j:]
rep('''/-! ### Families of maps along which elements descend -/
''','''/-- If a linear map `φ : N_y → M_y` extends `θ : N_x → M_x` along `f : A ⟶ B`, then its extension
along `g : B ⟶ C` extends `θ` along `f ≫ g`. -/
theorem IsCartesian.exists_linearMap_restrict_comp (hN : N.IsCartesian) {f : A ⟶ B} (g : B ⟶ C)
    {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z)
    (h'' : F.map (f ≫ g) x = z) {θ : N.value x →ₗ[A.obj] M.value x}
    {φ : N.value y →ₗ[B.obj] M.value y}
    (hφ : ∀ n, φ (N.restrict f h n) = M.restrict f h (θ n)) :
    ∃ ψ : N.value z →ₗ[C.obj] M.value z,
      (∀ n, ψ (N.restrict g h' n) = M.restrict g h' (φ n)) ∧
        ∀ n, ψ (N.restrict (f ≫ g) h'' n) = M.restrict (f ≫ g) h'' (θ n) := by
  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict g h' φ
  exact ⟨ψ, hψ, fun n ↦ (congrArg ψ (N.restrict_restrict f g h h' n)).symm.trans <|
    (hψ _).trans <| (congrArg (M.restrict g h') (hφ n)).trans (M.restrict_restrict f g h h' _)⟩

/-! ### Families of maps along which elements descend -/
''')
rep('''  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ s) haw (θ i)
  refine (hN.map_restrict_eq a s ha hw haw hφ hψ _).symm.trans ?_
''','''  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha hw haw hφ
  refine (hψ _).symm.trans ?_
''')
rep("(a ≫ s) haw ψ hψ\n","(a ≫ s) haw ψ hψ'\n")
rep('''  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ s) haw (θ i)
  refine (hN.map_restrict_eq a s ha rfl haw hφ hψ _).symm.trans ?_
''','''  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha rfl haw hφ
  refine (hψ _).symm.trans ?_
''')
rep("_ haw hbw ψ hψ v","_ haw hbw ψ hψ' v")
open(f,'w').write(s)
f=D+'AffineOpens.lean'
s=open(f).read()
i=s.index('end IsCartesian\n\nend PointModule\n')
s=s[:i]+'''omit [Y.IsPerfect p] in
/-- A cover of `Spec K` by affine opens, each of which a point `z : Spec K ⟶ Y` landing in the opens
`V` and `V'` maps into an affine open contained in both. -/
private theorem iSup_affineOpens_le_preimage_inf_eq_top {K : PerfAlg.{u} p} (z : Spec K.obj ⟶ Y)
    {V V' : Y.Opens} (hV : ⊤ ≤ z ⁻¹ᵁ V) (hV' : ⊤ ≤ z ⁻¹ᵁ V') :
    ⨆ U : {U : (Spec K.obj).affineOpens //
      ∃ W : Y.affineOpens, W.val ≤ V ∧ W.val ≤ V' ∧ U.val ≤ z ⁻¹ᵁ W.val}, U.val.val = ⊤ := by
  refine top_le_iff.mp fun t _ ↦ ?_
  obtain ⟨W, hW, htW, hle⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z t) (U := V ⊓ V') ⟨hV trivial, hV' trivial⟩
  obtain ⟨U, hU, htU, hUW⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := z ⁻¹ᵁ W) htW
  exact Opens.mem_iSup.mpr
    ⟨⟨⟨U, hU⟩, ⟨W, hW⟩, hle.trans inf_le_left, hle.trans inf_le_right, hUW⟩, htU⟩

omit [Fact p.Prime] [Y.IsPerfect p] in
/-- A point which factors through the chart of an affine open lands in this open. -/
private theorem top_le_preimage_of_comp_fromSpec_eq {V : Y.Opens} (hV : IsAffineOpen V)
    {g : Spec A.obj ⟶ Spec Γ(Y, V)} {z : Spec A.obj ⟶ Y} (h : g ≫ hV.fromSpec = z) :
    ⊤ ≤ z ⁻¹ᵁ V := by
  rw [← h, Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
  exact le_rfl

include hθ in
/-- If a linear map between the values at `z` extends `θ V`, then it also extends `θ V'`, for every
affine open `V'` in which `z` lands. -/
private theorem map_restrict_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian)
    {V V' : Y.affineOpens} (a : perfectSections p Y V ⟶ A) (b : perfectSections p Y V' ⟶ A)
    {z : Spec A.obj ⟶ Y} (ha : (perfectPoints p Y).map a V.property.fromSpec = z)
    (hb : (perfectPoints p Y).map b V'.property.fromSpec = z)
    {φ : N.value z →ₗ[A.obj] M.value z}
    (hφ : ∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ V v)) (v) :
    φ (N.restrict b hb v) = M.restrict b hb (θ V' v) := by
  have hU := iSup_affineOpens_le_preimage_inf_eq_top z
    (top_le_preimage_of_comp_fromSpec_eq V.property ha)
    (top_le_preimage_of_comp_fromSpec_eq V'.property hb)
  choose d hd using fun U : {U : (Spec A.obj).affineOpens //
    ∃ W : Y.affineOpens, W.val ≤ V.val ∧ W.val ≤ V'.val ∧ U.val ≤ z ⁻¹ᵁ W.val} ↦
      U.val.property.exists_specMap_eq_fromSpec
  -- It suffices to compare over affine opens `U` of `Spec A` which `z` maps into an affine open `W`
  -- contained in `V` and `V'`.
  refine (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd (fun _ ↦ rfl) _ ?_).unique ?_ ?_
  all_goals sorry

include hθ in
/-- **Morphisms of Cartesian modules on a perfect scheme are glued from the affine opens.** Let `N`
and `M` be Cartesian modules on the functor of points of a perfect scheme `Y`. A family of linear
maps `θ V` between the values at the affine opens `V`, which is compatible with restriction to
smaller affine opens, comes from a unique morphism `N ⟶ M`. -/
theorem existsUnique_hom_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian) :
    ∃! φ : N ⟶ M, ∀ (V : Y.affineOpens) (v),
      appAt (A := perfectSections p Y V) φ V.property.fromSpec v = θ V v := by
  refine hN.existsUnique_hom_of_isDescentFamily (fun B y ↦ ?_) θ
    fun V V' K a b z ha hb φ hφ ↦ map_restrict_of_affineOpens hθ hN hM a b ha hb hφ
  -- The affine opens of `Spec B` which `y` maps into an affine open of `Y` cover `Spec B`.
  choose f hf using fun W : {W : (Spec B.obj).affineOpens //
    ∃ V : Y.affineOpens, W.val ≤ y ⁻¹ᵁ V.val} ↦ W.val.property.exists_specMap_eq_fromSpec
  refine ⟨_, _, f, hM.isDescentFamily_of_iSup_eq_top y y.iSup_affineOpens_le_preimage_eq_top hf,
    fun ⟨W, V, hV⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := V.property.exists_specMap_comp_fromSpec_eq
    (A := perfectSections p (Spec B.obj) W) (W.property.fromSpec ≫ y) (by
      rw [Scheme.Hom.comp_preimage, ← W.property.fromSpec_preimage_self]
      exact W.property.fromSpec.preimage_mono hV)
  exact ⟨V, a, ha.trans congr($((hf ⟨W, V, hV⟩).symm) ≫ y)⟩

'''+s[i:]
open(f,'w').write(s)
