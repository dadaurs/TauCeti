f='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/HomGluing.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('''variable {κ : Type*} {C : κ → PerfAlg.{u} p} {y : F.obj B} {f : ∀ k, B ⟶ C k}
  (hf : M.IsDescentFamily y f)

include hf in
/-- Images are unique, if a descent family consists of pullbacks of the points `x i`. -/''','''section DescentFamily

variable {κ : Type*} {C : κ → PerfAlg.{u} p} {y : F.obj B} {f : ∀ k, B ⟶ C k}
  (hf : M.IsDescentFamily y f) (hx : ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)

include hf hx in
/-- Images are unique at `y`, if `y` has a descent family consisting of pullbacks of the points
`x i`. -/''')
rep('''(hN : N.IsCartesian)
    (hx : ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y) {n''','''(hN : N.IsCartesian) {n''')
i=s.index('/-- Images exist at all points, if'); j=s.index('/-- **Morphisms from Cartesian modules glue along')
s=s[:i]+'''include hf hx in
/-- Images exist at `y`, if each `θ i` sends elements to their images, images are unique, and `y`
has a descent family consisting of pullbacks of the points `x i`. -/
private theorem exists_isImage (hN : N.IsCartesian) (hθ : ∀ i v, IsImage θ v (θ i v))
    (heq : ∀ {B : PerfAlg.{u} p} {y : F.obj B} {n : N.value y} {m m' : M.value y},
      IsImage θ n m → IsImage θ n m' → m = m') (n : N.value y) : ∃ m, IsImage θ n m := by
  have H (k : κ) : ∃ m, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) m := by
    obtain ⟨i, a, ha⟩ := hx k
    exact exists_isImage_of_map_eq hN hθ a ha _
  choose s hs using H
  -- The images over the members of the family are compatible, because images are unique.
  obtain ⟨m, hm⟩ := hf.exists_restrict_eq (fun _ ↦ rfl) s fun k l E g₁ g₂ w h₁ h₂ e ↦ by
    have hk := (hs k).restrict g₁ h₁
    have hl := (hs l).restrict g₂ h₂
    have hw : F.map (f k ≫ g₁) y = w := by rw [F.map_comp_apply, h₁]
    rw [N.restrict_restrict_of_comp_eq rfl rfl _ hw] at hk
    rw [N.restrict_restrict_of_comp_eq e.symm rfl _ hw] at hl
    exact heq hk hl
  exact ⟨m, .of_restrict hf hN fun k ↦ hm k ▸ hs k⟩

end DescentFamily

'''+s[j:]
rep('''    exact h.eq hf hN hC h'
  choose l hl using fun (B : PerfAlg.{u} p) (y : F.obj B) (n : N.value y) ↦
    exists_isImage hN hx hθ' n
''','''    exact h.eq hf hC hN h'
  have hex {B : PerfAlg.{u} p} (y : F.obj B) (n : N.value y) : ∃ m, IsImage θ n m := by
    obtain ⟨κ, C, f, hf, hC⟩ := hx y
    exact exists_isImage hf hC hN hθ' heq n
  choose l hl using fun (B : PerfAlg.{u} p) (y : F.obj B) ↦ hex y
''')
rep('''    fun φ ψ hφ hψ ↦ hN.hom_ext_of_isDescentFamily hx fun i v ↦ (hφ i v).trans (hψ i v).symm
''','''    fun φ ψ hφ hψ ↦ hom_ext fun _ _ n ↦ heq (isImage_appAt hN φ hφ n) (isImage_appAt hN ψ hψ n)
''')
i=s.index('variable (hx : IsVCovering x)'); j=s.index('/-- **Morphisms of Cartesian modules glue along v-cov')
s=s[:i]+s[j:]
rep('''theorem IsCartesian.existsUnique_hom_of_isVCovering (hN : N.IsCartesian) (hM : M.IsCartesian)
''','''theorem IsCartesian.existsUnique_hom_of_isVCovering (hN : N.IsCartesian) (hx : IsVCovering x)
    (hM : M.IsCartesian)
''')
rep('''  refine hN.existsUnique_hom_of_isDescentFamily (fun _ ↦ hx.exists_isDescentFamily hM) θ
    fun i j K a b z ha hb φ hφ v ↦ hM.eq_of_forall_isField fun L hL s ↦ ?_
''','''  refine hN.existsUnique_hom_of_isDescentFamily (fun B y ↦ ?_) θ
    fun i j K a b z ha hb φ hφ v ↦ hM.eq_of_forall_isField fun L hL s ↦ ?_
  · obtain ⟨κ, _, C, f, hf, hC⟩ := hx y
    exact ⟨κ, C, f, hM.isDescentFamily_of_isVCover y f hf, hC⟩
''')
rep('''(M.restrict_restrict b s hb rfl _).symm)

end Glue''','''(M.restrict_restrict b s hb rfl _).symm)

/-- Morphisms of Cartesian modules with flat target agree if they agree at the members of a
v-covering family of points. -/
theorem IsCartesian.hom_ext_of_isVCovering (hN : N.IsCartesian) (hx : IsVCovering x)
    (hM : M.IsCartesian) {φ ψ : N ⟶ M} (h : ∀ i v, appAt φ (x i) v = appAt ψ (x i) v) : φ = ψ :=
  (hN.existsUnique_hom_of_isVCovering hx hM (fun i ↦ (appAt ψ (x i)).hom)
    fun i _ K _ a b z ha hb _ hχ v ↦
      isImage_appAt hN ψ (fun _ _ ↦ rfl) v K b z hb i a ha _ hχ).unique h fun _ _ ↦ rfl

end Glue''')
open(f,'w').write(s)
