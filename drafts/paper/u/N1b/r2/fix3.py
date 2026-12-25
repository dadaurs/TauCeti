D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
s=open(D+'HomGluing.lean').read()
rep('''/-- The transition map along `f` as a map to `M_y` which is semi''','''/-- The composites of the transition maps along the two sides of a commutative square agree. -/
theorem restrict_restrict_eq_of_comp_eq (M : PointModule F) {B' : PerfAlg.{u} p} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (e : f ≫ g = f' ≫ g') {x : F.obj A} {y : F.obj B}
    {y' : F.obj B'} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z) (h₁ : F.map f' x = y')
    (h₂ : F.map g' y' = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict g' h₂ (M.restrict f' h₁ a) :=
  (M.restrict_restrict_of_comp_eq e h h' (by simp [h₁, h₂]) a).trans
    (M.restrict_restrict f' g' h₁ h₂ a).symm

/-- The transition map along `f` as a map to `M_y` which is semi''')
i=s.index('  have hn {P : PointModule F}'); j=s.index('  exact h k L c w _ i (a ≫ s) haw')
s=s[:i]+'''  rw [N.restrict_restrict_eq_of_comp_eq e hz hw rfl hcw,
    M.restrict_restrict_eq_of_comp_eq e hz hw rfl hcw]
'''+s[j:]
i=s.index('    have hk := (hs k)'); j=s.index('  exact ⟨m, .of_restrict hf hN')
s=s[:i]+'''    have hl := (hs l).restrict g₂ h₂
    rw [← N.restrict_restrict_eq_of_comp_eq e rfl h₁] at hl
    exact heq ((hs k).restrict g₁ h₁) hl
'''+s[j:]
i=s.index("    refine (hM.existsUnique_restrict_eq z d hd"); j=s.index('/-- **Morphisms of Cartesian modules glue along v-cov')
s=s[:i]+'''    exact (hM.existsUnique_restrict_eq z d hd (fun k ↦ M.restrict (d k) rfl m')
      fun k l E g₁ g₂ h ↦ M.restrict_restrict_eq_of_comp_eq h _ _ _ _ m').unique
        (fun k ↦ H k (D k) (d k) (c k) _ rfl (hc k)) fun k ↦ rfl

'''+s[j:]
open(D+'HomGluing.lean','w').write(s)
s=open(D+'AffineOpens.lean').read()
i=s.index("    refine (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd"); j=s.index('/-! ### Gluing morphisms -/')
s=s[:i]+'''    exact (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd (fun _ ↦ rfl)
      (fun k ↦ M.restrict (d k) rfl m') fun k l E g₁ g₂ w h₁ h₂ H ↦
        M.restrict_restrict_eq_of_comp_eq H rfl h₁ rfl h₂ m').unique
          (fun k ↦ h k _ (d k) (c k) _ rfl (e k)) fun _ ↦ rfl

'''+s[j:]
rep('public import Mathlib.AlgebraicGeometry.Modules.Sheaf','public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent\npublic import Mathlib.AlgebraicGeometry.Modules.Sheaf')
open(D+'AffineOpens.lean','w').write(s)
