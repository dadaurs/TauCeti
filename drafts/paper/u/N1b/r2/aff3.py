D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'HomGluing.lean'
s=open(f).read()
s=s.replace('private theorem restrict_restrict_of_comp_eq','theorem restrict_restrict_of_comp_eq')
open(f,'w').write(s)
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
rep('public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points\n','public import Mathlib.AlgebraicGeometry.Modules.Tilde\npublic import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points\n')
i=s.index('omit [Fact p.Prime] [Y.IsPerfect p] in\n/-- The transition maps along isom'); j=s.index('omit [Y.IsPerfect p] in\n/-- Elements of the values of a Cartesian module glue along an')
s=s[:i]+s[j:]
rep('''namespace PointModule.IsCartesian

/-- **The quasi''','''namespace PointModule

omit [Fact p.Prime] in
/-- The transition maps along isomorphisms are bijective. -/
private theorem bijective_restrict_iso_hom {F : PerfAlg.{u} p ⥤ Type u} (M : PointModule F)
    (e : A ≅ B) {x : F.obj A} {y : F.obj B} (h : F.map e.hom x = y) :
    Function.Bijective (M.restrict e.hom h) := by
  have h' : F.map e.inv y = x := by rw [← h, F.map_hom_inv_id_apply]
  exact Function.bijective_iff_has_inverse.mpr ⟨M.restrict e.inv h',
    fun m ↦ (M.restrict_restrict_of_comp_eq e.hom_inv_id h h' (by simp) m).trans
      (M.restrict_id x _ m),
    fun m ↦ (M.restrict_restrict_of_comp_eq e.inv_hom_id h' h (by simp) m).trans
      (M.restrict_id y _ m)⟩

namespace IsCartesian

/-- **The quasi''')
rep('''end PointModule.IsCartesian

namespace PointModule.IsCartesian

''','''/-! ### Gluing morphisms -/

''')
rep('end PointModule.IsCartesian\n','end IsCartesian\n\nend PointModule\n')
rep('''  · rw [← he, (e (W k)).eq_symm_apply]
''','''  · rw [(e (W k)).eq_symm_apply, he]
''')
rep('''  have hfD {k} (D : (Spec B.obj).affineOpens) (h : D ≤ W k) :
''','''  have hfD {k} {D : (Spec B.obj).affineOpens} (h : D ≤ W k) :
''')
i=s.index('  -- `B` is identified with the sect'); j=s.index('/-- **Elements of Cartesian modules descend')
s=s[:i]+'''  -- `B` is identified with the sections over the largest open.
  let t : B ≅ perfectSections p (Spec B.obj) T :=
    ObjectProperty.isoMk _ (Scheme.ΓSpecIso B.obj).symm
  have ht : Spec.map t.hom.hom = T.property.fromSpec :=
    ((IsAffineOpen.fromSpec_top _).trans (Scheme.isoSpec_Spec_inv _)).symm
  have htW (k : κ) : t.hom ≫ perfectSectionsMap p (le_top : W k ≤ T) = f k := by
    ext1
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    exact (congr(_ ≫ $ht).trans (map_perfectSectionsMap_fromSpec (p := p) _)).trans (hf k).symm
  refine ((M.bijective_restrict_iso_hom t (y := T.property.fromSpec ≫ y)
    congr($ht ≫ y)).existsUnique_iff.trans (existsUnique_congr fun m ↦
      forall_congr' fun k ↦ ?_)).mpr <| (hM.pullback (perfectPointsMap p y)
        ).existsUnique_restrict_perfectSectionsMap_eq (V := T) (fun _ ↦ le_top) hW.ge s
          fun k l D h h' ↦ hs k l _ _ _ _ _ _ <| ObjectProperty.hom_ext _ <|
            Spec.map_injective ((hfD h).trans (hfD h').symm)
  exact iff_of_eq (congrArg (· = s k) (M.restrict_restrict_of_comp_eq (htW k) _ _ _ m).symm)

omit [Y.IsPerfect p] in
'''+s[j:]
rep('''        (U k).property.fromSpec_preimage_self.ge
''','''        (Scheme.Hom.comp_preimage _ _ _ ▸ (U k).property.fromSpec_preimage_self.ge)
''')
open(f,'w').write(s)
