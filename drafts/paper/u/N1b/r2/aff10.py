D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
f=D+'AffineOpens.lean'
s=open(f).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80])
    s=s.replace(a,b)
i=s.index('/-- Elements of the values of a Cartesian module at the affine opens glue'); j=s.index('omit [Y.IsPerfect p] in\n/-- Elements of the values of a Cartesian module glue along an')
s=s[:i]+'''/-- For a morphism `y : X ⟶ Y` from a perfect scheme and affine opens `W ≤ V` of `X`, the point
`Spec Γ(X, W) ⟶ Y` is the pullback of the point `Spec Γ(X, V) ⟶ Y`. -/
private theorem map_perfectSectionsMap_fromSpec_comp {X Y : Scheme.{u}} [X.IsPerfect p]
    {V W : X.affineOpens} (h : W ≤ V) (y : X ⟶ Y) :
    (perfectPoints p Y).map (perfectSectionsMap p h) (V.property.fromSpec ≫ y) =
      W.property.fromSpec ≫ y :=
  (Category.assoc _ _ _).symm.trans congr($(map_perfectSectionsMap_fromSpec (p := p) h) ≫ y)

/-- Elements of the values of a Cartesian module glue over affine opens: for a morphism `y : X ⟶ Y`
from a perfect scheme, elements over affine opens `W k` of `X` covering `V`, which agree on the
affine opens contained in two of them, come from a unique element over `V`. -/
private theorem existsUnique_restrict_perfectSectionsMap_eq {X Y : Scheme.{u}} [X.IsPerfect p]
    {M : PointModule (perfectPoints p Y)} (hM : M.IsCartesian) (y : X ⟶ Y) {V : X.affineOpens}
    {κ : Type u} {W : κ → X.affineOpens} (hWV : ∀ k, W k ≤ V) (hV : V.val ≤ ⨆ k, (W k).val)
    (s : ∀ k, M.value (A := perfectSections p X (W k)) ((W k).property.fromSpec ≫ y))
    (hs : ∀ k l (D : X.affineOpens) (h : D ≤ W k) (h' : D ≤ W l),
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec_comp h y) (s k) =
        M.restrict (perfectSectionsMap p h') (map_perfectSectionsMap_fromSpec_comp h' y) (s l)) :
    ∃! m : M.value (A := perfectSections p X V) (V.property.fromSpec ≫ y), ∀ k,
      M.restrict (perfectSectionsMap p (hWV k)) (map_perfectSectionsMap_fromSpec_comp (hWV k) y) m =
        s k := by
  -- The elements are sections of a sheaf on `X`.
  obtain ⟨E, -, e, he⟩ := (hM.pullback (perfectPointsMap p y)).exists_isQuasicoherent_linearEquiv
  have he' {V W : X.affineOpens} (h : W ≤ V) (t : Γ(E, V)) :
      e W (E.presheaf.map (homOfLE h).op t) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec_comp h y) (e V t) :=
    (he V W h t).trans (restrict_pullback _ M _ _ _)
  refine ((e V).bijective.existsUnique_iff.trans (existsUnique_congr fun t ↦
    forall_congr' fun k ↦ ?_)).mpr <| TopCat.Sheaf.existsUnique_gluing' ⟨E.presheaf, E.isSheaf⟩
      (fun k ↦ (W k).val) V (fun k ↦ homOfLE (hWV k)) hV (fun k ↦ (e (W k)).symm (s k))
      fun k l ↦ Scheme.Modules.sections_ext_of_isAffineOpen fun D hD hDW ↦ ?_
  · rw [(e (W k)).eq_symm_apply]
    exact iff_of_eq (congrArg (· = s k) (he' (hWV k) t).symm)
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    refine (e ⟨D, hD⟩).injective (((he' (W := ⟨D, hD⟩) (hDW.trans inf_le_left) _).trans ?_).trans
      (he' (W := ⟨D, hD⟩) (hDW.trans inf_le_right) _).symm)
    rw [(e (W k)).apply_symm_apply, (e (W l)).apply_symm_apply]
    exact hs k l ⟨D, hD⟩ _ _

'''+s[j:]
i=s.index('  have H := (hM.pullback'); j=s.index('omit [Y.IsPerfect p] in\n/-- **Elements of Cartesian modules descend')
s=s[:i]+'''  refine ((M.bijective_restrict_iso_hom t (y := T.property.fromSpec ≫ y)
    congr($ht ≫ y)).existsUnique_iff.trans (existsUnique_congr fun m ↦ forall_congr' fun k ↦
      iff_of_eq (congrArg (· = s k) ?_))).mpr <|
        hM.existsUnique_restrict_perfectSectionsMap_eq y (V := T) hWT hW.ge s fun k l D h h' ↦
          hs k l _ _ _ _ _ _ <| ObjectProperty.hom_ext _ <|
            Spec.map_injective ((hfD h).trans (hfD h').symm)
  exact (M.restrict_restrict_of_comp_eq (htW k) _ _ _ m).symm

'''+s[j:]
rep('''  obtain rfl : z =''','''  have hWT (k : κ) : W k ≤ T := le_top (α := (Spec B.obj).Opens)
  obtain rfl : z =''')
rep('''(show W k ≤ T from le_top (α := (Spec B.obj).Opens))''','(hWT k)')
rep('''    (Spec.map_comp _ _).trans <| congr(_ ≫ $(hf k)).trans (map_perfectSectionsMap_fromSpec (p := p) h)
''','''    (Spec.map_comp _ _).trans <|
      congr(_ ≫ $(hf k)).trans (map_perfectSectionsMap_fromSpec (p := p) h)
''')
rep('      (Functor.map_comp_apply _ _ _ z).trans h₁\n','      ((perfectPoints p Y).map_comp_apply _ _ z).trans h₁\n')
open(f,'w').write(s)
