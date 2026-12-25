D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/N1b/r2/'
s=open(D+'orig/AffineOpens.lean').read()
g=open(D+'orig/Gluing.lean').read()
hd=s[:s.index('/-- A quasi-compact scheme has')]
psm=s[s.index('/-- The restriction of sections of a perfect scheme from'):s.index('namespace PointModule.IsCartesian')]
vals=g[g.index('/-- The points `Spec Γ(Y, V) ⟶ Y` of a perfect scheme given'):g.index('omit [Y.IsPerfect p] [Fact p.Prime] in')]
mid=s[s.index('variable {N M : PointModule (perfectPoints p Y)}'):s.index('omit [Y.IsPerfect p] [Fact p.Prime] in')]
new='''variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p] {A B : PerfAlg.{u} p}

/-! ### The points given by the affine opens -/

'''+psm+'''/-! ### Values at the affine opens -/

'''+vals+'''namespace PointModule.IsCartesian

/-- **The quasi-coherent sheaf of a Cartesian module.** For a Cartesian module `M` on the functor of
points of a perfect scheme `Y`, there is a quasi-coherent sheaf on `Y` whose sections over the
affine opens `V` are the values of `M` at the points `Spec Γ(Y, V) ⟶ Y`. -/
theorem exists_isQuasicoherent_linearEquiv {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) : ∃ E : Y.Modules, E.IsQuasicoherent ∧
      ∃ e : ∀ V : Y.affineOpens, Γ(E, V) ≃ₗ[Γ(Y, V)]
          M.value (A := perfectSections p Y V) V.property.fromSpec,
        ∀ (V W : Y.affineOpens) (h : W ≤ V) (s : Γ(E, V)), e W (E.presheaf.map (homOfLE h).op s) =
          M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e V s) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := Scheme.Modules.exists_isQuasicoherent_restrictAffineOpens_iso _
    (isLocalizedModule_affineValues hM)
  exact ⟨E, hE, fun V ↦ ((PresheafOfModules.evaluation _ (op V)).mapIso e).toLinearEquiv,
    fun V W h s ↦ (PresheafOfModules.naturality_apply e.hom (homOfLE h).op s).trans
      (affineValues_map M h _)⟩

/-- Elements of the values of a Cartesian module at the affine opens glue: elements over affine
opens `W k` covering `V`, which agree on the affine opens contained in two of them, come from a
unique element over `V`. -/
private theorem existsUnique_restrict_perfectSectionsMap_eq {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) {V : Y.affineOpens} {κ : Type u} {W : κ → Y.affineOpens}
    (hWV : ∀ k, W k ≤ V) (hV : V.val ≤ ⨆ k, (W k).val)
    (s : ∀ k, M.value (A := perfectSections p Y (W k)) (W k).property.fromSpec)
    (hs : ∀ k l (D : Y.affineOpens) (h : D ≤ W k) (h' : D ≤ W l),
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (s k) =
        M.restrict (perfectSectionsMap p h') (map_perfectSectionsMap_fromSpec h') (s l)) :
    ∃! m : M.value (A := perfectSections p Y V) V.property.fromSpec, ∀ k,
      M.restrict (perfectSectionsMap p (hWV k)) (map_perfectSectionsMap_fromSpec (hWV k)) m =
        s k := by
  obtain ⟨E, -, e, he⟩ := hM.exists_isQuasicoherent_linearEquiv
  -- The elements are sections of a sheaf on `Y`.
  refine ((e V).bijective.existsUnique_iff.trans (existsUnique_congr fun t ↦
    forall_congr' fun k ↦ ?_)).mpr <| TopCat.Sheaf.existsUnique_gluing' ⟨E.presheaf, E.isSheaf⟩
      (fun k ↦ (W k).val) V (fun k ↦ homOfLE (hWV k)) hV (fun k ↦ (e (W k)).symm (s k))
      fun k l ↦ Scheme.Modules.sections_ext_of_isAffineOpen fun D hD hDW ↦ ?_
  · rw [← he, (e (W k)).eq_symm_apply]
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    refine (e ⟨D, hD⟩).injective (((he (W k) ⟨D, hD⟩ (hDW.trans inf_le_left) _).trans ?_).trans
      (he (W l) ⟨D, hD⟩ (hDW.trans inf_le_right) _).symm)
    rw [(e (W k)).apply_symm_apply, (e (W l)).apply_symm_apply]
    exact hs k l ⟨D, hD⟩ _ _

omit [Y.IsPerfect p] in
/-- **Elements of Cartesian modules descend along affine open covers.** For a point
`y : Spec B ⟶ Y`, the restriction maps from `B` to the sections over the members of a cover of
`Spec B` by affine opens are a descent family for every Cartesian module on the functor of points
of `Y`. -/
theorem isDescentFamily_of_iSup_eq_top {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) (y : Spec B.obj ⟶ Y) {κ : Type u} {W : κ → (Spec B.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) {f : ∀ k, B ⟶ perfectSections p (Spec B.obj) (W k)}
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec) : M.IsDescentFamily y f where
  exists_restrict_eq {z} hz s hs := by
    sorry
  eq_of_restrict_eq {K} g z hz m m' h := by
    sorry

end PointModule.IsCartesian

namespace PointModule.IsCartesian

'''+mid
open(D+'AffineOpens.lean','w').write(hd.replace('import TauCeti.AlgebraicGeometry.Scheme.Opens','import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing\nimport TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineOpens')+new+'\nend PointModule.IsCartesian\n\nend TauCeti\n')
