s=open('AffineOpens.lean').read()
s=s.replace('''perfect rings, and every point `Spec A ⟶ Y` factors through one of them locally on `Spec A`. So these
points are a v-covering family''','''perfect rings, and every point `Spec A ⟶ Y` factors through one of them locally on `Spec A`. So
these points are a v-covering family''')
open('AffineOpens.lean','w').write(s)
s=open('Gluing.lean').read()
def r(a,b,c=1):
    global s
    assert a in s, a[:60]
    s=s.replace(a,b,c)
r('''/-!
# Vector bundles on the functor of points of a perfect scheme
-/''','''/-!
# Vector bundles on the functor of points of a perfect scheme

Let `Y` be a perfect scheme. Every vector bundle `M` of rank `r` on the functor of points of `Y` on
perfect rings is the module `x ↦ Γ(Spec A, x^* E)` of a vector bundle `E` of rank `r` on `Y`
(`TauCeti.exists_pointModuleFunctor_iso`). With the full faithfulness of
`TauCeti.pointModuleFunctor`, and with `TauCeti.isVectorBundle_pointModuleFunctor`, this identifies
vector bundles on `Y` with families of finite projective modules over perfect rings which are
compatible with base change. In this way vector bundles on the perfections of projective schemes are
constructed from linear algebra over perfect rings, for example the determinant line bundle on the
Witt vector affine Schubert varieties.

The sections of `E` over an affine open `V` are the value of `M` at the point `Spec Γ(Y, V) ⟶ Y`.
These modules form a quasi-coherent sheaf, because `M` is compatible with base change to basic opens
(`AlgebraicGeometry.Scheme.Modules.exists_isQuasicoherent_restrictAffineOpens_iso`), and the
isomorphism of the module of points of `E` with `M` is glued from the affine opens
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`).

## Main declarations

* `TauCeti.exists_pointModuleFunctor_iso`: vector bundles of rank `r` on the functor of points of a
  perfect scheme come from vector bundles of rank `r` on the scheme.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/''')
r('''/-! ### The restriction to the affine opens -/''','''/-! ### Values at the affine opens -/''')
r('''/-- The points of a perfect scheme given by its affine opens, as a functor. -/''','''/-- The points `Spec Γ(Y, V) ⟶ Y` of a perfect scheme given by its affine opens, as a functor to the
category of points. -/''')
r('''/-- The restriction of a module on the functor of points of a perfect scheme to the affine opens. -/''','''/-- The values of a module on the functor of points of a perfect scheme at the affine opens, as a
presheaf of modules on the affine opens. -/''')
r('''private theorem affineValues_map''','''/-- The restriction maps of the presheaf of values at the affine opens are the transition maps. -/
private theorem affineValues_map''')
r('''private theorem isLocalizedModule_affineValues''','''/-- For a Cartesian module, the restriction maps to basic opens are localizations. -/
private theorem isLocalizedModule_affineValues''')
r('''    PresheafOfModulesOfCommRing.{u}
      ((Scheme.Modules.affineOpensInclusion Y).op ⋙ Y.presheaf) :=''','''    PresheafOfModulesOfCommRing.{u} (Y.affineOpensInclusion.op ⋙ Y.presheaf) :=''')
s=s.replace("(Scheme.Modules.affineOpensInclusion Y)","Y.affineOpensInclusion").replace("(Y.affineOpensInclusion.map g)","(Y.affineOpensInclusion.map g)")
r('''private theorem sectionsEquivValue_map''','''/-- Restriction of sections of `E` to a smaller affine open is the transition map of its module of
points. -/
private theorem sectionsEquivValue_map''')
r('''/-- The sections of `E` over an affine open `V` are''','''omit [Y.IsPerfect p] [Fact p.Prime] in
/-- The chart `Spec Γ(Y, V) ⟶ Y` acts on `Γ(Y, V)` as the identity, under
`Γ(Spec Γ(Y, V), ⊤) ≅ Γ(Y, V)`. -/
private theorem appLE_fromSpec_comp_ΓSpecIso_hom {V : Y.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge ≫ (Scheme.ΓSpecIso Γ(Y, V)).hom = 𝟙 _ := by
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _) (𝟙 (op ⊤)),
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The sections of `E` over an affine open `V` are''')
i=s.index("        rw [map_smulₛₗ, E.point"); j=s.index("    ((E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec).bij")
s=s[:i]+'''        rw [map_smulₛₗ, E.pointModuleValue_smul]
        exact congrArg (· • E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec _)
          congr($(appLE_fromSpec_comp_ΓSpecIso_hom V.property) r) }
'''+s[j:]
r('''/-- Vector bundles on a perfect scheme are the vector bundles on its functor of points. -/''','''/-- Vector bundles on the functor of points of a perfect scheme are isomorphic if their values at
the affine opens are, compatibly with restriction. -/
private theorem nonempty_iso_of_affineOpens {r : ℕ} {N M : PointModule (perfectPoints p Y)}
    (hN : N.IsVectorBundle r) (hM : M.IsVectorBundle r)
    (e : ∀ V : Y.affineOpens, N.value (A := perfectSections p Y V) V.property.fromSpec ≃ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y V) V.property.fromSpec)
    (he : ∀ (V W : Y.affineOpens) (h : W ≤ V) (n),
      e W (N.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) n) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e V n)) :
    Nonempty (N ≅ M) := by
  have (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A) := hN.projective x
  have (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A) := hM.projective x
  obtain ⟨φ, hφ, -⟩ := PointModule.IsCartesian.existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (e V).toLinearMap) he hN.isCartesian hM.isCartesian
  obtain ⟨ψ, hψ, -⟩ := PointModule.IsCartesian.existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (e V).symm.toLinearMap) (fun V W h m ↦ (e W).symm_apply_eq.mpr <| by
      simpa using (he V W h ((e V).symm m)).symm) hM.isCartesian hN.isCartesian
  have hY := isVCovering_fromSpec p Y
  refine ⟨⟨φ, ψ, hN.isCartesian.hom_ext_of_isVCovering hY hN.isCartesian fun V v ↦ ?_,
    hM.isCartesian.hom_ext_of_isVCovering hY hM.isCartesian fun V v ↦ ?_⟩⟩
  · exact (congrArg _ (hφ V v)).trans ((hψ V _).trans ((e V).symm_apply_apply v))
  · exact (congrArg _ (hψ V v)).trans ((hφ V _).trans ((e V).apply_symm_apply v))

/-- **Vector bundles on a perfect scheme are the vector bundles on its functor of points.** Every
vector bundle `M` of rank `r` on the functor of points of a perfect scheme `Y` on perfect rings is
the module of points `x ↦ Γ(Spec A, x^* E)` of a vector bundle `E` of rank `r` on `Y`. The converse
is `TauCeti.isVectorBundle_pointModuleFunctor`. -/''')
i=s.index("  have (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A) := hE'.projective x"); j=s.index("    (fun V ↦ (sectionsEquivValue (p := p) E V).symm.trans (e' V))")
s=s[:i]+"  refine ⟨E', hr, nonempty_iso_of_affineOpens hE' hM\n"+s[j:]
r("      exact he' h s\n  exact ⟨E', hr, ⟨i⟩⟩\n","      exact he' h s⟩\n")
open('Gluing.lean','w').write(s)
