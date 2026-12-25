/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.AffineOpens
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineOpens
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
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
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]

/-! ### Values at the affine opens -/

/-- The points `Spec Γ(Y, V) ⟶ Y` of a perfect scheme given by its affine opens, as a functor to the
category of points. -/
private noncomputable def affineOpensPoints (p : ℕ) [Fact p.Prime] (Y : Scheme.{u})
    [Y.IsPerfect p] : Y.affineOpens ⥤ (perfectPoints p Y).Elementsᵒᵖ where
  obj V := op ((perfectPoints p Y).elementsMk (perfectSections p Y V) V.property.fromSpec)
  map {W V} h := (Functor.Elements.homMk
    (x := (perfectPoints p Y).elementsMk (perfectSections p Y V) V.property.fromSpec)
    (y := (perfectPoints p Y).elementsMk (perfectSections p Y W) W.property.fromSpec)
    (perfectSectionsMap p h.le) (map_perfectSectionsMap_fromSpec h.le)).op
  map_id V := congrArg Quiver.Hom.op <| Functor.Elements.hom_ext <| by
    ext1
    exact Y.presheaf.map_id _
  map_comp f g := congrArg Quiver.Hom.op <| Functor.Elements.hom_ext <| by
    ext1
    exact Y.presheaf.map_comp (Y.affineOpensInclusion.map g).op
      (Y.affineOpensInclusion.map f).op

/-- The values of a module on the functor of points of a perfect scheme at the affine opens, as a
presheaf of modules on the affine opens. -/
private noncomputable def affineValues (M : PointModule (perfectPoints p Y)) :
    PresheafOfModulesOfCommRing.{u} (Y.affineOpensInclusion.op ⋙ Y.presheaf) :=
  (PresheafOfModules.pushforward (F := affineOpensPoints p Y)
    (R := pointRing (perfectPoints p Y) ⋙ forget₂ CommRingCat RingCat)
    { app _ := 𝟙 _
      naturality _ _ _ := rfl }).obj M

/-- The restriction maps of the presheaf of values at the affine opens are the transition maps. -/
private theorem affineValues_map (M : PointModule (perfectPoints p Y)) {V W : Y.affineOpens}
    (h : W ≤ V) (m : M.value (A := perfectSections p Y V) V.property.fromSpec) :
    (affineValues M).map (homOfLE h).op m =
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) m :=
  congr($(M.restrict_eq_map _ _) m).symm

/-- For a Cartesian module, the restriction maps to basic opens are localizations. -/
private theorem isLocalizedModule_affineValues {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) (V : Y.affineOpens) (f : Γ(Y, V)) :
    IsLocalizedModule (.powers f) ((affineValues M).map (homOfLE (Y.basicOpen_le f) :
        (⟨Y.basicOpen f, V.property.basicOpen f⟩ : Y.affineOpens) ⟶ V).op).hom := by
  have := V.property.isLocalization_basicOpen f
  let D : Y.affineOpens := ⟨Y.basicOpen f, V.property.basicOpen f⟩
  have hD : D ≤ V := Y.basicOpen_le f
  let := Module.compHom (M.value (A := perfectSections p Y D) D.property.fromSpec)
    (algebraMap Γ(Y, V) Γ(Y, D))
  have : IsScalarTower Γ(Y, V) Γ(Y, D) (M.value (A := perfectSections p Y D) D.property.fromSpec) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let l : M.value (A := perfectSections p Y V) V.property.fromSpec →ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y D) D.property.fromSpec :=
    ((affineValues M).map (homOfLE hD).op).hom
  exact (isLocalizedModule_iff_isBaseChange (.powers f) Γ(Y, D) l).mpr <|
    hM.isBaseChange (perfectSectionsMap p hD) (map_perfectSectionsMap_fromSpec hD) rfl
      fun m ↦ affineValues_map M hD m

omit [Y.IsPerfect p] [Fact p.Prime] in
/-- The chart `Spec Γ(Y, V) ⟶ Y` acts on `Γ(Y, V)` as the identity, under
`Γ(Spec Γ(Y, V), ⊤) ≅ Γ(Y, V)`. -/
private theorem appLE_fromSpec_comp_ΓSpecIso_hom {V : Y.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge ≫ (Scheme.ΓSpecIso Γ(Y, V)).hom = 𝟙 _ := by
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _) (𝟙 (op ⊤)),
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The sections of `E` over an affine open `V` are the value of its module of points at the point
`Spec Γ(Y, V) ⟶ Y`. -/
private noncomputable def sectionsEquivValue (E : Y.Modules) (V : Y.affineOpens) :
    Γ(E, V) ≃ₗ[Γ(Y, V)]
      ((pointModuleFunctor p Y).obj E).value (A := perfectSections p Y V) V.property.fromSpec :=
  have := V.property.isOpenImmersion_fromSpec
  .ofBijective
    { toFun s := E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec
        (V.property.fromSpec.pullbackSectionsLE E V ⊤ V.property.fromSpec_preimage_self.ge s)
      map_add' := by simp
      map_smul' r s := by
        rw [map_smulₛₗ, E.pointModuleValue_smul]
        exact congrArg (· • E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec _)
          congr($(appLE_fromSpec_comp_ΓSpecIso_hom V.property) r) }
    ((E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec).bijective.comp
      (V.property.fromSpec.bijective_pullbackSectionsLE_of_opensRange_eq E
        V.property.opensRange_fromSpec _))

/-- Restriction of sections of `E` to a smaller affine open is the transition map of its module of
points. -/
private theorem sectionsEquivValue_map (E : Y.Modules) {V W : Y.affineOpens} (h : W ≤ V)
    (s : Γ(E, V)) : sectionsEquivValue (p := p) E W (E.presheaf.map (homOfLE h).op s) =
      ((pointModuleFunctor p Y).obj E).restrict (perfectSectionsMap p h)
        (map_perfectSectionsMap_fromSpec h) (sectionsEquivValue (p := p) E V s) := by
  have hW : ⊤ ≤ W.property.fromSpec ⁻¹ᵁ V.val := W.property.fromSpec_preimage_self.ge.trans
    (W.property.fromSpec.preimage_mono h)
  refine Eq.trans ?_ (E.restrict_pointModuleValue_pullbackSectionsLE (perfectSectionsMap p h)
    (map_perfectSectionsMap_fromSpec (p := p) h) V.property.fromSpec_preimage_self.ge hW s).symm
  exact congrArg (E.pointModuleValue (A := perfectSections p Y W) W.property.fromSpec)
    (W.property.fromSpec.pullbackSectionsLE_map E V ⊤ hW (homOfLE h) _ s)

/-- Vector bundles on the functor of points of a perfect scheme are isomorphic if their values at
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
is `TauCeti.isVectorBundle_pointModuleFunctor`. -/
theorem exists_pointModuleFunctor_iso {r : ℕ} (M : PointModule (perfectPoints p Y))
    (hM : M.IsVectorBundle r) : ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := by
  obtain ⟨E, _, ⟨e⟩⟩ := Scheme.Modules.exists_isQuasicoherent_restrictAffineOpens_iso _
    (isLocalizedModule_affineValues hM.isCartesian)
  let e' (V : Y.affineOpens) : Γ(E, V) ≃ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y V) V.property.fromSpec :=
    (((PresheafOfModules.evaluation _ (op V)).mapIso e).toLinearEquiv)
  have he' {V W : Y.affineOpens} (h : W ≤ V) (s : Γ(E, V)) :
      e' W (E.presheaf.map (homOfLE h).op s) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e' V s) :=
    (PresheafOfModules.naturality_apply e.hom (homOfLE h).op s).trans (affineValues_map M h _)
  have hE : Scheme.Modules.isFiniteLocallyFree Y E :=
    E.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ by
      have := hM.finite (A := perfectSections p Y U) hU.fromSpec
      have := hM.projective (A := perfectSections p Y U) hU.fromSpec
      exact ⟨.equiv (e' ⟨U, hU⟩).symm, .of_equiv (e' ⟨U, hU⟩).symm⟩
  let E' : FiniteLocallyFreeSheaf Y := ⟨E, hE⟩
  have hr : ∀ y, E'.rank y = r := (E'.forall_rankAtStalk_sections_iff (P := (· = r))).mp
    fun V q ↦ (congrFun (Module.rankAtStalk_eq_of_equiv (e' V)) q).trans
      (hM.rank (A := perfectSections p Y V) V.property.fromSpec q)
  have hE' : ((pointModuleFunctor p Y).obj E).IsVectorBundle r :=
    isVectorBundle_pointModuleFunctor E' hr
  refine ⟨E', hr, nonempty_iso_of_affineOpens hE' hM
    (fun V ↦ (sectionsEquivValue (p := p) E V).symm.trans (e' V)) fun V W h v ↦ by
      obtain ⟨s, rfl⟩ := (sectionsEquivValue (p := p) E V).surjective v
      rw [← sectionsEquivValue_map, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact he' h s⟩

end TauCeti
