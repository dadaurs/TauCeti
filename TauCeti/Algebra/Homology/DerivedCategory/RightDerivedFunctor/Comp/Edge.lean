/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.NatTrans
import TauCeti.Algebra.Homology.DerivedCategory.KInjective.NatTrans
import TauCeti.Algebra.Homology.HomotopyCategory.CompIso

/-!
# The edge map to the right derived functor of a composite

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with K-injective
replacements, such that `F` sends K-injective complexes to K-injective complexes. For a complex `K`
in `C`, the edge map
`RG(F(K)) ⟶ R(F ⋙ G)(K)` (`CategoryTheory.Functor.rightDerivedFunctorEdgeh`) is the image under `RG`
of the comparison `F(K) ⟶ RF(K)`, followed by the inverse of the isomorphism
`R(F ⋙ G) ≅ RF ⋙ RG`. For the direct image `F = f_*` along a map `f : X ⟶ Y` and the sections `G`
over an open subset `V` of `Y`, it is the map `RΓ(V, f_* K) ⟶ RΓ(f⁻¹ V, K)`.

## Main results

* `CategoryTheory.Functor.comp_rightDerivedFunctorEdgeh_app`: the composite of the comparison
  `G(F(K)) ⟶ RG(F(K))` with the edge map is the comparison `(F ⋙ G)(K) ⟶ R(F ⋙ G)(K)`.
* `CategoryTheory.Functor.rightDerivedFunctorEdgeh_comp`: edge maps compose. For three functors `F`,
  `G` and `H`, the composite `RH(G(F(K))) ⟶ R(G ⋙ H)(F(K)) ⟶ R(F ⋙ G ⋙ H)(K)` is the edge map for
  `F ⋙ G` and `H`.
* `CategoryTheory.Functor.rightDerivedFunctorCompIso_hom_naturality_right` and
  `CategoryTheory.Functor.rightDerivedFunctorEdgeh_naturality_right`: the isomorphism
  `R(F ⋙ G) ≅ RF ⋙ RG` and the edge map are natural in `G`.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732), for the
  edge map of the Leray spectral sequence.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory TauCeti

universe w w' w'' w₃ v v' v'' v₃ u u' u'' u₃

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  [HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] {G' : D ⥤ E} [G'.Additive]
  (hF : ∀ I : CochainComplex C ℤ, I.IsKInjective →
    CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))

section Naturality

variable {G}

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is natural in `G`: it intertwines the transformations
induced by `β : G ⟶ G'`. -/
@[reassoc]
theorem rightDerivedFunctorCompIso_hom_naturality_right (β : G ⟶ G') :
    (F.rightDerivedFunctorCompIso G hF).hom ≫
        whiskerLeft F.rightDerivedFunctor (NatTrans.rightDerivedFunctor β) =
      NatTrans.rightDerivedFunctor (whiskerLeft F β) ≫
        (F.rightDerivedFunctorCompIso G' hF).hom := by
  refine rightDerived_ext _ (F ⋙ G).rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso C (.up ℤ)) _ _ _ ?_
  ext K
  have h : (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K ≫
      (NatTrans.mapHomotopyCategory β (.up ℤ)).app ((F.mapHomotopyCategory (.up ℤ)).obj K) =
      (NatTrans.mapHomotopyCategory (whiskerLeft F β) (.up ℤ)).app K ≫
        (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G')) (.up ℤ)).inv.app K := by
    have h := congr_app (F.mapHomotopyCategoryCompIso_hom_naturality_right (.up ℤ) β) K
    rw [NatTrans.comp_app, NatTrans.comp_app, whiskerLeft_app, ← Iso.app_hom, ← Iso.app_hom,
      ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    exact h
  have h' := Qh.congr_map h
  simp only [Functor.map_comp] at h'
  simp only [NatTrans.comp_app, whiskerLeft_app]
  rw [comp_rightDerivedFunctorCompIso_hom_app_assoc, NatTrans.naturality,
    NatTrans.rightDerivedFunctor_fach_app_assoc, NatTrans.rightDerivedFunctor_fach_app_assoc,
    comp_rightDerivedFunctorCompIso_hom_app, reassoc_of% h']

/-- The inverse `RF ⋙ RG ⟶ R(F ⋙ G)` of the comparison for a composite is natural in `G`. -/
@[reassoc]
theorem rightDerivedFunctorCompIso_inv_naturality_right (β : G ⟶ G') :
    (F.rightDerivedFunctorCompIso G hF).inv ≫
        NatTrans.rightDerivedFunctor (whiskerLeft F β) =
      whiskerLeft F.rightDerivedFunctor (NatTrans.rightDerivedFunctor β) ≫
        (F.rightDerivedFunctorCompIso G' hF).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    rightDerivedFunctorCompIso_hom_naturality_right]

end Naturality

/-- The edge map `RG(F(K)) ⟶ R(F ⋙ G)(K)`, natural in the complex `K` of the homotopy category, for
a functor `F` preserving K-injective complexes: the image under `RG` of the comparison
`F(K) ⟶ RF(K)`, followed by the inverse of the isomorphism `R(F ⋙ G) ≅ RF ⋙ RG`. -/
def rightDerivedFunctorEdgeh :
    F.mapHomotopyCategory (.up ℤ) ⋙ Qh ⋙ G.rightDerivedFunctor ⟶
      Qh ⋙ (F ⋙ G).rightDerivedFunctor :=
  whiskerRight F.rightDerivedFunctorUnith G.rightDerivedFunctor ≫
    whiskerLeft Qh (F.rightDerivedFunctorCompIso G hF).inv

/-- On a complex `K`, the edge map is the image under `RG` of the comparison `F(K) ⟶ RF(K)`,
followed by the inverse of the isomorphism `R(F ⋙ G) ≅ RF ⋙ RG`. -/
lemma rightDerivedFunctorEdgeh_app (K : HomotopyCategory C (.up ℤ)) :
    (F.rightDerivedFunctorEdgeh G hF).app K =
      G.rightDerivedFunctor.map (F.rightDerivedFunctorUnith.app K) ≫
        (F.rightDerivedFunctorCompIso G hF).inv.app (Qh.obj K) := by
  simp [rightDerivedFunctorEdgeh]

/-- The comparison `G(F(K)) ⟶ RG(F(K))` followed by the edge map `RG(F(K)) ⟶ R(F ⋙ G)(K)` is the
comparison for `F ⋙ G`. -/
@[reassoc]
theorem comp_rightDerivedFunctorEdgeh_app (K : HomotopyCategory C (.up ℤ)) :
    G.rightDerivedFunctorUnith.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        (F.rightDerivedFunctorEdgeh G hF).app K =
      Qh.map ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K) ≫
        (F ⋙ G).rightDerivedFunctorUnith.app K := by
  have h := F.comp_rightDerivedFunctorCompIso_hom_app G hF K
  rw [← cancel_epi (Qh.map ((F.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app K)),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, rightDerivedFunctorEdgeh_app, ← reassoc_of% h, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- The edge map `RG(F(K)) ⟶ R(F ⋙ G)(K)` is natural in `G`. -/
@[reassoc]
theorem rightDerivedFunctorEdgeh_naturality_right {G : D ⥤ E} [G.Additive] (β : G ⟶ G') :
    F.rightDerivedFunctorEdgeh G hF ≫
        whiskerLeft Qh (NatTrans.rightDerivedFunctor (whiskerLeft F β)) =
      whiskerLeft (F.mapHomotopyCategory (.up ℤ))
        (whiskerLeft Qh (NatTrans.rightDerivedFunctor β)) ≫
          F.rightDerivedFunctorEdgeh G' hF := by
  ext K
  have h := congr_app (F.rightDerivedFunctorCompIso_inv_naturality_right hF β) (Qh.obj K)
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  simp only [NatTrans.comp_app, whiskerLeft_app, rightDerivedFunctorEdgeh_app, Category.assoc, h]
  exact NatTrans.naturality_assoc _ _ _

section Comp

variable {E' : Type u₃} [Category.{v₃} E'] [Abelian E'] [HasDerivedCategory.{w₃} E']
  [HasKInjectiveResolutions E] (H : E ⥤ E') [H.Additive]
  (hG : ∀ I : CochainComplex D ℤ, I.IsKInjective →
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj I))

/-- **Edge maps compose.** If `F` and `G` preserve K-injective complexes, the composite
`RH(G(F(K))) ⟶ R(G ⋙ H)(F(K)) ⟶ R(F ⋙ G ⋙ H)(K)` of two edge maps is the edge map for `F ⋙ G`
and `H`, up to the identification `G(F(K)) ≅ (F ⋙ G)(K)`. -/
@[reassoc]
theorem rightDerivedFunctorEdgeh_comp (K : HomotopyCategory C (.up ℤ)) :
    (G.rightDerivedFunctorEdgeh H hG).app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        (F.rightDerivedFunctorEdgeh (G ⋙ H) hF).app K =
      H.rightDerivedFunctor.map (Qh.map
          ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K)) ≫
        ((F ⋙ G).rightDerivedFunctorEdgeh H fun I hI ↦ hG _ (hF I hI)).app K := by
  refine congr_app (natTrans_ext_of_isKInjective
    (τ := whiskerLeft (F.mapHomotopyCategory (.up ℤ)) (G.rightDerivedFunctorEdgeh H hG) ≫
      F.rightDerivedFunctorEdgeh (G ⋙ H) hF)
    (τ' := whiskerRight (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom
      (Qh ⋙ H.rightDerivedFunctor) ≫ (F ⋙ G).rightDerivedFunctorEdgeh H _) fun I hI ↦ ?_) K
  have : CochainComplex.IsKInjective
      ((G.mapHomotopyCategory (.up ℤ)).obj ((F.mapHomotopyCategory (.up ℤ)).obj I)).as :=
    hG _ (hF _ hI)
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.comp_map]
  rw [← cancel_epi (H.rightDerivedFunctorUnith.app
    ((G.mapHomotopyCategory (.up ℤ)).obj ((F.mapHomotopyCategory (.up ℤ)).obj I)))]
  have h := congrArg Qh.map (F.mapHomotopyCategoryCompIso_hom_app_comp (.up ℤ) G H I)
  have h' := H.rightDerivedFunctorUnith.naturality
      ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app I)
  simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj] at h h'
  rw [comp_rightDerivedFunctorEdgeh_app_assoc, comp_rightDerivedFunctorEdgeh_app, reassoc_of% h,
    ← reassoc_of% h', comp_rightDerivedFunctorEdgeh_app]
  -- the two sides differ by `(F ⋙ G) ⋙ H = F ⋙ G ⋙ H`, which holds by definition
  rfl

end Comp

end CategoryTheory.Functor
