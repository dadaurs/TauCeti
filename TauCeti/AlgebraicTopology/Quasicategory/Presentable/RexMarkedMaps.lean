/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# Maps out of a simplicial set with marked cocones

Let `A` be a simplicial set with marked cocones of `κ`-small shapes. The simplicial copresheaf
`SSet.relationMaps` on the simplicial category of quasicategories `Y` with `κ`-small colimits
classifies the maps `A ⟶ Y` that send marked cocones to colimit cocones. It depends strictly
functorially on `A`, sends monomorphisms to Kan fibrations, and is corepresented by the saturated
replacements of `A`. We deduce its behaviour for strict colimits of simplicial sets with marked
cocones that are not saturated themselves.

## Main definitions

* `SSet.relationMapsRestrict`: restriction of maps along a morphism of generators and relations.
* `SSet.markedMaps`: maps out of a simplicial set with marked cocones, and
  `SSet.markedMapsRestrict`, its functoriality.
* `SSet.toMarkedMaps`: restriction of functors out of a saturated replacement.

## Main results

* `SSet.fibration_relationMapsRestrict_app`: restriction along a monomorphism is a Kan fibration.
* `SSet.rlp_toMarkedMaps_app`: the saturated replacements corepresent `SSet.markedMaps`.
* `SSet.exists_comp_toMarkedMaps_eq`: maps out of a saturated replacement of a strict colimit.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SimplicialCategory SimplicialNerve
  Simplicial Opposite EnrichedCategory HomotopicalAlgebra SSet.modelCategoryQuillen

universe w u w'

namespace SSet

open CatInftyΔ QCat

instance {κ : Cardinal.{w}} {ι : Type w'} {K : ι → SSet.{u}} {A : SSet.{u}}
    {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} (hK : IsCardinalShapeFamily κ K) {Y : QCat.{u}}
    (hY : IsRexObject.{w, u} κ Y) : Mono (relationMapsι (R := R) hK hY) :=
  inferInstanceAs (Mono (Subcomplex.ι _))

section Restrict

variable {κ : Cardinal.{w}} {ι : Type w'} {K : ι → SSet.{u}} {A B : SSet.{u}}
  {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} {R' : ∀ i, (join (K i) Δ[0] ⟶ B) → Prop}
  (hK : IsCardinalShapeFamily κ K) (a : A ⟶ B) (ha : ∀ i φ, R i φ → R' i (φ ≫ a))

lemma ihomObj₀Equiv_pre_app_app {Y : SSet.{u}} (F : ((ihom B).obj Y) _⦋0⦌) :
    ihomObj₀Equiv _ _ (((pre a).app Y).app _ F) = a ≫ ihomObj₀Equiv _ _ F := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma ihomObj₀Equiv_app_of_eq {Y Z : SSet.{u}} (v : Z ⟶ (ihom A).obj Y) (t : Z ⟶ (ihom B).obj Y)
    (a : A ⟶ B) (h : v = t ≫ (pre a).app Y) (x : Z _⦋0⦌) :
    ihomObj₀Equiv _ _ (v.app _ x) = a ≫ ihomObj₀Equiv _ _ (t.app _ x) := by
  rw [h, NatTrans.comp_app_apply, ihomObj₀Equiv_pre_app_app]

private lemma isColimitCocone_comp_of_eq {J Y : SSet.{u}} {F : A ⟶ Y} {G : B ⟶ Y} {a : A ⟶ B}
    (h : F = a ≫ G) {φ : join J Δ[0] ⟶ A} {φ' : join J Δ[0] ⟶ B} (hφ : φ ≫ a = φ')
    (hF : IsColimitCocone (φ ≫ F)) : IsColimitCocone (φ' ≫ G) := by
  rwa [← hφ, Category.assoc, ← h]

private lemma isEquivalence_map_evalAt_of_eq {Y Z : SSet.{u}} (v : Z ⟶ (ihom A).obj Y)
    (t : Z ⟶ (ihom B).obj Y) (a : A ⟶ B) (h : v = t ≫ (pre a).app Y) (y : A _⦋0⦌) {x : Z _⦋1⦌}
    (hx : (Edge.mk' (v.app _ x)).IsEquivalence) :
    ((Edge.mk' (t.app _ x)).map (evalAt (a.app _ y) Y)).IsEquivalence := by
  have h' : v ≫ evalAt y Y = t ≫ evalAt (a.app _ y) Y := by
    rw [h, Category.assoc, pre_app_comp_evalAt]
  exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (v.app _ x)).map (evalAt y Y))
    (e' := (Edge.mk' (t.app _ x)).map (evalAt (a.app _ y) Y))
    (congrArg (fun f : Z ⟶ Y ↦ f.app _ x) h')).1 (hx.map (evalAt y Y))

include ha in
private lemma range_relationSubcomplex_pre_le (Y : SSet.{u}) :
    Subcomplex.range ((relationSubcomplex K R' Y).ι ≫ (pre a).app Y) ≤
      relationSubcomplex K R Y := by
  obtain ⟨h₁, h₂⟩ := (range_le_relationSubcomplex_iff (relationSubcomplex K R' Y).ι).1
    (by rintro n _ ⟨x, rfl⟩; exact x.property)
  refine (range_le_relationSubcomplex_iff _).2 ⟨fun x i φ hφ ↦ ?_, fun x ↦ ?_⟩
  · have h := h₁ x i _ (ha i φ hφ)
    rw [Category.assoc, ← ihomObj₀Equiv_pre_app_app] at h
    exact h
  · exact (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' ((relationSubcomplex K R' Y).ι.app _ x)).map ((pre a).app Y)) rfl).1
        ((h₂ x).map _)

/-- Restriction along a map of generators that sends relations to relations. -/
noncomputable def relationMapsRestrict :
    SimplicialCopresheaf.Hom (relationMaps K R' hK) (relationMaps K R hK) where
  app Y := Subcomplex.lift ((relationSubcomplex K R' (toQCat.obj Y.obj.obj).obj).ι ≫
    (pre a).app (toQCat.obj Y.obj.obj).obj) (range_relationSubcomplex_pre_le a ha _)
  naturality Y Z := by
    refine (cancel_mono (relationSubcomplex K R (toQCat.obj Z.obj.obj).obj).ι).1 ?_
    have h₂ := eComp_eHomWhiskerRight SSet a (toQCat.obj Y.obj.obj).obj (toQCat.obj Z.obj.obj).obj
    rw [eHomWhiskerRight_eq, eHomWhiskerRight_eq] at h₂
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (Subcomplex.lift_ι _ (range_relationSubcomplex_le K R' hK Y Z)))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ (range_relationSubcomplex_le K R hK Y Z)))).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)).trans ?_
    ext n x
    rfl

@[reassoc]
lemma relationMapsRestrict_app_ι {Y : QCat.{u}} (hY : IsRexObject.{w, u} κ Y) :
    (relationMapsRestrict hK a ha).app (rexMk Y hY) ≫ relationMapsι hK hY =
      relationMapsι hK hY ≫ (pre a).app Y.obj :=
  Subcomplex.lift_ι _ (range_relationSubcomplex_pre_le a ha _)

private lemma isColimitCocone_comp_ihomObj₀Equiv_iff {J D Y : SSet.{u}} [Quasicategory Y]
    (φ : join J Δ[0] ⟶ D) {F G : ((ihom D).obj Y) _⦋0⦌} (e : Edge F G) (he : e.IsEquivalence) :
    IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ F) ↔ IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ G) := by
  have h (H : ((ihom D).obj Y) _⦋0⦌) : ((pre φ).app Y).app _ H =
      (ihomObj₀Equiv _ _).symm (φ ≫ ihomObj₀Equiv _ _ H) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_pre_app_app]
  exact isColimitCocone_iff_of_isEquivalence (a := (e.map _).ofEq (h F) (h G))
    ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map _))

/-- Restriction of maps along a monomorphism is a Kan fibration. -/
theorem fibration_relationMapsRestrict_app [Mono a] (Y : RexSimplicial.{w, u} κ) :
    Fibration ((relationMapsRestrict hK a ha).app Y) := by
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  let iA := relationMapsι (R := R) hK hY
  let iB := relationMapsι (R := R') hK hY
  have hι {D : SSet.{u}} {Q : ∀ i, (join (K i) Δ[0] ⟶ D) → Prop} {S : SSet.{u}}
      (l : S ⟶ (relationMaps K Q hK).obj (rexMk Y hY)) :
      (∀ x i φ, Q i φ → IsColimitCocone (φ ≫ ihomObj₀Equiv D Y.obj
        ((l ≫ relationMapsι hK hY).app _ x))) ∧
        ∀ x, (Edge.mk' ((l ≫ relationMapsι hK hY).app _ x)).IsEquivalence :=
    (range_le_relationSubcomplex_iff _).1 (by rintro n _ ⟨x, rfl⟩; exact (l.app n x).property)
  let r := (relationMapsRestrict hK a ha).app (rexMk Y hY)
  have hr : r ≫ iA = iB ≫ (pre a).app Y.obj := relationMapsRestrict_app_ι hK a ha hY
  let cA := Subcomplex.lift iA ((range_le_core_iff _).2 (hι (𝟙 _)).2)
  let cB := Subcomplex.lift iB ((range_le_core_iff _).2 (hι (𝟙 _)).2)
  have hc : r ≫ cA = cB ≫ core.map ((pre a).app Y.obj) := by
    rw [← cancel_mono (core _).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      core.map_ι, Subcomplex.lift_ι_assoc, hr]
  change Fibration r
  rw [fibration_iff, rlp_J_iff]
  intro n i
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq (t ≫ cB) Λ[n + 1, i].ι (core.map ((pre a).app Y.obj)) (b ≫ cA) :=
    ⟨by rw [Category.assoc, ← hc, sq.w_assoc]⟩
  have : sq'.HasLift := inferInstance
  let l := sq'.lift ≫ (core _).ι
  have hl : Λ[n + 1, i].ι ≫ l = t ≫ iB := by
    rw [sq'.fac_left_assoc, Category.assoc, Subcomplex.lift_ι]
  have he (x : Δ[n + 1] _⦋1⦌) : (Edge.mk' (l.app _ x)).IsEquivalence :=
    (Edge.edge_mem_core_iff (Edge.mk' _)).1 (sq'.lift.app _ x).property
  have hx (x : Δ[n + 1] _⦋0⦌) (j φ) (hφ : R' j φ) :
      IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ (l.app _ x)) := by
    -- The vertex `x` is joined by an edge to a vertex of the horn.
    obtain ⟨k, hk⟩ := exists_ne i
    let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := (horn.ι i k hk).app _ (stdSimplex.obj₀Equiv.symm 0)
    have hv : IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ (l.app _ (Λ[n + 1, i].ι.app _ v))) := by
      rw [← NatTrans.comp_app_apply, hl]
      exact (hι t).1 v j φ hφ
    obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective (Λ[n + 1, i].ι.app _ v)
    obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    rw [← ha] at hv
    let e (a c : Fin (n + 2)) (h : a ≤ c) :
        Edge (X := Δ[n + 1]) (stdSimplex.obj₀Equiv.symm a) (stdSimplex.obj₀Equiv.symm c) :=
      Edge.mk (stdSimplex.edge.{u} (n + 1) a c h) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    have he' (a c h) : ((e a c h).map l).IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.map_edge, Edge.mk'_edge])).2
        (he (e a c h).edge)
    obtain h | h := le_total a c
    · exact (isColimitCocone_comp_ihomObj₀Equiv_iff φ _ (he' a c h)).1 hv
    · exact (isColimitCocone_comp_ihomObj₀Equiv_iff φ _ (he' c a h)).2 hv
  let g : Δ[n + 1] ⟶ (relationMaps K R' hK).obj (rexMk Y hY) :=
    Subcomplex.lift l ((range_le_relationSubcomplex_iff _).2 ⟨hx, he⟩)
  have hg : g ≫ iB = l := Subcomplex.lift_ι _ _
  refine ⟨⟨g, ?_, ?_⟩⟩
  · refine (cancel_mono (relationSubcomplex K R' Y.obj).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans hl)
  · refine (cancel_mono (relationSubcomplex K R Y.obj).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hr).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
    rw [Category.assoc, ← core.map_ι, sq'.fac_right_assoc, Category.assoc, Subcomplex.lift_ι]
    rfl

end Restrict

section Marked

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}} {T : ι → SSet.{w}}
  (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i)) (hκ : Cardinal.aleph0 < κ)
  (hK : IsCardinalShapeFamily κ K)

/-- The simplicial copresheaf of the maps out of a simplicial set with marked cocones that send
marked cocones to colimit cocones. -/
noncomputable abbrev markedMaps (A : ShapeMarked T) :
    SimplicialCopresheaf (RexSimplicial.{w, max w u} κ) :=
  relationMaps K ((ShapeMarked.uliftFunctor.{w, u} e).obj A).relations hK

/-- Restriction of maps along a morphism of simplicial sets with marked cocones. -/
noncomputable def markedMapsRestrict {A B : ShapeMarked T} (f : A ⟶ B) :
    SimplicialCopresheaf.Hom (markedMaps e hK B) (markedMaps e hK A) :=
  relationMapsRestrict hK ((ShapeMarked.uliftFunctor.{w, u} e).map f).right (by
    rintro i _ ⟨m, rfl⟩
    exact ⟨_, (ShapeMarked.marked_comp ((ShapeMarked.uliftFunctor.{w, u} e).map f) m).symm⟩)

lemma markedMapsRestrict_app_ι {A B : ShapeMarked T} (f : A ⟶ B) {Y : QCat.{max w u}}
    (hY : IsRexObject.{w, max w u} κ Y) :
    (markedMapsRestrict e hK f).app (rexMk Y hY) ≫ relationMapsι hK hY =
      relationMapsι hK hY ≫ (pre (uliftFunctor.{u}.map f.right)).app Y.obj :=
  relationMapsRestrict_app_ι hK _ _ hY

/-- Restriction of maps along a monomorphism is a Kan fibration. -/
theorem fibration_markedMapsRestrict_app {A B : ShapeMarked T} (f : A ⟶ B)
    (hf : Mono (uliftFunctor.{u}.map f.right)) (Y : RexSimplicial.{w, max w u} κ) :
    Fibration ((markedMapsRestrict e hK f).app Y) :=
  have : Mono ((ShapeMarked.uliftFunctor.{w, u} e).map f).right := hf
  fibration_relationMapsRestrict_app hK _ _ Y

/-- Restriction along a morphism `q : A ⟶ S` to a saturated object, from the maps out of `S` that
preserve `κ`-small colimits to the maps out of `A` that send marked cocones to colimit cocones. -/
noncomputable def toMarkedMaps {A : ShapeMarked T} {S : (saturated e).FullSubcategory}
    (q : A ⟶ S.obj) : SimplicialCopresheaf.Hom (.corepresentable ((saturatedToRex e hκ hK).obj S))
      (markedMaps e hK A) :=
  corepresentableToRelationMaps (B := saturatedQCat e S) hK
    (k := ((ShapeMarked.uliftFunctor.{w, u} e).map q).right) _ (by
      rintro i _ ⟨m, rfl⟩
      exact (congrArg (IsColimitCocone (X := uliftFunctor.{u}.obj S.obj.right))
        (ShapeMarked.marked_comp ((ShapeMarked.uliftFunctor.{w, u} e).map q) m)).mpr
          (S.property.isColimitCocone _))

lemma toMarkedMaps_app_ι {A : ShapeMarked T} {S : (saturated e).FullSubcategory} (q : A ⟶ S.obj)
    {Y : QCat.{max w u}} (hY : IsRexObject.{w, max w u} κ Y) :
    (toMarkedMaps e hκ hK q).app (rexMk Y hY) ≫ relationMapsι hK hY =
      rexι (isRexObject_saturatedQCat hκ hK S) hY ≫
        (pre (uliftFunctor.{u}.map q.right)).app Y.obj :=
  corepresentableToRelationMaps_app_ι hK _ _ hY

/-- **Saturated replacements corepresent marked maps.** -/
theorem rlp_toMarkedMaps_app {A : ShapeMarked T} {S : (saturated e).FullSubcategory}
    (q : A ⟶ S.obj) (hq : IsColimitCellular e q) (Y : RexSimplicial.{w, max w u} κ) :
    (MorphismProperty.monomorphisms SSet).rlp ((toMarkedMaps e hκ hK q).app Y) :=
  (S.property.isColimitPresentation
    ((ShapeMarked.uliftFunctor.{w, u} e).map q) hq).rlp_toRelationMaps_app
      (B := saturatedQCat e S) hK (isRexObject_saturatedQCat hκ hK S) Y

private lemma comp_eq_comp_of_mono {C₀ C₁ Q₀ Q₁ F₀ F₁ G₀ G₁ : SSet.{u}} (ι₀ : Q₀ ⟶ F₀) [Mono ι₀]
    {r : Q₁ ⟶ Q₀} {ι₁ : Q₁ ⟶ F₁} {p : F₁ ⟶ F₀} (h₁ : r ≫ ι₀ = ι₁ ≫ p) {m₁ : C₁ ⟶ Q₁}
    {j₁ : C₁ ⟶ G₁} {p₁ : G₁ ⟶ F₁} (h₂ : m₁ ≫ ι₁ = j₁ ≫ p₁) {h : C₁ ⟶ C₀} {j₀ : C₀ ⟶ G₀}
    {p' : G₁ ⟶ G₀} (h₃ : h ≫ j₀ = j₁ ≫ p') {m₀ : C₀ ⟶ Q₀} {p₀ : G₀ ⟶ F₀}
    (h₄ : m₀ ≫ ι₀ = j₀ ≫ p₀) (h₅ : p₁ ≫ p = p' ≫ p₀) : m₁ ≫ r = h ≫ m₀ := by
  rw [← cancel_mono ι₀, Category.assoc, Category.assoc, h₁, h₄, reassoc_of% h₂, reassoc_of% h₃, h₅]

/-- Restriction to saturated replacements is natural. -/
lemma toMarkedMaps_app_comp {A B : ShapeMarked T} {S S' : (saturated e).FullSubcategory}
    (f : A ⟶ B) (q : A ⟶ S.obj) (q' : B ⟶ S'.obj) (g : S ⟶ S') (h : f ≫ q' = q ≫ g.hom)
    (Y : RexSimplicial.{w, max w u} κ) :
    (toMarkedMaps e hκ hK q').app Y ≫ (markedMapsRestrict e hK f).app Y =
      eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map g) Y ≫
        (toMarkedMaps e hκ hK q).app Y := by
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  have h₇ : f.right ≫ q'.right = q.right ≫ g.hom.right := congrArg CommaMorphism.right h
  have h₆ : uliftFunctor.{u}.map f.right ≫ uliftFunctor.{u}.map q'.right =
      uliftFunctor.{u}.map q.right ≫ uliftFunctor.{u}.map g.hom.right := by
    rw [← Functor.map_comp, h₇, Functor.map_comp]
  have h₁ := markedMapsRestrict_app_ι e hK f hY
  have h₂ := toMarkedMaps_app_ι e hκ hK q' hY
  have h₄ := toMarkedMaps_app_ι e hκ hK q hY
  have h₃ : eHomWhiskerRight SSet ((saturatedToRex e hκ hK).map g) (rexMk Y hY) ≫ _ = _ :=
    eHomWhiskerRight_rexHom_rexι
      (isRexObject_saturatedQCat hκ hK S) (isRexObject_saturatedQCat hκ hK S') hY
      (saturatedQCatMap e g) (preservesCardinalSmallColimits_saturatedQCatMap hK g)
  have h₅ : (pre (uliftFunctor.{u}.map q'.right)).app Y.obj ≫
      (pre (uliftFunctor.{u}.map f.right)).app Y.obj =
      (pre (uliftFunctor.{u}.map g.hom.right)).app Y.obj ≫
      (pre (uliftFunctor.{u}.map q.right)).app Y.obj := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h₆]
  exact comp_eq_comp_of_mono (relationMapsι hK hY) h₁ h₂ h₃ h₄ h₅

section Colimit

variable {W : Type w} [SmallCategory W] (V : W ⥤ ShapeMarked T) {c₀ : Cocone V}
  (hc₀ : IsColimit c₀)

include hc₀ in
/-- **Marked maps out of a colimit** are compatible families of marked maps. -/
theorem existsUnique_markedMaps_of_isColimit (Y : RexSimplicial.{w, max w u} κ)
    {Z : SSet.{max w u}} (v : ∀ j, Z ⟶ (markedMaps e hK (V.obj j)).obj Y)
    (hv : ∀ ⦃j j' : W⦄ (g : j ⟶ j'), v j' ≫ (markedMapsRestrict e hK (V.map g)).app Y = v j) :
    ∃! l : Z ⟶ (markedMaps e hK c₀.pt).obj Y,
      ∀ j, l ≫ (markedMapsRestrict e hK (c₀.ι.app j)).app Y = v j := by
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have hc₁ : IsColimit ((Comma.snd _ _ ⋙ uliftFunctor.{u}).mapCocone c₀) :=
    isColimitOfPreserves _ hc₀
  have hpre {M N : ShapeMarked T} (g : M ⟶ N) {Z' : SSet.{max w u}}
      (z : Z' ⟶ (markedMaps e hK N).obj (rexMk Y hY)) :
      (z ≫ (markedMapsRestrict e hK g).app (rexMk Y hY)) ≫ relationMapsι hK hY =
        (z ≫ relationMapsι hK hY) ≫ (pre (uliftFunctor.{u}.map g.right)).app Y.obj :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (markedMapsRestrict_app_ι e hK g hY)).trans
      (Category.assoc _ _ _).symm)
  let s : uliftFunctor.{u}.obj c₀.pt.right ⟶ (ihom Z).obj Y.obj := hc₁.desc
    { pt := (ihom Z).obj Y.obj
      ι :=
        { app j := ihomSwapEquiv _ Z Y.obj (v j ≫ relationMapsι hK hY)
          naturality j j' g := by
            refine (ihomSwapEquiv_comp_pre_app _ _).symm.trans ?_
            refine (congrArg _ ((hpre (V.map g) (v j')).symm.trans
              (congrArg (· ≫ relationMapsι hK hY) (hv g)))).trans ?_
            exact (Category.comp_id _).symm } }
  let a (j : W) : uliftFunctor.{u}.obj (V.obj j).right ⟶ uliftFunctor.{u}.obj c₀.pt.right :=
    uliftFunctor.{u}.map (c₀.ι.app j).right
  have hs (j : W) : a j ≫ s = ihomSwapEquiv _ Z Y.obj (v j ≫ relationMapsι hK hY) := hc₁.fac _ j
  obtain ⟨t, ht⟩ := (ihomSwapEquiv _ Z Y.obj).surjective s
  have htj (j : W) : v j ≫ relationMapsι hK hY = t ≫ (pre (a j)).app Y.obj :=
    (ihomSwapEquiv _ Z Y.obj).injective ((hs j).symm.trans
      ((congrArg (a j ≫ ·) ht.symm).trans (ihomSwapEquiv_comp_pre_app _ _).symm))
  have hv' (j : W) := (range_le_relationSubcomplex_iff
    (R := (U.obj (V.obj j)).relations) (v j ≫ relationMapsι hK hY)).1
      (by rintro n _ ⟨x, rfl⟩; exact ((v j).app n x).property)
  have hrange : Subcomplex.range t ≤ relationSubcomplex K (U.obj c₀.pt).relations Y.obj := by
    refine (range_le_relationSubcomplex_iff _).2 ⟨?_, fun x ↦ ?_⟩
    · rintro x i _ ⟨m, rfl⟩
      obtain ⟨j, m', hm'⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (Comma.fst (𝟭 (Discrete ι ⥤ Type w)) (shapeHom T) ⋙
          (CategoryTheory.evaluation (Discrete ι) (Type w)).obj ⟨i⟩) hc₀)
        ((ShapeMarked.uliftLabelEquiv e c₀.pt i) m)
      have h₀ := ihomObj₀Equiv_app_of_eq _ t (a j) (htj j) x
      have hφ : (U.obj (V.obj j)).marked (i := i) ⟨m'⟩ ≫ a j = (U.obj c₀.pt).marked m :=
        (ShapeMarked.marked_comp (U.map (c₀.ι.app j)) ⟨m'⟩).trans
          (congrArg (U.obj c₀.pt).marked (ULift.ext hm'))
      exact isColimitCocone_comp_of_eq h₀ hφ ((hv' j).1 x i _ ⟨⟨m'⟩, rfl⟩)
    · -- Equivalences are detected on the vertices, which come from the diagram.
      refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun z ↦ ?_
      obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)) hc₁) z
      exact isEquivalence_map_evalAt_of_eq _ t (a j) (htj j) y ((hv' j).2 x)
  let l : Z ⟶ (markedMaps e hK c₀.pt).obj (rexMk Y hY) := Subcomplex.lift t hrange
  have hl : l ≫ relationMapsι hK hY = t := Subcomplex.lift_ι _ _
  refine ⟨l, fun j ↦ ?_, fun l' hl' ↦ ?_⟩
  · refine (cancel_mono (relationMapsι hK hY)).1 ((hpre _ l).trans ?_)
    rw [hl]
    exact (htj j).symm
  · refine (cancel_mono (relationMapsι hK hY)).1 (Eq.trans ?_ hl.symm)
    refine (ihomSwapEquiv _ Z Y.obj).injective (hc₁.hom_ext fun j ↦ ?_)
    refine (ihomSwapEquiv_comp_pre_app _ _).symm.trans
      ((congrArg _ ?_).trans (ihomSwapEquiv_comp_pre_app _ _))
    exact (hpre _ l').symm.trans ((congrArg (· ≫ _) (hl' j)).trans (htj j))

include hc₀ in
/-- **The universal property of saturated replacements of colimits.** Let `q` be a cellular morphism
from a colimit of simplicial sets with marked cocones to a saturated object `S`. A compatible family
of marked maps out of the diagram, parametrized by `Z`, extends to `S`, relative to a given
extension over a simplicial subset of `Z`. -/
theorem exists_comp_toMarkedMaps_eq {S : (saturated e).FullSubcategory} (q : c₀.pt ⟶ S.obj)
    (hq : IsColimitCellular e q) (Y : RexSimplicial.{w, max w u} κ) {X Z : SSet.{max w u}}
    (i : X ⟶ Z) [Mono i] (v : ∀ j, Z ⟶ (markedMaps e hK (V.obj j)).obj Y)
    (hv : ∀ ⦃j j' : W⦄ (g : j ⟶ j'), v j' ≫ (markedMapsRestrict e hK (V.map g)).app Y = v j)
    (t : X ⟶ (SimplicialCopresheaf.corepresentable ((saturatedToRex e hκ hK).obj S)).obj Y)
    (ht : ∀ j, i ≫ v j =
      t ≫ (toMarkedMaps e hκ hK q).app Y ≫ (markedMapsRestrict e hK (c₀.ι.app j)).app Y) :
    ∃ l : Z ⟶ (SimplicialCopresheaf.corepresentable ((saturatedToRex e hκ hK).obj S)).obj Y,
      i ≫ l = t ∧
      ∀ j, l ≫ (toMarkedMaps e hκ hK q).app Y ≫ (markedMapsRestrict e hK (c₀.ι.app j)).app Y =
        v j := by
  obtain ⟨s, hs, -⟩ := existsUnique_markedMaps_of_isColimit e hK V hc₀ Y v hv
  have := rlp_toMarkedMaps_app e hκ hK q hq Y i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq t i ((toMarkedMaps e hκ hK q).app Y) s := by
    refine ⟨(existsUnique_markedMaps_of_isColimit e hK V hc₀ Y (fun j ↦ i ≫ v j)
      fun j j' g ↦ ?_).unique (fun j ↦ ?_) fun j ↦ ?_⟩
    · rw [Category.assoc, hv g]
    · rw [Category.assoc, ht]
    · rw [Category.assoc, hs]
  refine ⟨sq.lift, sq.fac_left, fun j ↦ ?_⟩
  rw [← Category.assoc, sq.fac_right, hs]

end Colimit

/-- Restriction of marked maps is functorial. -/
lemma markedMapsRestrict_app_comp {A B C : ShapeMarked T} (f : A ⟶ B) (g : B ⟶ C)
    (Y : RexSimplicial.{w, max w u} κ) :
    (markedMapsRestrict e hK g).app Y ≫ (markedMapsRestrict e hK f).app Y =
      (markedMapsRestrict e hK (f ≫ g)).app Y := by
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  have h₁ := markedMapsRestrict_app_ι e hK f hY
  have h₂ := markedMapsRestrict_app_ι e hK g hY
  have h₃ := markedMapsRestrict_app_ι e hK (f ≫ g) hY
  have h₄ : (pre (uliftFunctor.{u}.map (f ≫ g).right)).app Y.obj =
      (pre (uliftFunctor.{u}.map g.right)).app Y.obj ≫
        (pre (uliftFunctor.{u}.map f.right)).app Y.obj := by
    rw [Comma.comp_right, Functor.map_comp, pre_map]
    rfl
  exact (comp_eq_comp_of_mono (relationMapsι hK hY) (h := 𝟙 _) h₁ h₂ (Category.id_comp _) h₃
    h₄.symm).trans (Category.id_comp _)

/-- Restriction of marked maps along the identity is the identity. -/
lemma markedMapsRestrict_id_app (A : ShapeMarked T) (Y : RexSimplicial.{w, max w u} κ) :
    (markedMapsRestrict e hK (𝟙 A)).app Y = 𝟙 _ := by
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{max w u}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
    ⟨_, Y.property, rfl⟩
  have h₁ := markedMapsRestrict_app_ι e hK (𝟙 A) hY
  have h₂ : (pre (uliftFunctor.{u}.map (𝟙 A : A ⟶ A).right)).app Y.obj = 𝟙 _ := by
    rw [Comma.id_right, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id]
    rfl
  exact (cancel_mono (relationMapsι hK hY)).1 (h₁.trans ((congrArg (_ ≫ ·) h₂).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)))

end Marked

end SSet
