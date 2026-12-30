/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.HomotopyPullback

/-!
# Correction of levelwise equivalences along a retraction

Let `r : Z ⥤ A` be a retraction of a functor `ι : A ⥤ Z`. Let `F` be a functor on `A` and let `X` be
a functor on `Z` whose restriction to `A` is identified with `F`. If `X` is levelwise equivalent to
the restriction of `F` along `r`, then the equivalence can be chosen such that its restriction to
`A` is the given identification.

## Main results

* `SSet.LevelwiseEquivalent.exists_span_of_retraction`

## References

* J. Lurie, *Higher Topos Theory*, §A.2.4.
-/

public section

universe v u u'

open CategoryTheory

namespace SSet

/-- The restriction of a levelwise equivalence is a levelwise equivalence. -/
lemma IsLevelwiseEquivalence.whiskerLeft {L : Type u} [Category.{v} L] {L' : Type u'}
    [Category.{v} L'] {S S' : L ⥤ SSet.{v}} {θ : S ⟶ S'} (h : IsLevelwiseEquivalence θ)
    (F : L' ⥤ L) : IsLevelwiseEquivalence (F.whiskerLeft θ) :=
  ⟨fun _ ↦ h.1 _, fun _ ↦ h.2.1 _, fun _ ↦ h.2.2 _⟩

/-- An isomorphism of functors to quasicategories is a levelwise equivalence. -/
lemma isLevelwiseEquivalence_of_isIso {L : Type u} [Category.{v} L] {S S' : L ⥤ SSet.{v}}
    (θ : S ⟶ S') [IsIso θ] [hS : ∀ l, Quasicategory (S.obj l)]
    [hS' : ∀ l, Quasicategory (S'.obj l)] : IsLevelwiseEquivalence θ :=
  ⟨hS, hS', fun l ↦
    have : IsIso (ObjectProperty.homMk (θ.app l) :
        (⟨S.obj l, inferInstance⟩ : QCat.{v}) ⟶ ⟨S'.obj l, inferInstance⟩) :=
      ⟨ObjectProperty.homMk (inv (θ.app l)), ObjectProperty.hom_ext _ (IsIso.hom_inv_id (θ.app l)),
        ObjectProperty.hom_ext _ (IsIso.inv_hom_id (θ.app l))⟩
    .of_isIso (X := ⟨S.obj l, inferInstance⟩) (Y := ⟨S'.obj l, inferInstance⟩)
      (ObjectProperty.homMk (θ.app l))⟩

/-- A section of a levelwise equivalence is a levelwise equivalence. -/
lemma IsLevelwiseEquivalence.of_comp_right {L : Type u} [Category.{v} L] {S S' S'' : L ⥤ SSet.{v}}
    {θ : S ⟶ S'} {θ' : S' ⟶ S''} (h' : IsLevelwiseEquivalence θ')
    (h : IsLevelwiseEquivalence (θ ≫ θ')) : IsLevelwiseEquivalence θ :=
  have hS := h.1
  have hS' := h'.1
  have _ := h'.2.1
  ⟨hS, hS', fun l ↦ .of_comp_right (Y := ⟨S'.obj l, inferInstance⟩)
    (Z := ⟨S''.obj l, inferInstance⟩) (h'.2.2 l) (h.2.2 l)⟩

variable {A : Type u} [Category.{v} A] {Z : Type u'} [Category.{v} Z] {ι : A ⥤ Z} {r : Z ⥤ A}
  (ε : ι ⋙ r ≅ 𝟭 A) {F : A ⥤ SSet.{v}} {X : Z ⥤ SSet.{v}} {l : ι ⋙ X ⟶ F}

/-- **Correction of a levelwise equivalence along a retraction.** The functor `X` is connected with
the restriction of `F` by a span of levelwise equivalences, and the two legs of the restriction of
the span to `A` agree after composition with a levelwise equivalence. -/
theorem LevelwiseEquivalent.exists_span_of_retraction (hl : IsLevelwiseEquivalence l)
    (h : LevelwiseEquivalent (r ⋙ F) X) :
    ∃ (P : Z ⥤ SSet.{v}) (a : P ⟶ r ⋙ F) (b : P ⟶ X) (V : A ⥤ SSet.{v}) (d : V ⟶ ι ⋙ P),
      IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b ∧ IsLevelwiseEquivalence d ∧
        d ≫ ι.whiskerLeft a ≫ Functor.whiskerRight ε.hom F = d ≫ ι.whiskerLeft b ≫ l := by
  have hF := hl.2.1
  have hF' (z) : Quasicategory ((r ⋙ F).obj z) := hF _
  obtain ⟨W, a, b, ha, hb⟩ := h.exists_span
  let V := ι ⋙ W
  have hε : IsLevelwiseEquivalence (Functor.whiskerRight ε.hom F) :=
    isLevelwiseEquivalence_of_isIso (hS := fun _ ↦ hF _) (hS' := fun _ ↦ hF _) _
  let aV : V ⟶ F := ι.whiskerLeft a ≫ Functor.whiskerRight ε.hom F
  let bV : V ⟶ F := ι.whiskerLeft b ≫ l
  have haV : IsLevelwiseEquivalence aV := (ha.whiskerLeft ι).comp hε
  have hbV : IsLevelwiseEquivalence bV := (hb.whiskerLeft ι).comp hl
  let P := homotopyPullback (r.whiskerLeft aV) a
  have h₁ := homotopyPullback.isLevelwiseEquivalence_fst (haV.whiskerLeft r) ha
  have h₂ := homotopyPullback.isLevelwiseEquivalence_snd (haV.whiskerLeft r) ha
  let d : V ⟶ ι ⋙ P := homotopyPullback.lift (a := ι.whiskerLeft (r.whiskerLeft aV))
    (b := ι.whiskerLeft a) (Functor.whiskerRight ε.inv V) (𝟙 _) (by
      ext1
      ext1 x
      have h₀ : r.map (ι.map (ε.inv.app x)) ≫ ε.hom.app (r.obj (ι.obj x)) = 𝟙 _ :=
        (ε.hom.naturality (ε.inv.app x)).trans (ε.hom_inv_id_app x)
      simp only [aV, V, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_map, Category.id_comp]
      exact (a.naturality_assoc _ _).trans ((congrArg _ ((F.map_comp _ _).symm.trans
        ((congrArg F.map h₀).trans (F.map_id _)))).trans (Category.comp_id _)))
  have hd₁ : d ≫ ι.whiskerLeft (homotopyPullback.fst (r.whiskerLeft aV) a) =
      Functor.whiskerRight ε.inv V := homotopyPullback.lift_fst _ _ _
  have hd₂ : d ≫ ι.whiskerLeft (homotopyPullback.snd (r.whiskerLeft aV) a) = 𝟙 _ :=
    homotopyPullback.lift_snd _ _ _
  refine ⟨P, homotopyPullback.fst _ _ ≫ r.whiskerLeft bV, homotopyPullback.snd _ _ ≫ b, V, d,
    h₁.comp (hbV.whiskerLeft r), h₂.comp hb, ?_, ?_⟩
  · refine .of_comp_right (h₂.whiskerLeft ι) (hd₂ ▸ ?_)
    have : ∀ x, Quasicategory (V.obj x) := haV.1
    exact isLevelwiseEquivalence_id V
  · trans bV
    · rw [Functor.whiskerLeft_comp, Category.assoc, reassoc_of% hd₁]
      ext1
      ext1 x
      have h₀ := l.naturality (ε.inv.app x)
      have h₁ := (F.map_comp (ε.inv.app x) (ε.hom.app x)).symm.trans
        ((congrArg F.map (ε.inv_hom_id_app x)).trans (F.map_id _))
      simp only [bV, V, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_map, Category.assoc]
      exact (b.naturality_assoc _ _).trans (congrArg _ (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.map (ε.hom.app x)) h₀).trans (Category.assoc _ _ _))).trans
          ((congrArg _ h₁).trans (Category.comp_id _))))
    · rw [Functor.whiskerLeft_comp, Category.assoc, reassoc_of% hd₂]

end SSet

end
