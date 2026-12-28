/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic

/-!
# The universal property of the category of tower sections

A pseudocone with vertex `D` is a sequence of functors `D ⥤ C n` and natural comparison
isomorphisms along the generating restriction maps. Its morphisms are modifications.
The functor induced by the evaluation pseudocone is an equivalence of categories, with
an inverse obtained by evaluating each pseudocone objectwise.

This gives the ordinary categorical limit property needed for the tower description in
RationalAnalyticPrismatization §0.1.
-/

@[expose] public section

universe v w u t

namespace CategoryTheory.TowerSection

open CategoryTheory.Functor

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] (R : ∀ n, C (n + 1) ⥤ C n)
  (D : Type t) [Category.{w} D]

/-- Pseudocones and modifications expressed as sections of the tower of functor categories. -/
abbrev Pseudocone :=
  TowerSection (C := fun n ↦ D ⥤ C n) (fun n ↦ (whiskeringRight D _ _).obj (R n))

/-- Postcompose a functor with the evaluations of the tower. -/
@[simps]
def toPseudocone : (D ⥤ TowerSection R) ⥤ Pseudocone R D where
  obj F :=
    { obj n := F ⋙ evaluation R n
      step n := isoWhiskerLeft F (comparison R n) }
  map α :=
    { app n := whiskerRight α (evaluation R n)
      comm n := NatTrans.ext (funext fun d ↦ (α.app d).comm n) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Assemble a pseudocone into a functor by evaluating its legs and comparisons pointwise. -/
@[simps]
def fromPseudocone : Pseudocone R D ⥤ D ⥤ TowerSection R where
  obj P :=
    { obj d :=
        { obj n := (P.obj n).obj d
          step n := (P.step n).app d }
      map f :=
        { app n := (P.obj n).map f
          comm n := ((P.step n).hom.naturality f).symm }
      map_id d := hom_ext fun n ↦ (P.obj n).map_id d
      map_comp f g := hom_ext fun n ↦ (P.obj n).map_comp f g }
  map α :=
    { app d :=
        { app n := (α.app n).app d
          comm n := NatTrans.congr_app (α.comm n) d }
      naturality _ _ f := hom_ext fun n ↦ (α.app n).naturality f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The evaluation pseudocone exhibits the category of sections as a pseudolimit. -/
@[simps functor inverse]
def pseudoconeEquivalence : (D ⥤ TowerSection R) ≌ Pseudocone R D where
  functor := toPseudocone R D
  inverse := fromPseudocone R D
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

variable (E : Type*) [Category* E]

/-- Change the vertex by precomposing every leg. A natural transformation between changes
of vertex induces a modification on each pseudocone. -/
@[simps]
def precomp : (E ⥤ D) ⥤ Pseudocone R D ⥤ Pseudocone R E where
  obj K :=
    { obj P :=
        { obj n := K ⋙ P.obj n
          step n := isoWhiskerLeft K (P.step n) }
      map α :=
        { app n := whiskerLeft K (α.app n)
          comm n := NatTrans.ext (funext fun e ↦ NatTrans.congr_app (α.comm n) (K.obj e)) }
      map_id _ := rfl
      map_comp _ _ := rfl }
  map η :=
    { app P :=
        { app n := whiskerRight η (P.obj n)
          comm n := NatTrans.ext (funext fun e ↦ ((P.step n).hom.naturality (η.app e)).symm) }
      naturality _ _ α := hom_ext fun n ↦
        NatTrans.ext (funext fun e ↦ ((α.app n).naturality (η.app e)).symm) }
  map_id _ := NatTrans.ext (funext fun P ↦ hom_ext fun n ↦ whiskerRight_id' (P.obj n))
  map_comp η θ := NatTrans.ext (funext fun P ↦ hom_ext fun n ↦ whiskerRight_comp η θ (P.obj n))

@[simp]
lemma precomp_id : (precomp R D D).obj (𝟭 D) = 𝟭 _ := rfl

lemma precomp_comp {B : Type*} [Category* B] (F : B ⥤ E) (G : E ⥤ D) :
    (precomp R D B).obj (F ⋙ G) = (precomp R D E).obj G ⋙ (precomp R E B).obj F := rfl

/-- The pseudolimit equivalence is natural in the vertex, simultaneously on functors and on
natural transformations between them. -/
lemma toPseudocone_naturality :
    whiskeringLeft E D (TowerSection R) ⋙ (whiskeringRight _ _ _).obj (toPseudocone R E) =
      precomp R D E ⋙ (whiskeringLeft _ _ _).obj (toPseudocone R D) := rfl

end CategoryTheory.TowerSection
