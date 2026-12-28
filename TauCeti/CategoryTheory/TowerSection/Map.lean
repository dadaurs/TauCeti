/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic

/-!
# Comparing inverse towers of categories

A family of functors commuting with restriction up to natural isomorphism induces a
functor on sections. For fully faithful functors its essential image can be checked at
each level separately. In particular levelwise equivalences suffice to identify the two
categories of sections. This is the ordinary categorical comparison step for towers as
in Scholze, *Geometry and Higher Category Theory*, Proposition 6.2.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u₁} {D : ℕ → Type u₂}
  [∀ n, Category.{v₁} (C n)] [∀ n, Category.{v₂} (D n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {S : ∀ n, D (n + 1) ⥤ D n}
  (F : ∀ n, C n ⥤ D n) (e : ∀ n, R n ⋙ F n ≅ F (n + 1) ⋙ S n)

/-- The section functor induced by a family of functors intertwining restriction. -/
def map : TowerSection R ⥤ TowerSection S where
  obj X := {
    obj n := (F n).obj (X.obj n)
    step n := (F n).mapIso (X.step n) ≪≫ (e n).app (X.obj (n + 1)) }
  map {X Y} f := {
    app n := (F n).map (f.app n)
    comm n := by
      have h := (e n).hom.naturality (f.app (n + 1))
      dsimp only [Functor.comp_map] at h
      dsimp
      rw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, f.comm,
        Functor.map_comp, Category.assoc] }
  map_id X := hom_ext fun n ↦ (F n).map_id (X.obj n)
  map_comp f g := hom_ext fun n ↦ (F n).map_comp (f.app n) (g.app n)

@[simp]
lemma map_obj_obj (X : TowerSection R) (n : ℕ) :
    ((map F e).obj X).obj n = (F n).obj (X.obj n) := rfl

@[simp]
lemma map_obj_step (X : TowerSection R) (n : ℕ) :
    ((map F e).obj X).step n =
      (F n).mapIso (X.step n) ≪≫ (e n).app (X.obj (n + 1)) := rfl

@[simp]
lemma map_map_app {X Y : TowerSection R} (f : X ⟶ Y) (n : ℕ) :
    ((map F e).map f).app n = (F n).map (f.app n) := rfl

instance [∀ n, (F n).Faithful] : (map F e).Faithful where
  map_injective h := hom_ext fun n ↦
    (F n).map_injective (congrArg (fun f ↦ f.app n) h)

/-- A levelwise fully faithful comparison is fully faithful on sections. -/
def fullyFaithfulMap (hF : ∀ n, (F n).FullyFaithful) : (map F e).FullyFaithful where
  preimage {X Y} f := {
    app n := (hF n).preimage (f.app n)
    comm n := by
      have h := (e n).hom.naturality ((hF (n + 1)).preimage (f.app (n + 1)))
      dsimp only [Functor.comp_map] at h
      erw [(hF (n + 1)).map_preimage] at h
      apply (hF n).map_injective
      erw [Functor.map_comp, Functor.map_comp, (hF n).map_preimage,
        ← cancel_mono ((e n).hom.app (Y.obj (n + 1))), Category.assoc, h,
        ← Category.assoc, Category.assoc (f.app n)]
      exact f.comm n }
  map_preimage f := hom_ext fun n ↦ (hF n).map_preimage (f.app n)
  preimage_map f := hom_ext fun n ↦ (hF n).preimage_map (f.app n)

instance [∀ n, (F n).Full] [∀ n, (F n).Faithful] : (map F e).Full :=
  (fullyFaithfulMap F e (fun n ↦ .ofFullyFaithful (F n))).full

section

variable [∀ n, (F n).Full] [∀ n, (F n).Faithful]

/-- For a fully faithful comparison, membership in the essential image is levelwise.
The chosen lifts of the levels need not satisfy any compatibility conditions. -/
lemma mem_essImage_map_iff (Y : TowerSection S) :
    (map F e).essImage Y ↔ ∀ n, (F n).essImage (Y.obj n) := by
  constructor
  · rintro ⟨X, ⟨i⟩⟩ n
    exact ⟨X.obj n, ⟨(evaluation S n).mapIso i⟩⟩
  · intro h
    let x : ∀ n, C n := fun n ↦ (h n).witness
    let i : ∀ n, (F n).obj (x n) ≅ Y.obj n := fun n ↦ (h n).getIso
    let X : TowerSection R := {
      obj := x
      step n := (F n).preimageIso
        (i n ≪≫ Y.step n ≪≫ (S n).mapIso (i (n + 1)).symm ≪≫
          ((e n).app (x (n + 1))).symm) }
    refine ⟨X, ⟨isoMk (X := (map F e).obj X) (Y := Y) i ?_⟩⟩
    intro n
    simp [X]

end

instance [∀ n, (F n).IsEquivalence] : (map F e).IsEquivalence where
  essSurj := ⟨fun Y ↦ (mem_essImage_map_iff F e Y).2
    fun n ↦ Functor.EssSurj.mem_essImage (F n) (Y.obj n)⟩

end CategoryTheory.TowerSection
