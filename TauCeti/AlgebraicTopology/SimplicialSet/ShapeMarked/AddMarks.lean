/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Generation

/-!
# Adding marked maps

Let `A` be a simplicial set with marked maps. We add further marked maps to `A`, without changing
the underlying simplicial set. If the added maps come from morphisms `g x : B x ⟶ A`, then the
result is the pushout of `A` with the coproduct of the objects `B x` with one added marked map.

## Main definitions and results

* `SSet.ShapeMarked.addMarks`: the simplicial set with added marks, with its inclusion
  `SSet.ShapeMarked.addMarksι`, and `SSet.ShapeMarked.addMark`, the case of one map.
* `SSet.ShapeMarked.isPushout_addMarks`.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}} (A : ShapeMarked T)

section

variable (I : ι → Type w) (c : ∀ i, I i → (T i ⟶ A.right))

/-- The simplicial set with marked maps `A` with a family of added marked maps. -/
@[expose, simps! right]
def addMarks : ShapeMarked T :=
  mk A.right (fun i ↦ A.Label i ⊕ I i) fun i ↦ Sum.elim A.marked (c i)

/-- The inclusion into the object with added marked maps. -/
@[expose]
def addMarksι : A ⟶ A.addMarks I c :=
  homMk (𝟙 _) (fun _ ↦ Sum.inl) fun _ _ ↦ Category.comp_id _

@[simp]
lemma addMarksι_right : (A.addMarksι I c).right = 𝟙 _ := (rfl)

variable {A I c}

/-- Morphisms out of an object with added marked maps. -/
@[expose]
def addMarksDesc {B : ShapeMarked T} (f : A ⟶ B) (m : ∀ i, I i → B.Label i)
    (h : ∀ i x, c i x ≫ f.right = B.marked (m i x)) : A.addMarks I c ⟶ B :=
  homMk f.right (fun i ↦ Sum.elim (f.left.app ⟨i⟩) (m i)) fun i ↦ by
    rintro (x | x)
    exacts [marked_comp f x, h i x]

@[reassoc (attr := simp)]
lemma addMarksι_desc {B : ShapeMarked T} (f : A ⟶ B) (m : ∀ i, I i → B.Label i)
    (h : ∀ i x, c i x ≫ f.right = B.marked (m i x)) :
    A.addMarksι I c ≫ addMarksDesc f m h = f :=
  hom_ext (Category.id_comp _) fun _ _ ↦ rfl

lemma addMarks_hom_ext {B : ShapeMarked T} {f g : A.addMarks I c ⟶ B}
    (h : A.addMarksι I c ≫ f = A.addMarksι I c ≫ g)
    (h' : ∀ i (x : I i), f.left.app ⟨i⟩ (Sum.inr x) = g.left.app ⟨i⟩ (Sum.inr x)) : f = g :=
  hom_ext ((Category.id_comp _).symm.trans ((congrArg (·.right) h).trans (Category.id_comp _)))
    fun i m ↦ match m with
      | .inl m => congrArg (fun f ↦ f.left.app ⟨i⟩ m) h
      | .inr x => h' i x

variable (A I c)

lemma isMono_addMarksι : IsMono (A.addMarksι I c) :=
  ⟨inferInstanceAs (Mono (𝟙 A.right)), fun _ ↦ Sum.inl_injective⟩

end

section

variable {A} {i : ι} (c : T i ⟶ A.right)

/-- The simplicial set with marked maps `A` with one added marked map. -/
@[expose]
def addMark : ShapeMarked T :=
  A.addMarks (fun j ↦ ULift.{w} (PLift (j = i))) fun _ h ↦ eqToHom (congrArg T h.down.down) ≫ c

/-- The inclusion into the object with an added marked map. -/
@[expose]
def addMarkι : A ⟶ addMark c := A.addMarksι _ _

variable {c}

/-- Morphisms out of an object with one added marked map. -/
@[expose]
def addMarkDesc {B : ShapeMarked T} (f : A ⟶ B) (m : B.Label i) (h : c ≫ f.right = B.marked m) :
    addMark c ⟶ B :=
  addMarksDesc f (fun j h ↦ (show j = i from h.down.down) ▸ m) fun j ⟨⟨h'⟩⟩ ↦ by
    subst h'
    exact (congrArg (· ≫ f.right) (Category.id_comp c)).trans h

@[reassoc (attr := simp)]
lemma addMarkι_desc {B : ShapeMarked T} (f : A ⟶ B) (m : B.Label i)
    (h : c ≫ f.right = B.marked m) : addMarkι c ≫ addMarkDesc f m h = f :=
  addMarksι_desc _ _ _

variable (c)

/-- The label of the added marked map. -/
@[expose]
def addMarkLabel : (addMark c).Label i := .inr ⟨⟨rfl⟩⟩

lemma marked_addMarkLabel : (addMark c).marked (addMarkLabel c) = c := Category.id_comp c

lemma marked_addMark_comp {B : ShapeMarked T} (f : addMark c ⟶ B) :
    c ≫ f.right = B.marked (f.left.app ⟨i⟩ (addMarkLabel c)) :=
  (congrArg (· ≫ f.right) (marked_addMarkLabel c).symm).trans (marked_comp f (addMarkLabel c))

variable {c} in
lemma addMark_hom_ext {B : ShapeMarked T} {f g : addMark c ⟶ B}
    (h : addMarkι c ≫ f = addMarkι c ≫ g)
    (h' : f.left.app ⟨i⟩ (addMarkLabel c) = g.left.app ⟨i⟩ (addMarkLabel c)) : f = g :=
  addMarks_hom_ext h fun j ⟨⟨hj⟩⟩ ↦ by
    subst hj
    exact h'

lemma isMono_addMarkι : IsMono (addMarkι c) := isMono_addMarksι _ _ _

end

section

variable (I : ι → Type w) (c : ∀ i, I i → (T i ⟶ A.right)) {B : (Σ i, I i) → ShapeMarked T}
  (b : ∀ x, T x.1 ⟶ (B x).right) (g : ∀ x, B x ⟶ A) (h : ∀ x, b x ≫ (g x).right = c x.1 x.2)

/-- **Marked maps are added by pushouts.** -/
theorem isPushout_addMarks : IsPushout (Sigma.desc g) (Limits.Sigma.map fun x ↦ addMarkι (b x))
    (A.addMarksι I c) (Sigma.desc fun x ↦ addMarkDesc (g x ≫ A.addMarksι I c) (.inr x.2) (by
      exact ((congrArg (b x ≫ ·) (Category.comp_id _)).trans (h x)))) := by
  have w : Sigma.desc g ≫ A.addMarksι I c = Limits.Sigma.map (fun x ↦ addMarkι (b x)) ≫
      Sigma.desc fun x ↦ addMarkDesc (g x ≫ A.addMarksι I c) (.inr x.2) (by
        exact ((congrArg (b x ≫ ·) (Category.comp_id _)).trans (h x))) :=
    Sigma.hom_ext _ _ fun x ↦ by
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      exact (addMarkι_desc _ _ _).symm
  have hs (s : PushoutCocone (Sigma.desc g) (Limits.Sigma.map fun x ↦ addMarkι (b x))) (x) :
      addMarkι (b x) ≫ Sigma.ι (fun x ↦ addMark (b x)) x ≫ s.inr = g x ≫ s.inl := by
    have h := congrArg (Sigma.ι B x ≫ ·) s.condition
    simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc] at h
    exact h.symm
  let d (s : PushoutCocone (Sigma.desc g) (Limits.Sigma.map fun x ↦ addMarkι (b x))) :
      A.addMarks I c ⟶ s.pt :=
    addMarksDesc s.inl (fun i x ↦ (Sigma.ι (fun x ↦ addMark (b x)) ⟨i, x⟩ ≫ s.inr).left.app ⟨i⟩
      (addMarkLabel _)) fun i x ↦ by
        rw [← marked_addMark_comp, ← h ⟨i, x⟩]
        refine (Category.assoc _ _ _).trans (congrArg (b ⟨i, x⟩ ≫ ·) ?_)
        exact (congrArg (·.right) (hs s ⟨i, x⟩)).symm.trans (Category.id_comp _)
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ d (fun s ↦ addMarksι_desc _ _ _)
    (fun s ↦ Sigma.hom_ext _ _ fun x ↦ ?_) fun s k h₁ h₂ ↦ addMarks_hom_ext ?_ fun i x ↦ ?_⟩⟩
  · rw [Sigma.ι_comp_desc_assoc]
    refine addMark_hom_ext ?_ rfl
    refine (addMarkι_desc_assoc _ _ _ _).trans ?_
    rw [Category.assoc, addMarksι_desc, hs]
  · rw [h₁, addMarksι_desc]
  · have h := congrArg (Sigma.ι (fun x ↦ addMark (b x)) ⟨i, x⟩ ≫ ·) h₂
    rw [Sigma.ι_comp_desc_assoc] at h
    exact congrArg (fun f ↦ f.left.app ⟨i⟩ (addMarkLabel _)) h

end

end SSet.ShapeMarked
