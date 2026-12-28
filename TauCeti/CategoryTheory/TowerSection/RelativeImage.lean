/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.EssentialImage
public import TauCeti.CategoryTheory.TowerSection.RelativeInsertion

/-!
# Relative essential images in a tower

An arrow is in the relative essential image at level `k` precisely when its naturality
squares for the counits are pushouts at every step starting at `k`. Pasting these squares
gives composition and left cancellation. This is the ordinary categorical mechanism
for the corresponding properties of affine maps in Scholze, *Geometry and Higher
Category Theory*, Definition 6.5 and Proposition 6.6.
-/

@[expose] public section

universe v w u t

namespace CategoryTheory

open Limits

namespace Under

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D] [HasPushouts D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {Y : D}

/-- On the first leg of the pushout the relative counit restricts to the original counit. -/
@[reassoc]
lemma inl_postAdjunctionRight_counit_app_right (B : Under Y) :
    Limits.pushout.inl (L.map (R.map B.hom)) (adj.counit.app Y) ≫
      Hom.right ((postAdjunctionRight (Y := Y) adj).counit.app B) = adj.counit.app B.right := by
  let d := postAdjunctionRight (Y := Y) adj
  have h := congrArg (fun m ↦ Hom.right m) (d.right_triangle_components B)
  rw [comp_right, id_right] at h
  have u : Hom.right (d.unit.app ((post R).obj B)) =
      adj.unit.app (R.obj B.right) ≫
        R.map (Limits.pushout.inl (L.map (R.map B.hom)) (adj.counit.app Y)) :=
    postAdjunctionRight_unit_app_right adj _
  rw [u] at h
  apply (adj.homEquiv (R.obj B.right) B.right).injective
  rw [adj.homEquiv_apply, adj.homEquiv_apply, adj.right_triangle_components]
  erw [Functor.map_comp, ← Category.assoc]
  exact h

/-- The relative counit is invertible exactly on arrows whose naturality square for the
original counit is a pushout. -/
lemma isIso_postAdjunctionRight_counit_app_iff (B : Under Y) :
    IsIso ((postAdjunctionRight (Y := Y) adj).counit.app B) ↔
      IsPushout (L.map (R.map B.hom)) (adj.counit.app Y) (adj.counit.app B.right) B.hom := by
  let q : Limits.pushout (L.map (R.map B.hom)) (adj.counit.app Y) ⟶ B.right :=
    Hom.right ((postAdjunctionRight (Y := Y) adj).counit.app B)
  have hl : Limits.pushout.inl _ _ ≫ q = adj.counit.app B.right :=
    inl_postAdjunctionRight_counit_app_right adj B
  have hr : Limits.pushout.inr _ _ ≫ q = B.hom :=
    Under.w ((postAdjunctionRight (Y := Y) adj).counit.app B)
  rw [← isIso_iff_of_reflects_iso _ (forget Y)]
  change IsIso q ↔ _
  constructor
  · intro h
    refine IsPushout.of_iso_pushout ⟨adj.counit.naturality B.hom⟩ (asIso q).symm ?_ ?_
    · exact (Iso.comp_inv_eq _).mpr hl.symm
    · exact (Iso.comp_inv_eq _).mpr hr.symm
  · intro h
    have e : q = h.isoPushout.inv := Limits.pushout.hom_ext
      (hl.trans h.inl_isoPushout_inv.symm) (hr.trans h.inr_isoPushout_inv.symm)
    rw [e]
    infer_instance

/-- Under the same preservation hypothesis as for relative insertion, the pushout
criterion detects the essential image of the one-step extension. -/
lemma mem_essImage_post_pushout_iff [L.Full] [L.Faithful]
    [∀ X : Under (R.obj Y), PreservesColimit (span (L.map X.hom) (adj.counit.app Y)) R]
    (B : Under Y) :
    (post L ⋙ pushout (adj.counit.app Y)).essImage B ↔
      IsPushout (L.map (R.map B.hom)) (adj.counit.app Y) (adj.counit.app B.right) B.hom := by
  have := (fullyFaithfulPostPushout adj Y).full
  have := (fullyFaithfulPostPushout adj Y).faithful
  exact (postAdjunctionRight (Y := Y) adj).isIso_counit_app_iff_mem_essImage.symm.trans
    (isIso_postAdjunctionRight_counit_app_iff adj B)

end Under

namespace TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  {A B D : TowerSection R} (adj : ∀ n, L n ⊣ R n) [∀ n, HasPushouts (C (n + 1))]
  [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (X : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]

/-- The relative essential image at level `k` is detected by the counit squares for the
whole tail beginning at `k`. -/
lemma mem_essImage_relativeInsertAt_iff (f : A ⟶ B) (k : ℕ) :
    (A.relativeInsertAt adj k).essImage (Under.mk f) ↔
      ∀ n ≥ k, IsPushout ((L n).map ((R n).map (f.app (n + 1))))
        ((adj n).counit.app (A.obj (n + 1))) ((adj n).counit.app (B.obj (n + 1)))
        (f.app (n + 1)) := by
  let c := fun n ↦ Under (A.obj n)
  let X := A.underToSection.obj (Under.mk f)
  have h : (A.relativeInsertAt adj k).essImage (Under.mk f) ↔
      (insertAt (C := c) (A.underAdjunction adj) k).essImage X :=
    ⟨fun ⟨Y, ⟨e⟩⟩ ↦ ⟨Y, ⟨A.underToSection.mapIso e⟩⟩,
      fun ⟨Y, ⟨e⟩⟩ ↦ ⟨Y, ⟨A.sectionToUnder.mapIso e⟩⟩⟩
  rw [h, mem_essImage_insertAt_iff]
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  rw [isIso_stepAdjunct_iff]
  refine (Functor.essImage_comp_apply_of_essSurj
    (F := (Under.mapIso (A.step n)).functor)
    (G := Under.post (L n) ⋙ Under.pushout ((adj n).counit.app (A.obj (n + 1))))).trans ?_
  exact Under.mem_essImage_post_pushout_iff (adj n) (Under.mk (f.app (n + 1)))

/-- Isomorphisms lie in the relative essential image at every level. -/
lemma mem_essImage_relativeInsertAt_of_isIso (f : A ⟶ B) [IsIso f] (k : ℕ) :
    (A.relativeInsertAt adj k).essImage (Under.mk f) := by
  rw [mem_essImage_relativeInsertAt_iff]
  intro n _
  have := (isIso_iff f).mp inferInstance (n + 1)
  exact IsPushout.of_horiz_isIso ⟨(adj n).counit.naturality (f.app (n + 1))⟩

variable [∀ n (X : Under ((R n).obj (B.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (B.obj (n + 1)))) (R n)]

/-- Composition and left cancellation for the relative essential images. If `f` comes
from level `k`, then `f ≫ g` comes from that level exactly when `g` does. -/
lemma mem_essImage_relativeInsertAt_comp_iff (f : A ⟶ B) (g : B ⟶ D) (k : ℕ)
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) :
    (A.relativeInsertAt adj k).essImage (Under.mk (f ≫ g)) ↔
      (B.relativeInsertAt adj k).essImage (Under.mk g) := by
  rw [mem_essImage_relativeInsertAt_iff] at hf
  rw [mem_essImage_relativeInsertAt_iff, mem_essImage_relativeInsertAt_iff]
  refine forall_congr' fun n ↦ forall_congr' fun hn ↦ ?_
  rw [comp_app, Functor.map_comp, Functor.map_comp]
  exact (hf n hn).paste_horiz_iff ((adj n).counit.naturality (g.app (n + 1)))

end TowerSection

end CategoryTheory
