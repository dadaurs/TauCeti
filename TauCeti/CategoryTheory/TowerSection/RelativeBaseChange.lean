/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import TauCeti.CategoryTheory.TowerSection.RelativeImage

/-!
# Base change for relatively inserted arrows

Given an arrow in the relative essential image at level `k`, we construct its pushout
along any arrow from the same source by inserting a pushout at that level. Evaluation
at `k` preserves this pushout. The ambient category of sections need not have all pushouts.

This is the ordinary categorical base change and diagonal argument for the tower in
Scholze, *Geometry and Higher Category Theory*, Proposition 6.6.
-/

@[expose] public section

universe v w u t

namespace CategoryTheory

open Limits

namespace Adjunction

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Full] [L.Faithful]

include adj

/-- The right adjoint induces a bijection on maps out of any object in the essential
image of its fully faithful left adjoint. The target can be arbitrary. -/
lemma map_bijective_of_mem_essImage {X : D} (hX : L.essImage X) (Y : D) :
    Function.Bijective (R.map : (X ⟶ Y) → (R.obj X ⟶ R.obj Y)) := by
  have := adj.isIso_counit_app_iff_mem_essImage.mpr hX
  have h (f : X ⟶ Y) : (adj.homEquiv (R.obj X) Y) (adj.counit.app X ≫ f) = R.map f := by
    rw [adj.homEquiv_apply, Functor.map_comp, ← Category.assoc,
      adj.right_triangle_components, Category.id_comp]
  constructor
  · intro f g e
    apply (cancel_epi (adj.counit.app X)).mp
    exact (adj.homEquiv _ _).injective ((h f).trans (e.trans (h g).symm))
  · intro f
    refine ⟨inv (adj.counit.app X) ≫ (adj.homEquiv _ _).symm f, ?_⟩
    rw [← h, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

end Adjunction

namespace Under

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  {F : C ⥤ D} {A X B P : C} {f : A ⟶ X} {g : A ⟶ B} {i : X ⟶ P} {j : B ⟶ P}
  {L : Under (F.obj A) ⥤ Under A} (a : L ⊣ post F) [L.Full] [L.Faithful]
  {M : Under (F.obj B) ⥤ Under B} (b : M ⊣ post F) [M.Full] [M.Faithful]

include a

/-- Equality of maps out of the target of a relatively inserted arrow can be checked after
applying the functor, provided they agree on the source. -/
lemma hom_ext_of_mem_essImage (hf : L.essImage (mk f)) {T : C} {p q : X ⟶ T}
    (h : f ≫ p = f ≫ q) (e : F.map p = F.map q) : p = q := by
  let u : mk f ⟶ mk (f ≫ q) := homMk p h
  let v : mk f ⟶ mk (f ≫ q) := homMk q rfl
  have huv : u = v := (a.map_bijective_of_mem_essImage hf _).injective (UnderMorphism.ext e)
  exact congrArg Hom.right huv

/-- Lift a commutative triangle whose source arrow belongs to the essential image. -/
lemma exists_lift_of_mem_essImage (hf : L.essImage (mk f)) {T : C} (q : A ⟶ T)
    (p : F.obj X ⟶ F.obj T) (h : F.map f ≫ p = F.map q) :
    ∃ l : X ⟶ T, f ≫ l = q ∧ F.map l = p := by
  let v : (post F).obj (mk f) ⟶ (post F).obj (mk q) := homMk p h
  obtain ⟨l, hl⟩ := (a.map_bijective_of_mem_essImage hf (mk q)).surjective v
  exact ⟨l.right, w l, congrArg Hom.right hl⟩

include b

/-- A commutative square is a pushout if its image is a pushout and both horizontal
arrows are relatively inserted at the corresponding sources. -/
lemma isPushout_of_post (hf : L.essImage (mk f)) (hj : M.essImage (mk j))
    (h : f ≫ i = g ≫ j) (s : IsPushout (F.map f) (F.map g) (F.map i) (F.map j)) :
    IsPushout f g i j := by
  refine IsPushout.mk' h ?_ ?_
  · intro T p q hp hq
    apply hom_ext_of_mem_essImage b hj hq
    apply s.hom_ext
    · rw [← Functor.map_comp, ← Functor.map_comp, hp]
    · rw [← Functor.map_comp, ← Functor.map_comp, hq]
  · intro T p q e
    have e' : F.map f ≫ F.map p = F.map g ≫ F.map q := by
      rw [← Functor.map_comp, ← Functor.map_comp, e]
    obtain ⟨l, hr, hl⟩ := exists_lift_of_mem_essImage b hj q
      (s.desc (F.map p) (F.map q) e') (s.inr_desc _ _ _)
    refine ⟨l, hom_ext_of_mem_essImage a hf ?_ ?_, hr⟩
    · rw [← Category.assoc, h, Category.assoc, hr, e]
    · rw [Functor.map_comp, hl, s.inl_desc]

/-- A pushout in the target lifts to a pushout in the source when the original arrow is
in the essential image. Its new leg is obtained by the left adjoint at the new base. -/
lemma exists_isPushout_of_mem_essImage (hf : L.essImage (mk f)) (g : A ⟶ B)
    {T : D} {p : F.obj X ⟶ T} {q : F.obj B ⟶ T}
    (s : IsPushout (F.map f) (F.map g) p q) :
    ∃ i : X ⟶ (M.obj (mk q)).right, IsPushout f g i (M.obj (mk q)).hom ∧
      IsPushout (F.map f) (F.map g) (F.map i) (F.map (M.obj (mk q)).hom) := by
  let Z := M.obj (mk q)
  let e : T ≅ F.obj Z.right := (forget _).mapIso ((asIso b.unit).app (mk q))
  have he : q ≫ e.hom = F.map Z.hom := w (b.unit.app (mk q))
  have hc : F.map f ≫ p ≫ e.hom = F.map (g ≫ Z.hom) := by
    rw [← Category.assoc, s.w, Category.assoc, he, F.map_comp]
  obtain ⟨i, hi, hi'⟩ := exists_lift_of_mem_essImage a hf (g ≫ Z.hom) (p ≫ e.hom) hc
  have h : IsPushout (F.map f) (F.map g) (F.map i) (F.map Z.hom) :=
    s.of_iso (.refl _) (.refl _) (.refl _) e
      (by simp) (by simp) (by simp [hi']) (by simp [he])
  exact ⟨i, isPushout_of_post a b hf (M.obj_mem_essImage _) hi h, h⟩

end Under

namespace TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {L : ∀ n, C n ⥤ C (n + 1)} {A X B P : TowerSection R} (adj : ∀ n, L n ⊣ R n)
  [∀ n, HasPushouts (C (n + 1))] [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (Y : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map Y.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]

section BaseChange

variable [∀ n (Y : Under ((R n).obj (B.obj (n + 1)))),
    PreservesColimit (span ((L n).map Y.hom) ((adj n).counit.app (B.obj (n + 1)))) (R n)]
  {f : A ⟶ X} {g : A ⟶ B} {k : ℕ} [HasPushout (f.app k) (g.app k)]

/-- The pushout of a relatively inserted arrow is obtained by inserting the pushout at
the chosen level. Both the resulting square and its evaluation are pushouts. -/
lemma exists_isPushout_relativeInsertAt
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) :
    ∃ (P : TowerSection R) (i : X ⟶ P) (j : B ⟶ P), IsPushout f g i j ∧
      IsPushout (f.app k) (g.app k) (i.app k) (j.app k) ∧
      (B.relativeInsertAt adj k).essImage (Under.mk j) := by
  let F := evaluation R k
  let M : Under (F.obj A) ⥤ Under A := A.relativeInsertAt adj k
  let N : Under (F.obj B) ⥤ Under B := B.relativeInsertAt adj k
  have : M.Full := (A.fullyFaithfulRelativeInsertAt adj k).full
  have : M.Faithful := (A.fullyFaithfulRelativeInsertAt adj k).faithful
  have : N.Full := (B.fullyFaithfulRelativeInsertAt adj k).full
  have : N.Faithful := (B.fullyFaithfulRelativeInsertAt adj k).faithful
  obtain ⟨i, h, h'⟩ := Under.exists_isPushout_of_mem_essImage (F := F) (L := M) (M := N)
    (A.relativeInsertAtAdjunction adj k) (B.relativeInsertAtAdjunction adj k) hf g
    (IsPushout.of_hasPushout (f.app k) (g.app k))
  exact ⟨_, i, _, h, h', N.obj_mem_essImage _⟩

/-- A relatively inserted arrow has a pushout if the pushout exists at its level. -/
lemma hasPushout_of_mem_essImage_relativeInsertAt
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) : HasPushout f g := by
  obtain ⟨_, _, _, h, _⟩ := exists_isPushout_relativeInsertAt adj (g := g) hf
  exact h.hasPushout

/-- Evaluation at the insertion level preserves the pushout even if restrictions in the
tower do not preserve arbitrary pushouts. -/
lemma preservesPushout_evaluation_of_mem_essImage_relativeInsertAt
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) :
    PreservesColimit (span f g) (evaluation R k) := by
  obtain ⟨_, _, _, h, h', _⟩ := exists_isPushout_relativeInsertAt adj (g := g) hf
  exact h.preservesColimit_span_iff.mpr h'

/-- The relative image is stable under pushout along any arrow with the same source. -/
lemma mem_essImage_relativeInsertAt_of_isPushout {i : X ⟶ P} {j : B ⟶ P}
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) (s : IsPushout f g i j) :
    (B.relativeInsertAt adj k).essImage (Under.mk j) := by
  obtain ⟨_, _, _, h, _, he⟩ := exists_isPushout_relativeInsertAt adj (g := g) hf
  exact Functor.essImage.ofIso (Under.isoMk (h.isoIsPushout _ _ s)
    (h.inr_isoIsPushout_hom _ _ s)) he

end BaseChange

variable {f : A ⟶ B} {k : ℕ} [HasPushout (f.app k) (f.app k)] [HasPushout f f]
  [∀ n (Y : Under ((R n).obj (B.obj (n + 1)))),
    PreservesColimit (span ((L n).map Y.hom) ((adj n).counit.app (B.obj (n + 1)))) (R n)]
  [∀ n (Y : Under ((R n).obj ((pushout f f).obj (n + 1)))),
    PreservesColimit (span ((L n).map Y.hom)
      ((adj n).counit.app ((pushout f f).obj (n + 1)))) (R n)]

/-- Passing to the codiagonal preserves membership in the relative image. This gives
diagonal stability on taking opposites. -/
lemma mem_essImage_relativeInsertAt_codiagonal
    (hf : (A.relativeInsertAt adj k).essImage (Under.mk f)) :
    ((pushout f f).relativeInsertAt adj k).essImage (Under.mk (pushout.codiagonal f)) := by
  have hr := mem_essImage_relativeInsertAt_of_isPushout adj hf (IsPushout.of_hasPushout f f)
  apply (mem_essImage_relativeInsertAt_comp_iff adj _ _ _ hr).mp
  rw [pushout.inr_codiagonal]
  exact mem_essImage_relativeInsertAt_of_isIso adj _ _

end TowerSection

end CategoryTheory
