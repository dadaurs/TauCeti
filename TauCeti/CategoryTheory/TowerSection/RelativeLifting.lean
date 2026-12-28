/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.RelativeProperty

/-!
# Lifting against levelwise isomorphisms

A map belongs to the relative image at level `k` if and only if it has the left lifting
property against every map which is invertible at that level. These lifts are unique.
In particular the class is closed under retracts in the arrow category, as required in
the ordinary categorical analogue of Scholze, *Geometry and Higher Category Theory*,
Proposition 6.6.
-/

@[expose] public section

universe v w u t

namespace CategoryTheory

namespace Under

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  {F : C ⥤ D} {A B X Y : C} {f : A ⟶ B} {g : X ⟶ Y}
  {L : Under (F.obj A) ⥤ Under A} (a : L ⊣ post F) [L.Full] [L.Faithful]

include a

/-- The relatively inserted arrows lift uniquely against arrows inverted by `F`. -/
lemma existsUnique_lift_of_mem_essImage (hf : L.essImage (mk f)) [IsIso (F.map g)]
    {p : A ⟶ X} {q : B ⟶ Y} (s : CommSq p f g q) :
    ∃! l : B ⟶ X, f ≫ l = p ∧ l ≫ g = q := by
  have h : F.map f ≫ F.map q ≫ inv (F.map g) = F.map p := by
    rw [← Category.assoc, ← F.map_comp, ← s.w, F.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_mem_essImage a hf p _ h
  have hlq : l ≫ g = q := hom_ext_of_mem_essImage a hf
    (by rw [← Category.assoc, hl, s.w])
    (by rw [F.map_comp, hl', Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  refine ⟨l, ⟨hl, hlq⟩, fun m hm ↦ hom_ext_of_mem_essImage a hf (hm.1.trans hl.symm) ?_⟩
  rw [← cancel_mono (F.map g), ← F.map_comp, ← F.map_comp, hm.2, hlq]

/-- Relative insertion is characterized by a lifting property. The reverse implication only
requires the lift against the counit at the given arrow. -/
lemma mem_essImage_iff_llp (f : A ⟶ B) :
    L.essImage (mk f) ↔ ((MorphismProperty.isomorphisms D).inverseImage F).llp f := by
  constructor
  · intro hf X Y g hg
    have : IsIso (F.map g) := hg
    refine ⟨fun s ↦ ?_⟩
    obtain ⟨l, ⟨hl, hl'⟩, _⟩ := existsUnique_lift_of_mem_essImage a hf s
    exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩
  · intro h
    let Z := L.obj ((post F).obj (mk f))
    let r : Z.right ⟶ B := Hom.right (a.counit.app (mk f))
    have hr : Z.hom ≫ r = f := w (a.counit.app (mk f))
    have hi : IsIso (F.map r) :=
      (forget _).map_isIso ((post F).map (a.counit.app (mk f)))
    have sq : CommSq Z.hom f r (𝟙 B) := ⟨hr.trans (Category.comp_id _).symm⟩
    obtain ⟨l⟩ := ((h r hi).sq_hasLift sq).exists_lift
    have e : r ≫ l.l = 𝟙 _ := hom_ext_of_mem_essImage a (L.obj_mem_essImage _)
      (by rw [← Category.assoc, hr, l.fac_left, Category.comp_id])
      (by rw [← cancel_mono (F.map r), ← F.map_comp, ← F.map_comp,
        Category.assoc, l.fac_right, Category.comp_id, Category.id_comp])
    exact ⟨_, ⟨isoMk (Iso.mk r l.l e l.fac_right) hr⟩⟩

end Under

namespace TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  {L : ∀ n, C n ⥤ C (n + 1)} (adj : ∀ n, L n ⊣ R n)
  [∀ n, HasPushouts (C (n + 1))] [∀ n, (L n).Full] [∀ n, (L n).Faithful]
  [∀ n (Y : C (n + 1)) (Z : Under ((R n).obj Y)),
    PreservesColimit (span ((L n).map Z.hom) ((adj n).counit.app Y)) (R n)]

/-- The class of relative insertions is the left lifting class against maps inverted by
evaluation at the given stage. -/
lemma relativeImage_eq_llp (k : ℕ) :
    relativeImage adj k =
      ((MorphismProperty.isomorphisms (C k)).inverseImage (evaluation R k)).llp := by
  ext A B f
  let M : Under ((evaluation R k).obj A) ⥤ Under A := A.relativeInsertAt adj k
  have : M.Full := (A.fullyFaithfulRelativeInsertAt adj k).full
  have : M.Faithful := (A.fullyFaithfulRelativeInsertAt adj k).faithful
  exact Under.mem_essImage_iff_llp (F := evaluation R k) (L := M)
    (A.relativeInsertAtAdjunction adj k) f

/-- Squares against an arrow invertible at the chosen level have a unique lift when their
left side is relatively inserted there. -/
lemma existsUnique_lift_of_relativeImage {k : ℕ} {A B X Y : TowerSection R}
    {f : A ⟶ B} {g : X ⟶ Y} (hf : relativeImage adj k f) [IsIso (g.app k)]
    {p : A ⟶ X} {q : B ⟶ Y} (s : CommSq p f g q) :
    ∃! l : B ⟶ X, f ≫ l = p ∧ l ≫ g = q := by
  let M : Under ((evaluation R k).obj A) ⥤ Under A := A.relativeInsertAt adj k
  have : M.Full := (A.fullyFaithfulRelativeInsertAt adj k).full
  have : M.Faithful := (A.fullyFaithfulRelativeInsertAt adj k).faithful
  have : IsIso ((evaluation R k).map g) := ‹IsIso (g.app k)›
  exact Under.existsUnique_lift_of_mem_essImage (F := evaluation R k) (L := M)
    (A.relativeInsertAtAdjunction adj k) hf s

instance (k : ℕ) : (relativeImage adj k).IsStableUnderRetracts := by
  rw [relativeImage_eq_llp]
  infer_instance

end TowerSection

end CategoryTheory
