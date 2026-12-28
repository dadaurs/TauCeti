/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.NerveRelativeInsertion
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.CategoryTheory.TowerSection.RelativeImage

/-!
# Essential images of insertions in coherent towers of nerves

Essential images of functors of quasicategories are tested on homotopy categories.
For towers of nerves this recovers the ordinary tail criterion, and for the relative
embeddings it gives the counit pushout criterion under the required preservation
assumptions. The tail starts at the proposed affine level, as in Scholze,
*Geometry and Higher Category Theory*, Definition 6.5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial

namespace SSet

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Passing to the homotopy category of the nerve detects isomorphism of objects. -/
lemma nonempty_iso_mk_nerve_iff (A B : C) :
    Nonempty (HomotopyCategory.mk (X := nerve C) (nerveEquiv.symm A) ≅
      .mk (nerveEquiv.symm B)) ↔ Nonempty (A ≅ B) := by
  refine ⟨fun h ↦ ?_, fun ⟨i⟩ ↦ ⟨i.toNerveHomotopyCategory⟩⟩
  obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.mp h
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have := (nerve.isEquivalence_edgeMk_iff f).mp he
  exact ⟨asIso f⟩

/-- Taking a nerve preserves and reflects membership in the essential image. -/
lemma mem_essImage_mapHomotopyCategory_nerveMap_iff (F : C ⥤ D) (B : D) :
    (mapHomotopyCategory (nerveMap F)).essImage (.mk (nerveEquiv.symm B)) ↔ F.essImage B := by
  constructor
  · rintro ⟨a, h⟩
    induction a with | mk x =>
      obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
      erw [mapHomotopyCategory_obj_mk, nerveMap_app_nerveEquiv_symm] at h
      exact ⟨A, (nonempty_iso_mk_nerve_iff _ _).mp h⟩
  · rintro ⟨A, h⟩
    refine ⟨.mk (nerveEquiv.symm A), ?_⟩
    erw [mapHomotopyCategory_obj_mk, nerveMap_app_nerveEquiv_symm]
    exact (nonempty_iso_mk_nerve_iff _ _).mpr h

/-- The same criterion for a functor presented by a map of nerves via isomorphisms
of simplicial sets on both sides. -/
lemma mem_essImage_mapHomotopyCategory_iff_of_nerve {X Y : SSet.{u}}
    (F : C ⥤ D) (i : nerve C ≅ X) (j : nerve D ≅ Y) (f : X ⟶ Y)
    (h : i.hom ≫ f = nerveMap F ≫ j.hom) (B : D) :
    (mapHomotopyCategory f).essImage (.mk (j.hom.app _ (nerveEquiv.symm B))) ↔ F.essImage B := by
  have : (mapHomotopyCategory i.hom).IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso i)).isEquivalence_functor
  have : (mapHomotopyCategory j.hom).IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso j)).isEquivalence_functor
  rw [← Functor.essImage_comp_apply_of_essSurj (F := mapHomotopyCategory i.hom),
    ← mapHomotopyCategory_comp, h, mapHomotopyCategory_comp,
    ← mem_essImage_mapHomotopyCategory_nerveMap_iff F B]
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    exact ⟨a, ⟨(mapHomotopyCategory j.hom).preimageIso e⟩⟩
  · rintro ⟨a, ⟨e⟩⟩
    exact ⟨a, ⟨(mapHomotopyCategory j.hom).mapIso e⟩⟩

end SSet

namespace CategoryTheory.TowerSection

open Limits

variable {C : ℕ → Type u} [∀ n, SmallCategory (C n)]
  {R : ∀ n, C (n + 1) ⥤ C n} {L : ∀ n, C n ⥤ C (n + 1)}
  (adj : ∀ n, L n ⊣ R n) [∀ n, (L n).Full] [∀ n, (L n).Faithful]

/-- A coherent section of nerves comes from level `k` exactly when all its step
adjuncts starting at `k` are invertible. -/
lemma mem_essImage_nerveInsertAt_iff (X : TowerSection R) (k : ℕ) :
    (mapHomotopyCategory (nerveInsertAt adj k)).essImage (.mk X.nerveVertex) ↔
      ∀ n ≥ k, IsIso ((stepAdjunct adj n).app X) :=
  (mem_essImage_mapHomotopyCategory_iff_of_nerve (insertAt adj k)
      (Iso.refl _) (nerveIso R) (nerveInsertAt adj k) (Category.id_comp _) X).trans
    (mem_essImage_insertAt_iff adj X k)

/-- Equivalently, the higher terms of the section lie in the levelwise images. -/
lemma mem_essImage_nerveInsertAt_iff_levelwise (X : TowerSection R) (k : ℕ) :
    (mapHomotopyCategory (nerveInsertAt adj k)).essImage (.mk X.nerveVertex) ↔
      ∀ n ≥ k, (L n).essImage (X.obj (n + 1)) :=
  (mem_essImage_nerveInsertAt_iff adj X k).trans
    (forall_congr' fun n ↦ forall_congr' fun _ ↦ isIso_stepAdjunct_iff adj X n)

/-- A test for an arbitrary vertex, using only its evaluations at the higher levels. -/
lemma mem_essImage_nerveInsertAt_iff_ev (x : (nerveDiagram R).sections _⦋0⦌) (k : ℕ) :
    (mapHomotopyCategory (nerveInsertAt adj k)).essImage (.mk x) ↔
      ∀ n ≥ k, (L n).essImage (nerveEquiv (((nerveDiagram R).ev (n + 1)).app _ x)) := by
  obtain ⟨X, rfl⟩ := nerveVertex_bijective.surjective x
  simp only [mem_essImage_nerveInsertAt_iff_levelwise, nerveVertex_ev, Equiv.apply_symm_apply]

variable (A : TowerSection R)

/-- Identify arrows under an ordinary section with the simplicial coslice
under its corresponding coherent vertex. -/
noncomputable def nerveCosliceIso :
    nerve (Under A) ≅ coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) :=
  nerve.cosliceIso A ≪≫ asIso (coslice.map (𝟙 _) (nerveComparison R) (by
    erw [Category.id_comp, const_comp]
    rfl))

@[reassoc]
lemma nerveCosliceIso_hom_π :
    A.nerveCosliceIso.hom ≫ coslice.π (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) =
      nerveMap (Under.forget A) ≫ nerveComparison R := by
  simp only [nerveCosliceIso, Iso.trans_hom, asIso_hom, Category.assoc, coslice.map_π]
  erw [reassoc_of% (nerve.cosliceIso_hom_comp_π A)]

/-- The coslice vertex attached to a morphism of sections. -/
noncomputable def nerveUnderVertex {A B : TowerSection R} (f : A ⟶ B) :
    (coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections)) _⦋0⦌ :=
  A.nerveCosliceIso.hom.app _ (nerveEquiv.symm (Under.mk f))

@[simp]
lemma nerveUnderVertex_π {A B : TowerSection R} (f : A ⟶ B) :
    (coslice.π (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections)).app _
      (nerveUnderVertex f) = B.nerveVertex := by
  erw [nerveUnderVertex, ← NatTrans.comp_app_apply, nerveCosliceIso_hom_π, NatTrans.comp_app_apply,
    nerveMap_app_nerveEquiv_symm]
  rfl

variable [∀ n, HasPushouts (C (n + 1))]
  [∀ n (X : Under ((R n).obj (A.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (A.obj (n + 1)))) (R n)]

@[reassoc]
lemma cosliceIso_hom_nerveRelativeInsertAt (k : ℕ) :
    (nerve.cosliceIso (A.obj k)).hom ≫ A.nerveRelativeInsertAt adj k =
      nerveMap (A.relativeInsertAt adj k) ≫ A.nerveCosliceIso.hom := by
  rw [nerveRelativeInsertAt, Iso.hom_inv_id_assoc]
  simp only [nerveInsertAt, nerveUnderIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [show nerveComparison (C := fun n ↦ Under (A.obj n)) A.underTransition =
    (nerveIso (C := fun n ↦ Under (A.obj n)) A.underTransition).hom from rfl,
    Iso.hom_inv_id_assoc]
  rfl

variable {A} {B : TowerSection R}

/-- Relative insertion on simplicial coslices is detected by pushout squares in the tail. -/
lemma mem_essImage_nerveRelativeInsertAt_iff (f : A ⟶ B) (k : ℕ) :
    (mapHomotopyCategory (A.nerveRelativeInsertAt adj k)).essImage
      (.mk (nerveUnderVertex f)) ↔
      ∀ n ≥ k, IsPushout ((L n).map ((R n).map (f.app (n + 1))))
        ((adj n).counit.app (A.obj (n + 1))) ((adj n).counit.app (B.obj (n + 1)))
        (f.app (n + 1)) :=
  (mem_essImage_mapHomotopyCategory_iff_of_nerve (A.relativeInsertAt adj k)
    (nerve.cosliceIso (A.obj k)) A.nerveCosliceIso (A.nerveRelativeInsertAt adj k)
    (cosliceIso_hom_nerveRelativeInsertAt adj A k) (Under.mk f)).trans
      (mem_essImage_relativeInsertAt_iff adj f k)

variable {D : TowerSection R}
  [∀ n (X : Under ((R n).obj (B.obj (n + 1)))),
    PreservesColimit (span ((L n).map X.hom) ((adj n).counit.app (B.obj (n + 1)))) (R n)]

/-- Composition and left cancellation for relative insertion on the simplicial coslices. -/
lemma mem_essImage_nerveRelativeInsertAt_comp_iff (f : A ⟶ B) (g : B ⟶ D) (k : ℕ)
    (hf : (mapHomotopyCategory (A.nerveRelativeInsertAt adj k)).essImage
      (.mk (nerveUnderVertex f))) :
    (mapHomotopyCategory (A.nerveRelativeInsertAt adj k)).essImage
      (.mk (nerveUnderVertex (f ≫ g))) ↔
    (mapHomotopyCategory (B.nerveRelativeInsertAt adj k)).essImage (.mk (nerveUnderVertex g)) := by
  rw [mem_essImage_nerveRelativeInsertAt_iff, ← mem_essImage_relativeInsertAt_iff] at hf
  rw [mem_essImage_nerveRelativeInsertAt_iff, ← mem_essImage_relativeInsertAt_iff,
    mem_essImage_nerveRelativeInsertAt_iff, ← mem_essImage_relativeInsertAt_iff]
  exact mem_essImage_relativeInsertAt_comp_iff adj f g k hf

end CategoryTheory.TowerSection
