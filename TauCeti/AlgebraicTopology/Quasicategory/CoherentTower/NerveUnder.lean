/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice
public import TauCeti.CategoryTheory.TowerSection.Under

/-!
# Relative coherent sections of a tower of nerves

In the case of ordinary categories, the simplicial coslice under a coherent section
is the simplicial set of coherent sections of the nerves of the levelwise under
categories. The transitions involve the chosen comparison isomorphisms of the base
section, as in the relative construction of Scholze, *Geometry and Higher Category
Theory*, Proposition 6.2.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet

namespace SSet.coherentIso

/-- Applying a functor to a coherent path postcomposes the natural isomorphism. -/
@[reassoc]
lemma nervePath_ihom_map {A B D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    {F G : A ⥤ B} (e : F ≅ G) (H : B ⥤ D) :
    nervePath e ≫ (ihom coherentIso).map (nerveMap H) =
      nervePath (Functor.isoWhiskerRight e H) := by
  rw [nervePath, nervePath, ← MonoidalClosed.curry_natural_right, Category.assoc,
    ← Functor.nerveMap_comp]
  congr 3
  refine CategoryTheory.Functor.hext (by rintro ⟨w, X⟩; induction w <;> rfl) ?_
  rintro ⟨w, X⟩ ⟨w', Y⟩ f
  induction w <;> induction w' <;> simp

end SSet.coherentIso

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, SmallCategory (C n)] {R : ∀ n, C (n + 1) ⥤ C n}
  (A : TowerSection R)

/-- The vertex in the coherent tower corresponding to an ordinary section. -/
noncomputable def nerveVertex : (nerveDiagram R).sections _⦋0⦌ :=
  (nerveComparison R).app _ (nerveEquiv.symm A)

@[simp]
lemma nerveVertex_ev (n : ℕ) :
    ((nerveDiagram R).ev n).app _ A.nerveVertex = nerveEquiv.symm (A.obj n) := by
  erw [nerveVertex, ← NatTrans.comp_app_apply, nerveComparison_ev]
  exact nerveMap_app_nerveEquiv_symm _ _

/-- The simplicial set of coherent sections under a fixed section. -/
noncomputable abbrev underNerveSections :=
  (nerveDiagram (C := fun n ↦ Under (A.obj n)) A.underTransition).sections

/-- Passing to the nerve, the equivalence between the category under a section
and the category of sections of the under categories is a strict isomorphism. -/
def underNerveIso : nerve A.UnderSection ≅ nerve (Under A) where
  hom := nerveMap A.sectionToUnder
  inv := nerveMap A.underToSection
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Coherent families of arrows out of a section are precisely the simplices
of the coslice under the corresponding vertex. -/
noncomputable def nerveUnderIso :
    A.underNerveSections ≅ coslice (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) :=
  (nerveIso (C := fun n ↦ Under (A.obj n)) A.underTransition).symm ≪≫
    A.underNerveIso ≪≫ nerve.cosliceIso A ≪≫
      asIso (coslice.map (𝟙 _) (nerveComparison R) (by
        erw [Category.id_comp, const_comp]
        rfl))

/-- Every vertex of the coherent tower arises from a unique ordinary section. -/
lemma nerveVertex_bijective :
    Function.Bijective (nerveVertex (R := R)) :=
  ((nerveIso R).app (Opposite.op ⦋0⦌)).toEquiv.bijective.comp nerveEquiv.symm.bijective

@[reassoc]
lemma nerveUnderIso_hom_π :
    A.nerveUnderIso.hom ≫ coslice.π (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) =
      (nerveIso (C := fun n ↦ Under (A.obj n)) A.underTransition).inv ≫
        nerveMap (A.sectionToUnder ⋙ Under.forget A) ≫ nerveComparison R := by
  simp only [nerveUnderIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    coslice.map_π, Functor.nerveMap_comp]
  erw [reassoc_of% (nerve.cosliceIso_hom_comp_π A)]
  rfl

/-- Evaluating the coslice projection forgets the arrow at the indicated level. -/
@[reassoc]
lemma nerveUnderIso_hom_π_ev (n : ℕ) :
    A.nerveUnderIso.hom ≫ coslice.π (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) ≫
        (nerveDiagram R).ev n =
      (nerveDiagram (C := fun k ↦ Under (A.obj k)) A.underTransition).ev n ≫
        nerveMap (Under.forget (A.obj n)) := by
  rw [nerveUnderIso_hom_π_assoc, nerveComparison_ev]
  exact (nerveIso_inv_nerveMap_evaluation_assoc
    (C := fun k ↦ Under (A.obj k)) A.underTransition n (nerveMap (Under.forget (A.obj n))))

/-- The coslice projection also forgets the structure arrows on coherent paths. -/
@[reassoc]
lemma nerveUnderIso_hom_π_step (n : ℕ) :
    A.nerveUnderIso.hom ≫ coslice.π (const A.nerveVertex : Δ[0] ⟶ (nerveDiagram R).sections) ≫
        (nerveDiagram R).step n =
      (nerveDiagram (C := fun k ↦ Under (A.obj k)) A.underTransition).step n ≫
        (ihom coherentIso).map (nerveMap (Under.forget (A.obj n))) := by
  rw [nerveUnderIso_hom_π_assoc, nerveComparison_step]
  erw [coherentIso.nerveMap_nervePath, ← nerveIso_inv_nervePath_comparison, Category.assoc,
    coherentIso.nervePath_ihom_map]
  rfl

end CategoryTheory.TowerSection
