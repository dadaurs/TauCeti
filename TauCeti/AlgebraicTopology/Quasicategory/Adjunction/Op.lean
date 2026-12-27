/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op

/-!
# Adjunctions between opposite quasicategories

Passing to opposites exchanges left and right adjoints: if `F ⊣ G` then `Gᵒᵖ ⊣ Fᵒᵖ`
(`SSet.QCat.nonempty_adjunction_op`), and `F` has a right adjoint as soon as `Fᵒᵖ` has a left
adjoint (`SSet.QCat.exists_adjunction_of_op`). The unit and the counit are represented by
homotopies, and reversing these gives the counit and the unit of the opposite adjunction. In
particular the opposite of a categorical equivalence is final
(`SSet.QCat.IsCategoricalEquivalence.isFinal_op`), so that restriction along a categorical
equivalence preserves limits.

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.QCat

variable {C D : QCat.{u}}

/-- The opposite of a quasicategory, as an object of the bicategory of quasicategories. -/
abbrev opposite (C : QCat.{u}) : QCat.{u} := ⟨C.obj.op, inferInstance⟩

/-- The opposite of a functor of quasicategories. -/
abbrev opMap (F : C ⟶ D) : C.opposite ⟶ D.opposite := ObjectProperty.homMk (opFunctor.map F.hom)

/-- Passing to opposites exchanges left and right adjoints. -/
theorem nonempty_adjunction_op {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G) :
    Nonempty (Bicategory.Adjunction (opMap G) (opMap F)) := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  obtain ⟨J, hJ⟩ := Homotopy.homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  have hl := (Homotopy.homMk_comp_eq_id_iff _ _).1
    ((Homotopy.homotopyClass₂_comp_eq_id_iff (f := F) (g := F ≫ G ≫ F) _ _).1
      (adj.left_triangle_homotopyClass₂ H J hH hJ))
  have hr := (Homotopy.homMk_comp_eq_id_iff _ _).1
    ((Homotopy.homotopyClass₂_comp_eq_id_iff (f := G) (g := G ≫ F ≫ G) _ _).1
      (adj.right_triangle_homotopyClass₂ H J hH hJ))
  obtain ⟨S, hS₂, hS₀, hS₁⟩ := Homotopy.exists_triangle_id_op _ _ hl
  obtain ⟨T, hT₂, hT₀, hT₁⟩ := Homotopy.exists_triangle_id_op _ _ hr
  -- The reversed unit and counit, with the endpoints of an adjunction between opposites:
  -- `opFunctor` preserves identities and composites by definition.
  let J' : Homotopy (𝟙 D.obj.op) (opFunctor.map G.hom ≫ opFunctor.map F.hom) := J.op
  let H' : Homotopy (opFunctor.map F.hom ≫ opFunctor.map G.hom) (𝟙 C.obj.op) := H.op
  exact ⟨.ofHomotopies (F := opMap G) (G := opMap F) J' H'
    ((Homotopy.homotopyClass₂_comp_eq_id_iff (f := opMap G)
      (g := opMap G ≫ opMap F ≫ opMap G) _ _).2 ((Homotopy.homMk_comp_eq_id_iff _ _).2 ⟨T,
        hT₂.trans (congrArg (·.h) (Homotopy.op_postcomp J G.hom)),
        hT₀.trans (congrArg (·.h) (Homotopy.op_precomp H G.hom)), hT₁⟩))
    ((Homotopy.homotopyClass₂_comp_eq_id_iff (f := opMap F)
      (g := opMap F ≫ opMap G ≫ opMap F) _ _).2 ((Homotopy.homMk_comp_eq_id_iff _ _).2 ⟨S,
        hS₂.trans (congrArg (·.h) (Homotopy.op_precomp J F.hom)),
        hS₀.trans (congrArg (·.h) (Homotopy.op_postcomp H F.hom)), hS₁⟩))⟩

/-- An isomorphism of the underlying simplicial sets is an equivalence of quasicategories. -/
noncomputable def equivalenceOfIso (e : C.obj ≅ D.obj) : Bicategory.Equivalence C D :=
  .mkOfAdjointifyCounit (f := ObjectProperty.homMk e.hom) (g := ObjectProperty.homMk e.inv)
    (eqToIso (by ext1; exact e.hom_inv_id.symm)) (eqToIso (by ext1; exact e.inv_hom_id))

/-- The functor underlying the equivalence given by an isomorphism. -/
@[simp]
lemma equivalenceOfIso_hom (e : C.obj ≅ D.obj) :
    (equivalenceOfIso e).hom = ObjectProperty.homMk e.hom := (rfl)

/-- The inverse of the equivalence given by an isomorphism. -/
@[simp]
lemma equivalenceOfIso_inv (e : C.obj ≅ D.obj) :
    (equivalenceOfIso e).inv = ObjectProperty.homMk e.inv := (rfl)

/-- A functor is a left adjoint if its opposite is a right adjoint. -/
theorem exists_adjunction_of_op {F : C ⟶ D} {L : D.opposite ⟶ C.opposite}
    (adj : Bicategory.Adjunction L (opMap F)) :
    ∃ G : D ⟶ C, Nonempty (Bicategory.Adjunction F G) := by
  obtain ⟨a⟩ := nonempty_adjunction_op adj
  let eC := equivalenceOfIso (C := C.opposite.opposite) (D := C)
    (opFunctorCompOpFunctorIso.app C.obj)
  let eD := equivalenceOfIso (C := D.opposite.opposite) (D := D)
    (opFunctorCompOpFunctorIso.app D.obj)
  have hF : eC.inv ≫ opMap (opMap F) ≫ eD.hom = F := by
    ext1
    exact (Iso.inv_comp_eq (opFunctorCompOpFunctorIso.app C.obj)).2
      (opFunctorCompOpFunctorIso.hom.naturality F.hom)
  obtain ⟨b⟩ : Nonempty (Bicategory.Adjunction eC.inv eC.hom) := ⟨eC.symm.adj⟩
  exact ⟨_, ⟨hF ▸ b.comp (a.comp eD.adj)⟩⟩

/-- The opposite of a categorical equivalence is final. -/
theorem IsCategoricalEquivalence.isFinal_op {f : C ⟶ D} (hf : IsCategoricalEquivalence f) :
    IsFinal (opFunctor.map f.hom) := by
  obtain ⟨_, _, ⟨a⟩, _⟩ := hf.exists_mutual_adjunction
  obtain ⟨b⟩ := nonempty_adjunction_op a
  exact isFinal_of_adjunction b

end SSet.QCat
