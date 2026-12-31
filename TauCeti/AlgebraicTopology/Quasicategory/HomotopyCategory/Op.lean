/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
public import TauCeti.CategoryTheory.Bicategory.Tower.Transport
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces

/-!
# Passage to opposites on 2-morphisms of quasicategories

Passage to opposite quasicategories reverses natural transformations. We construct the functor
`(X ⟶ Y)ᵒᵖ ⥤ (Xᵒᵖ ⟶ Yᵒᵖ)` on the categories of 1-morphisms in the bicategory of quasicategories,
show that it is fully faithful and surjective on objects, and deduce that equivalences given by
restriction of functors can be checked after passage to opposites.

## Main definitions and results

* `SSet.QCat.opHomFunctor`: the functor given by passage to opposites.
* `SSet.QCat.isPrecompEquivalence_of_op`: restriction equivalences for opposites.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace Homotopy

open MonoidalCategory CartesianMonoidalCategory

variable {A B : SSet.{u}} {f g k : A ⟶ B}

/-- Every map out of a cylinder on an opposite is the opposite of a map. -/
private lemma exists_opFunctor_map_eq (n : SimplexCategory)
    (T : A.op ⊗ stdSimplex.obj n ⟶ B.op) :
    ∃ T' : A ⊗ stdSimplex.obj n ⟶ B,
      A.op ◁ (stdSimplex.opIso n).inv ≫ opFunctor.map T' = T := by
  obtain ⟨T', hT'⟩ := opFunctor.map_surjective (X := A ⊗ stdSimplex.obj n) (Y := B)
    (A.op ◁ (stdSimplex.opIso n).hom ≫ T)
  refine ⟨T', (congrArg (_ ≫ ·) hT').trans ?_⟩
  exact whiskerLeft_inv_hom_assoc _ _ _

private lemma opFunctor_map_injective' {n : SimplexCategory} {T T' : A ⊗ stdSimplex.obj n ⟶ B}
    (h : A.op ◁ (stdSimplex.opIso n).inv ≫ opFunctor.map T =
      A.op ◁ (stdSimplex.opIso n).inv ≫ opFunctor.map T') : T = T' :=
  opFunctor.map_injective ((cancel_epi (A.op ◁ (stdSimplex.opIso n).inv)).1 h)

/-- Every homotopy between opposite maps is the opposite of a homotopy. -/
lemma op_surjective : Function.Surjective (op : Homotopy f g → _) := fun H ↦ by
  obtain ⟨h, hh⟩ := exists_opFunctor_map_eq _ H.h
  have hc (i : Fin 2) : opFunctor.map (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ h) =
      lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h := by
    rw [← hh]
    exact (opFunctor.map_comp _ _).trans ((congrArg (· ≫ opFunctor.map h)
      (lift_const_comp_opIso_inv A i)).symm.trans (Category.assoc _ _ _))
  exact ⟨.mk' h (opFunctor.map_injective ((hc 1).trans H.h₁))
    (opFunctor.map_injective ((hc 0).trans H.h₀)), RelativeMorphism.Homotopy.ext hh⟩

/-- A two-simplex of homotopies between opposite maps gives one of homotopies between the maps. -/
lemma exists_triangle_of_op (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T = N.op.h) :
    ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h := by
  obtain ⟨T, h₂, h₀, h₁⟩ := h
  obtain ⟨T, rfl⟩ := exists_opFunctor_map_eq _ T
  have hface (i : Fin 3) : A.op ◁ stdSimplex.δ i ≫
      A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T =
      A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (A ◁ stdSimplex.δ i.rev ≫ T) := by
    rw [opFunctor.map_comp, opFunctor_map_whiskerLeft]
    -- The composites pass through `(A ⊗ Δ[2]).op`, which is by definition `A.op ⊗ Δ[2].op`.
    erw [← whiskerLeft_comp_assoc, stdSimplex.δ_comp_opIso_inv, whiskerLeft_comp_assoc]
  rw [hface, op_h] at h₂ h₀ h₁
  exact ⟨T, opFunctor_map_injective' h₀, opFunctor_map_injective' h₂, opFunctor_map_injective' h₁⟩

end Homotopy

namespace QCat

open Bicategory

variable {X Y : QCat.{u}} {f g k : X ⟶ Y}

/-- The 2-morphism represented by the opposite of a homotopy. -/
noncomputable def opClass (H : Homotopy f.hom g.hom) : opMap g ⟶ opMap f :=
  Homotopy.homotopyClass₂ (f := opMap g) (g := opMap f) H.op

lemma opClass_comp_eq_iff (H : Homotopy f.hom g.hom) (J : Homotopy g.hom k.hom)
    (N : Homotopy f.hom k.hom) : opClass J ≫ opClass H = opClass N ↔
      H.homotopyClass₂ ≫ J.homotopyClass₂ = N.homotopyClass₂ :=
  ((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).trans (Homotopy.homMk_comp_eq_iff _ _ _)).trans
    ((⟨Homotopy.exists_triangle_of_op H J N, Homotopy.exists_triangle_op H J N⟩ : Iff _ _).trans
      ((Homotopy.homotopyClass₂_comp_eq_iff _ _ _).trans (Homotopy.homMk_comp_eq_iff _ _ _)).symm)

lemma opClass_id : opClass (f := f) (ihomEdgeEquiv f.hom f.hom (Edge.id _)) = 𝟙 (opMap f) := by
  refine Homotopy.homotopyClass₂_eq_id (f := opMap f) _ ?_
  rw [Homotopy.op_h, ihomEdgeEquiv_id_h, opFunctor.map_comp, opFunctor_map_fst]
  -- The composites pass through `(X ⊗ Δ[1]).op`, which is by definition `X.op ⊗ Δ[1].op`.
  exact CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _

lemma opClass_eq_iff (H J : Homotopy f.hom g.hom) :
    opClass H = opClass J ↔ H.homotopyClass₂ = J.homotopyClass₂ := by
  have := opClass_comp_eq_iff (ihomEdgeEquiv f.hom f.hom (Edge.id _)) H J
  rwa [opClass_id, Homotopy.homotopyClass₂_id, Category.comp_id, Category.id_comp] at this

private lemma class_rep (α : f ⟶ g) :
    (Homotopy.homotopyClass₂_surjective α).choose.homotopyClass₂ = α :=
  (Homotopy.homotopyClass₂_surjective α).choose_spec

/-- **Passage to opposites** on the category of functors between two quasicategories. -/
@[expose]
noncomputable def opHomFunctor (X Y : QCat.{u}) : (X ⟶ Y)ᵒᵖ ⥤ (X.opposite ⟶ Y.opposite) where
  obj f := opMap f.unop
  map α := opClass (Homotopy.homotopyClass₂_surjective α.unop).choose
  map_id f := by
    rw [← opClass_id, opClass_eq_iff, class_rep, Homotopy.homotopyClass₂_id]
    rfl
  map_comp α β := by
    refine ((opClass_comp_eq_iff _ _ _).2 ?_).symm
    rw [class_rep, class_rep, class_rep]
    rfl

lemma opHomFunctor_map_homotopyClass₂ (H : Homotopy f.hom g.hom) :
    (opHomFunctor X Y).map H.homotopyClass₂.op = opClass H :=
  (opClass_eq_iff _ _).2 (class_rep _)

instance : (opHomFunctor X Y).Faithful where
  map_injective {f g} α β h := by
    have := (opClass_eq_iff _ _).1 h
    rw [class_rep, class_rep] at this
    exact Quiver.Hom.unop_inj this

instance : (opHomFunctor X Y).Full where
  map_surjective {f g} α := by
    obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
    obtain ⟨H, rfl⟩ := Homotopy.op_surjective H
    exact ⟨_, opHomFunctor_map_homotopyClass₂ H⟩

lemma opHomFunctor_map_whiskerLeft {Z : QCat.{u}} (j : Z ⟶ X) (α : f ⟶ g) :
    (opHomFunctor Z Y).map (j ◁ α).op = opMap j ◁ (opHomFunctor X Y).map α.op := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  rw [opHomFunctor_map_homotopyClass₂, opClass]
  refine (congrArg (fun β ↦ (opHomFunctor Z Y).map (Quiver.Hom.op β))
    (Homotopy.homotopyClass₂_precomp H j).symm).trans ?_
  refine (opHomFunctor_map_homotopyClass₂ (f := j ≫ f) (g := j ≫ g) _).trans ?_
  exact (congrArg (Homotopy.homotopyClass₂ (f := opMap (j ≫ g)) (g := opMap (j ≫ f)))
    (Homotopy.op_precomp H j.hom)).trans
      (Homotopy.homotopyClass₂_precomp (f := opMap g) (g := opMap f) H.op (opMap j))

/-- **Restriction equivalences and opposites.** If composition with the opposite of `j` is an
equivalence between categories of functors to the opposite of `M`, then composition with `j` is an
equivalence between the corresponding categories of functors to `M`. -/
theorem isPrecompEquivalence_of_op {M : QCat.{u}} {j : X ⟶ Y}
    {Q' : (Y.opposite ⟶ M.opposite) → Prop} {Q : (X.opposite ⟶ M.opposite) → Prop}
    (h : IsPrecompEquivalence (opMap j) Q' Q) :
    IsPrecompEquivalence j (fun f ↦ Q' (opMap f)) fun f ↦ Q (opMap f) where
  comp f hf := h.comp _ hf
  exists_iso g hg := by
    obtain ⟨f, hf, ⟨e⟩⟩ := h.exists_iso _ hg
    obtain ⟨f₀, hf₀⟩ := opFunctor.map_surjective f.hom
    obtain rfl : opMap (ObjectProperty.homMk f₀ : Y ⟶ M) = f := by
      ext1
      exact hf₀
    exact ⟨_, hf, ⟨((opHomFunctor X M).preimageIso (X := op (j ≫ ObjectProperty.homMk f₀))
      (Y := op g) e).symm.unop⟩⟩
  bijective {f g} hf hg := by
    have hop {X : QCat.{u}} (f g : X ⟶ M) :
        Function.Bijective fun η : f ⟶ g ↦ (opHomFunctor X M).map η.op :=
      ⟨fun a b h ↦ Quiver.Hom.op_inj ((opHomFunctor X M).map_injective h), fun a ↦
        ((opHomFunctor X M).map_surjective (X := op g) (Y := op f) a).imp' Quiver.Hom.unop
          fun _ h ↦ h⟩
    refine (Function.Bijective.of_comp_iff' (hop (j ≫ f) (j ≫ g)) _).1 ?_
    have := (h.bijective hg hf).comp (hop f g)
    exact (congrArg Function.Bijective (funext (opHomFunctor_map_whiskerLeft j))).mpr this

end QCat

end SSet

end
