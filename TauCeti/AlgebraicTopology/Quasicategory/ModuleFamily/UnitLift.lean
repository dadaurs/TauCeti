/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitModules
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.UnitInitial
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctor

/-!
# Maps out of unit algebras

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A commutative algebra in `C` is a
section of `q` which sends inert maps to coCartesian edges, and it is a unit algebra if it sends all
maps to coCartesian edges. We show that there is exactly one morphism from a unit algebra to a
commutative algebra in the homotopy category of sections of `q`.

## Main results

* `SSet.LiftCategory.nonempty_unique_of_isUnit`
* `SSet.LiftCategory.isIso_of_isUnit`

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory modulesOver

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

private lemma obj₀Equiv_ofAlgebraFunctors (A : (algebraFunctors q) _⦋0⦌) :
    (ihomOver.obj₀Equiv ((ofAlgebraFunctors q ≫ (commAlgebras q).ι).app _ A)).val =
      algebraFunctors.toSection A := by
  rw [ihomOver.obj₀Equiv_app_coe, homEquiv_ofAlgebraFunctors_ι, algebraFunctors.toSection_def,
    lift_whiskerLeft_assoc, const_comp]

private lemma exists_edge_map_eq {A B : (algebraFunctors q) _⦋0⦌}
    (e : Edge ((ofAlgebraFunctors q ≫ (commAlgebras q).ι).app _ A)
      ((ofAlgebraFunctors q ≫ (commAlgebras q).ι).app _ B)) :
    ∃ e' : Edge A B, e'.map (ofAlgebraFunctors q ≫ (commAlgebras q).ι) = e := by
  have hC {n : SimplexCategoryᵒᵖ} (x : (coherentSections q : SSet).obj n) := iff_of_eq
    (congrArg (fun C : (coherentSections q : SSet).Subcomplex ↦ x ∈ C.obj n)
      (commAlgebras_eq_fullEnhancedSubcategory q))
  have he : e.edge ∈ (commAlgebras q).obj _ :=
    (hC _).2 ((Edge.mem_fullEnhancedSubcategory_obj_iff _ e).2
      ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        ((hC _).1 ((ofAlgebraFunctors q).app _ A).property),
        (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
          ((hC _).1 ((ofAlgebraFunctors q).app _ B).property)⟩)
  let e₁ : Edge ((ofAlgebraFunctors q).app _ A) ((ofAlgebraFunctors q).app _ B) :=
    .mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have h {n : ℕ} (C : (algebraFunctors q) _⦋n⦌) :
      (toAlgebraFunctors q).app _ ((ofAlgebraFunctors q).app _ C) = C :=
    congrArg (fun f ↦ f.app (op ⦋n⦌) C) (commAlgebrasIso q).inv_hom_id
  have h' (C : (commAlgebras q : SSet) _⦋1⦌) :
      (ofAlgebraFunctors q).app _ ((toAlgebraFunctors q).app _ C) = C :=
    congrArg (fun f ↦ f.app (op ⦋1⦌) C) (commAlgebrasIso q).hom_inv_id
  refine ⟨(e₁.map (toAlgebraFunctors q)).ofEq (h A) (h B), Edge.ext ?_⟩
  rw [Edge.map_edge]
  refine (congrArg ((ofAlgebraFunctors q ≫ (commAlgebras q).ι).app _)
    (Edge.ofEq_edge _ (h A) (h B))).trans ?_
  exact congrArg Subtype.val (h' e₁.edge)

variable [SymmetricMonoidal q]

/-- **Unit algebras are initial**, in terms of sections: there is exactly one morphism from a
section which sends all maps to coCartesian edges to a commutative algebra. -/
theorem LiftCategory.nonempty_unique_of_isUnit (u b : LiftCategory q (𝟙 (nerve FinPointed.{u})))
    (hu : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n), (e.map u.val).IsCoCartesian q)
    (hb : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n),
      e.edge ∈ algebraInertEdges → (e.map b.val).IsCoCartesian q) :
    Nonempty (Unique (u ⟶ b)) := by
  have hi : InnerFibration q := SymmetricMonoidal.toCoCartesianFibration.toInnerFibration
  obtain ⟨A, hA⟩ := algebraFunctors.exists_toSection_eq u.val u.property fun _ _ e _ ↦ hu e
  obtain ⟨B, hB⟩ := algebraFunctors.exists_toSection_eq b.val b.property fun _ _ e he ↦ hb e he
  have hAi : (algebraFunctors q).IsInitialVertex A := by
    refine algebraFunctors.isInitialVertex_of_isCoCartesian_ofPoint _ ?_
    refine (hu (nerve.edgeMk ofPoint)).of_edge_eq ?_
    refine .trans ?_ (ihomFamily.mapEdge_edge _ _).symm
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) (nerve.edgeMk ofPoint).edge)
      (hA.symm.trans (algebraFunctors.toSection_def A))).trans ?_
    exact congrArg (fun z ↦ (_ ◁ markedFamily.ι q _ _ ≫ ihomFamily.ev q algebraShape).app (op ⦋1⦌)
      ((nerve.edgeMk ofPoint).edge, z)) (const_app_one A (nerve.edgeMk ofPoint).edge)
  let Ψ := ofAlgebraFunctors q ≫ (commAlgebras q).ι
  have hA' : ihomOver.obj₀Equiv.symm u = Ψ.app _ A := (Equiv.symm_apply_eq _).2
    (Subtype.ext (hA.symm.trans (obj₀Equiv_ofAlgebraFunctors A).symm))
  have hB' : ihomOver.obj₀Equiv.symm b = Ψ.app _ B := (Equiv.symm_apply_eq _).2
    (Subtype.ext (hB.symm.trans (obj₀Equiv_ofAlgebraFunctors B).symm))
  obtain ⟨e₀⟩ := hAi.nonempty_edge B
  have key (φ : HomotopyCategory.mk (Ψ.app _ A) ⟶ HomotopyCategory.mk (Ψ.app _ B)) :
      φ = homMk (e₀.map Ψ) := by
    obtain ⟨e, rfl⟩ := homMk_surjective φ
    obtain ⟨e', rfl⟩ := exists_edge_map_eq e
    obtain ⟨c⟩ := hAi.nonempty_compStruct e' (.id B) e₀
    have h := (homMk_comp_homMk_eq_iff _ _ _).2 ⟨c.map Ψ⟩
    rw [Edge.map_id, homMk_id, Category.comp_id] at h
    exact h
  have h : Nonempty (Unique (HomotopyCategory.mk (ihomOver.obj₀Equiv.symm u) ⟶
      HomotopyCategory.mk (ihomOver.obj₀Equiv.symm b))) := by
    rw [hA', hB']
    exact ⟨⟨⟨homMk (e₀.map Ψ)⟩, key⟩⟩
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨InducedCategory.homMk h.default⟩, fun φ ↦ InducedCategory.hom_ext (h.uniq φ.hom)⟩⟩

/-- Every morphism between unit algebras is an isomorphism. -/
theorem LiftCategory.isIso_of_isUnit {u v : LiftCategory q (𝟙 (nerve FinPointed.{u}))} (φ : u ⟶ v)
    (hu : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n), (e.map u.val).IsCoCartesian q)
    (hv : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n), (e.map v.val).IsCoCartesian q) :
    IsIso φ := by
  obtain ⟨huu⟩ := nonempty_unique_of_isUnit u u hu fun _ _ e _ ↦ hu e
  obtain ⟨hvv⟩ := nonempty_unique_of_isUnit v v hv fun _ _ e _ ↦ hv e
  obtain ⟨hvu⟩ := nonempty_unique_of_isUnit v u hv fun _ _ e _ ↦ hu e
  exact ⟨hvu.default, (huu.uniq _).trans (huu.uniq _).symm, (hvv.uniq _).trans (hvv.uniq _).symm⟩

end SSet
