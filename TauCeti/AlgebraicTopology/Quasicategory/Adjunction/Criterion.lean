/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.JoinCylinder

/-!
# Existence of adjoints from universal arrows

A functor `G : A ⟶ B` of quasicategories has a left adjoint if and only if the comma quasicategory
`A ×_B B_{b/}` has an initial vertex for every vertex `b` of `B`
(`SSet.QCat.exists_adjunction_iff_forall_isInitialVertex`).

For the inclusion of a full subcategory the left adjoint is a right Kan extension of the identity.
The general case follows by factoring `G` as the inclusion of `A` in the join cylinder of `G`, which
is the inclusion of a full subcategory, followed by the projection to `B`, which has the inclusion
of `B` as a left adjoint.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.2.4.2 and 5.2.4.4.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet.QCat

variable {A B : QCat.{u}}

/-- The predicate of lying over the vertex `1` in the join cylinder. -/
private def OverOne (i : A.obj ⟶ B.obj) (v : (joinCylinder i) _⦋0⦌) : Prop :=
  ((joinCylinder.π i).app _ v : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1

private lemma ι_comp_π (i : A.obj ⟶ B.obj) :
    ((joinCylinder i).fullEnhancedSubcategory (OverOne i)).ι ≫ joinCylinder.π i =
      const (stdSimplex.const 1 1 _) := by
  rw [← range_le_joinFiber_iff]
  rintro m _ ⟨⟨x, hx⟩, rfl⟩
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ m
  refine (mem_joinFiber_iff _ _ _).2 fun j ↦ ?_
  have := (mem_fullEnhancedSubcategory_obj_iff_forall_fin _ _).1 hx j
  rw [OverOne, NatTrans.naturality_apply] at this
  exact this

/-- The inclusion of the source of a functor in its join cylinder is, up to isomorphism, the
inclusion of a full subcategory. -/
private lemma exists_iso (i : A.obj ⟶ B.obj) :
    ∃ e : A.obj ≅ ((joinCylinder i).fullEnhancedSubcategory (OverOne i) : SSet.{u}),
      e.hom ≫ ((joinCylinder i).fullEnhancedSubcategory (OverOne i)).ι = joinCylinder.inr i := by
  let S := (joinCylinder i).fullEnhancedSubcategory (OverOne i)
  have hS : Subcomplex.range (joinCylinder.inr i) ≤ S :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ by
      rw [OverOne, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, joinCylinder.inr_π]
      rfl
  obtain ⟨g, hg⟩ := joinCylinder.exists_comp_inr_eq (ι_comp_π i)
  refine ⟨⟨Subcomplex.lift _ hS, g, ?_, ?_⟩, Subcomplex.lift_ι _ hS⟩
  · rw [← cancel_mono (joinCylinder.inr i), Category.assoc, hg, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, hg, Category.id_comp]

/-- **Existence of left adjoints.** If the comma quasicategory `A ×_B B_{b/}` of a functor
`G : A ⟶ B` has an initial vertex for every vertex `b` of `B`, then `G` has a left adjoint. -/
theorem exists_adjunction_of_forall_isInitialVertex (G : A ⟶ B)
    (h : ∀ b, ∃ z, (comma G.hom b).IsInitialVertex z) :
    ∃ L : B ⟶ A, Nonempty (Bicategory.Adjunction L G) := by
  let i := G.hom
  let M : QCat.{u} := ⟨joinCylinder i, inferInstance⟩
  let S : QCat.{u} := ⟨(M.obj.fullEnhancedSubcategory (OverOne i) : SSet.{u}), inferInstance⟩
  obtain ⟨e, he⟩ := exists_iso i
  obtain ⟨Λ, adj, -⟩ := exists_adjunction_fullEnhancedSubcategory_ι (C := M) (P := OverOne i)
    fun m hm ↦ by
      -- A vertex which is not over `1` is a vertex `b` of `B`.
      have hm₀ : (const m : Δ[0] ⟶ joinCylinder i) ≫ joinCylinder.π i =
          const (stdSimplex.const 1 0 _) := by
        rw [const_comp]
        congr 1
        refine stdSimplex.ext _ _ fun j ↦ ?_
        rw [Fin.fin_one_eq_zero j]
        exact not_not.1 fun h ↦ hm (Fin.eq_one_of_ne_zero _ h)
      obtain ⟨b, rfl⟩ : ∃ b, (joinCylinder.inl i).app _ b = m :=
        ⟨(joinCylinder.toBase i).app _ m, by
          have := joinCylinder.toBase_inl_of_comp_π hm₀
          rw [const_comp] at this
          simpa using ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌))
            (stdSimplex.const 0 0 _)⟩
      obtain ⟨z, hz⟩ := h b
      have : IsIso (comma.map (b := (joinCylinder.inl i).app _ b) e.hom he) :=
        (comma.isPullback_map e.hom he).isIso_snd_of_isIso
      exact ⟨_, (isInitialVertex_iff_of_iso ((joinCylinder.commaIso i b).symm ≪≫
        asIso (comma.map (b := (joinCylinder.inl i).app _ b) e.hom he)) z).2 hz⟩
  obtain ⟨adj₀⟩ := joinCylinder.nonempty_adjunction i
  let E : Bicategory.Equivalence S A :=
    .mkOfAdjointifyCounit (f := ObjectProperty.homMk e.inv) (g := ObjectProperty.homMk e.hom)
      (eqToIso (by ext1; exact e.inv_hom_id.symm)) (eqToIso (by ext1; exact e.hom_inv_id))
  have hG : (E.inv ≫ ObjectProperty.homMk (M.obj.fullEnhancedSubcategory (OverOne i)).ι) ≫
      ObjectProperty.homMk (joinCylinder.toBase i) = G := by
    ext1
    exact (congrArg (· ≫ joinCylinder.toBase i) he).trans joinCylinder.inr_toBase
  exact ⟨_, ⟨hG ▸ adj₀.comp (adj.comp E.adj)⟩⟩

/-- **Existence of left adjoints.** A functor `G : A ⟶ B` of quasicategories has a left adjoint if
and only if every comma quasicategory `A ×_B B_{b/}` has an initial vertex. -/
theorem exists_adjunction_iff_forall_isInitialVertex (G : A ⟶ B) :
    (∃ L : B ⟶ A, Nonempty (Bicategory.Adjunction L G)) ↔
      ∀ b, ∃ z, (comma G.hom b).IsInitialVertex z := by
  refine ⟨fun ⟨L, ⟨adj⟩⟩ b ↦ ?_, exists_adjunction_of_forall_isInitialVertex G⟩
  obtain ⟨z, hz, -⟩ := adj.exists_isInitialVertex_comma b
  exact ⟨z, hz⟩

end SSet.QCat
