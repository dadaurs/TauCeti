/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Small mapping spaces of simplicial nerves

The simplices of the simplicial nerve of a simplicial category `C` whose vertices are in a small
set of objects with small mapping simplicial sets form a small set. In particular the mapping spaces
between such objects are small.

## Main results

* `CategoryTheory.SimplicialNerve.small_rightMappingSpace`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5 and §5.4.1.
-/

public section

open CategoryTheory SimplicialCategory Simplicial Opposite SSet

universe w v u

namespace CategoryTheory.SimplicialNerve

private lemma finite_path {J : Type*} [LinearOrder J] [Finite J] (i j : J) :
    Finite (SimplicialThickening.Path i j) :=
  .of_injective SimplicialThickening.Path.I fun _ _ ↦ SimplicialThickening.Path.ext

private lemma small_sigma_sHom_thickening {J : Type v} [LinearOrder J] [Finite J]
    (i j : SimplicialThickening J) : Small.{w} (Σ n : ℕ, (sHom i j : SSet.{v}) _⦋n⦌) := by
  have : Finite (i ⟶ j) := finite_path i.as j.as
  have (n : ℕ) : Finite ((sHom i j : SSet.{v}) _⦋n⦌) :=
    have (p q : i ⟶ j) : Subsingleton (p ⟶ q) :=
      ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim (α := p.I ⟶ q.I) f.hom g.hom)⟩
    .of_injective (fun (F : ComposableArrows (i ⟶ j) n) k ↦ F.obj k) fun F G h ↦
      CategoryTheory.Functor.ext (fun k ↦ congrFun h k) fun _ _ _ ↦ Subsingleton.elim _ _
  infer_instance

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The simplices of the simplicial nerve with vertices in a small set of objects with small mapping
simplicial sets form a small set. -/
theorem small_simplices (S : Set C) [Small.{w} S]
    (hS : ∀ X ∈ S, ∀ Y ∈ S, Small.{w} (Σ n : ℕ, (sHom X Y : SSet.{v}) _⦋n⦌)) (n : ℕ) :
    Small.{w} {F : (SimplicialNerve C) _⦋n⦌ // ∀ i, F.obj i ∈ S} := by
  let V := SimplicialThickening (ULift.{v} (Fin (n + 1)))
  have : Finite V := .of_injective SimplicialThickening.as fun _ _ h ↦ by
    cases h
    rfl
  have (i j : V) : Small.{w} (Σ n : ℕ, (sHom i j : SSet.{v}) _⦋n⦌) :=
    small_sigma_sHom_thickening i j
  have (o : V → S) (i j : V) : Small.{w} (sHom i j ⟶ (sHom (o i).val (o j).val : SSet.{v})) :=
    have := hS _ (o i).property _ (o j).property
    small_hom _ _
  refine small_of_injective
    (β := Σ o : V → S, ∀ i j : V, sHom i j ⟶ (sHom (o i).val (o j).val : SSet.{v}))
    (f := fun F ↦ ⟨fun i ↦ ⟨F.val.obj i, F.property i⟩, fun i j ↦ F.val.map i j⟩) ?_
  rintro ⟨⟨o, m, _, _⟩, h⟩ ⟨⟨o', m', _, _⟩, h'⟩ H
  obtain ⟨H₁, H₂⟩ := Sigma.mk.inj_iff.1 H
  obtain rfl : o = o' := funext fun i ↦ congrArg Subtype.val (congrFun H₁ i)
  obtain rfl : m = m' := eq_of_heq H₂
  rfl

private lemma obj_eq {x : (SimplicialNerve C) _⦋0⦌} {n : ℕ} (s : (SimplicialNerve C) _⦋n⦌)
    (i : Fin (n + 1))
    (hs : (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s = x) :
    s.obj ⟨⟨i⟩⟩ = vertexEquiv C x := by
  rw [← hs, vertexEquiv_apply, map_apply_obj]
  rfl

/-- The mapping spaces of the simplicial nerve between two objects with small mapping simplicial
sets are small. -/
theorem small_rightMappingSpace (X Y : C)
    (h : ∀ A ∈ ({X, Y} : Set C), ∀ B ∈ ({X, Y} : Set C),
      Small.{w} (Σ n : ℕ, (sHom A B : SSet.{v}) _⦋n⦌)) :
    Small.{w} (Σ n : ℕ, ((SimplicialNerve C).rightMappingSpace ((vertexEquiv C).symm X)
      ((vertexEquiv C).symm Y) : SSet) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} (((SimplicialNerve C).rightMappingSpace ((vertexEquiv C).symm X)
      ((vertexEquiv C).symm Y) : SSet) _⦋n⦌) := by
    have := small_simplices _ h (n + 1)
    refine small_of_injective (β := {F : (SimplicialNerve C) _⦋n + 1⦌ // ∀ i, F.obj i ∈ _})
      (f := fun s ↦ ⟨s.val, fun i ↦ ?_⟩) fun s t H ↦
        Subtype.ext (congrArg (fun F : {F : (SimplicialNerve C) _⦋n + 1⦌ //
          ∀ i, F.obj i ∈ ({X, Y} : Set C)} ↦ F.val) H)
    obtain ⟨⟨i⟩⟩ := i
    cases i using Fin.lastCases with
    | last =>
      exact Or.inr ((obj_eq _ _ (rightMappingSpace.map_const_last s)).trans
        (Equiv.apply_symm_apply _ _))
    | cast j =>
      exact Or.inl ((obj_eq _ _ (rightMappingSpace.map_const_castSucc s j)).trans
        (Equiv.apply_symm_apply _ _))
  infer_instance

end CategoryTheory.SimplicialNerve
