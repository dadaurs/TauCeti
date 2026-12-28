/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Constructions of simplicial sets with a small set of simplices

A simplicial set `X` is small relative to the universe `w` when `Σ n, X _⦋n⦌` is `w`-small. This
file collects the stability of this condition: it holds for the standard simplices, for universe
lifts, for subcomplexes, products and small coproducts of small simplicial sets, and for the source
of a map with small fibres to a small simplicial set.

## Main declarations

* `SSet.small_sigma_stdSimplex`, `SSet.small_sigma_uliftFunctor`, `SSet.small_sigma_of_mono`,
  `SSet.small_sigma_subcomplex`, `SSet.small_sigma_tensorObj`, `SSet.small_sigma_of_iso`,
  `SSet.small_sigma_coproduct`.
* `SSet.small_hom`: the maps between two small simplicial sets form a small set.
* `SSet.HasSmallFibers p`: the map `p` has `w`-small sets of simplices over each simplex of its
  target.
-/

public section

universe w v u

open CategoryTheory Limits Simplicial MonoidalCategory

namespace SSet

/-- If the total set of simplices of `X` is small, then so is the set of simplices in each
dimension. -/
lemma small_obj_of_small_sigma (X : SSet.{u}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] (n : ℕ) :
    Small.{w} (X _⦋n⦌) :=
  small_of_injective (f := Sigma.mk (β := fun m : ℕ ↦ X _⦋m⦌) n) sigma_mk_injective

/-- The maps from a small simplicial set to a small simplicial set form a small set. -/
lemma small_hom (X Y : SSet.{u}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] :
    Small.{w} (X ⟶ Y) :=
  small_of_injective (β := (Σ n : ℕ, X _⦋n⦌) → Σ n : ℕ, Y _⦋n⦌)
    (f := fun f x ↦ ⟨x.1, f.app _ x.2⟩) fun f g h ↦ by
      ext ⟨n⟩ x
      induction n using SimplexCategory.rec with | _ n
      exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h ⟨n, x⟩)).2

lemma small_sigma_stdSimplex (m : ℕ) : Small.{w} (Σ n : ℕ, (Δ[m] : SSet.{u}) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((Δ[m] : SSet.{u}) _⦋n⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  infer_instance

lemma small_sigma_uliftFunctor (X : SSet.{v}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, (uliftFunctor.{u}.obj X) _⦋n⦌) :=
  small_of_injective (f := fun x ↦ (⟨x.1, x.2.down⟩ : Σ n : ℕ, X _⦋n⦌)) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact Sigma.ext rfl (heq_of_eq (ULift.ext (eq_of_heq h))))

/-- A coproduct of small simplicial sets over a small index type is small. -/
lemma small_sigma_coproduct {I : Type u} [Small.{w} I] (X : I → SSet.{u})
    [∀ i, Small.{w} (Σ n : ℕ, X i _⦋n⦌)] : Small.{w} (Σ n : ℕ, (∐ X : SSet.{u}) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((∐ X : SSet.{u}) _⦋n⦌) := by
    have (i : I) := small_obj_of_small_sigma.{w} (X i) n
    exact small_map (sigmaObjIso X _ ≪≫ Types.coproductIso _).toEquiv
  infer_instance

/-- A map of simplicial sets has *small fibres* when the simplices over each simplex of the target
form a small set. -/
class HasSmallFibers {X Y : SSet.{u}} (p : X ⟶ Y) : Prop where
  small (p) (n : SimplexCategoryᵒᵖ) (y : Y.obj n) : Small.{w} {x : X.obj n // p.app n x = y}

section

variable {X Y Z : SSet.{u}}

instance (p : X ⟶ Y) [Mono p] : HasSmallFibers.{w} p where
  small n y := by
    have : Subsingleton {x : X.obj n // p.app n x = y} :=
      ⟨fun a b ↦ Subtype.ext ((mono_iff_injective (p.app n)).1 inferInstance
        (a.property.trans b.property.symm))⟩
    infer_instance

/-- The source of a map with small fibres to a small simplicial set is small. -/
lemma small_sigma_of_hasSmallFibers (p : X ⟶ Y) [HasSmallFibers.{w} p]
    [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] : Small.{w} (Σ n : ℕ, X _⦋n⦌) := by
  have := small_obj_of_small_sigma.{w} Y
  have (n : ℕ) : Small.{w} (X _⦋n⦌) := by
    have := HasSmallFibers.small.{w} p (.op ⦋n⦌)
    exact small_of_injective (Equiv.sigmaFiberEquiv (p.app (.op ⦋n⦌))).symm.injective
  infer_instance

lemma small_sigma_of_mono (p : X ⟶ Y) [Mono p] [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, X _⦋n⦌) :=
  small_sigma_of_hasSmallFibers p

lemma small_sigma_of_iso (e : X ≅ Y) [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, X _⦋n⦌) :=
  small_sigma_of_mono e.hom

lemma small_sigma_subcomplex [Small.{w} (Σ n : ℕ, X _⦋n⦌)] (A : X.Subcomplex) :
    Small.{w} (Σ n : ℕ, (A : SSet) _⦋n⦌) :=
  small_sigma_of_mono A.ι

lemma small_sigma_tensorObj [Small.{w} (Σ n : ℕ, X _⦋n⦌)] [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, (X ⊗ Y) _⦋n⦌) := by
  have (n : ℕ) : Small.{w} ((X ⊗ Y) _⦋n⦌) := by
    have := small_obj_of_small_sigma.{w} X n
    have := small_obj_of_small_sigma.{w} Y n
    exact inferInstanceAs (Small.{w} (X _⦋n⦌ × Y _⦋n⦌))
  infer_instance

/-- The set of maps between small simplicial sets is small. -/
lemma small_hom (A B : SSet.{u}) [Small.{w} (Σ n : ℕ, A _⦋n⦌)] [Small.{w} (Σ n : ℕ, B _⦋n⦌)] :
    Small.{w} (A ⟶ B) := by
  have (n : ℕ) := small_obj_of_small_sigma.{w} A n
  have (n : ℕ) := small_obj_of_small_sigma.{w} B n
  refine small_of_injective (β := ∀ n : ℕ, A _⦋n⦌ → B _⦋n⦌) (f := fun f n ↦ f.app (.op ⦋n⦌))
    fun f g h ↦ ?_
  ext ⟨⟨n⟩⟩ x
  exact congrFun (congrFun h n) x

/-- A map from a small simplicial set has small fibres. -/
lemma HasSmallFibers.of_small (p : X ⟶ Y) [Small.{w} (Σ n : ℕ, X _⦋n⦌)] :
    HasSmallFibers.{w} p where
  small := by
    rintro ⟨⟨n⟩⟩ y
    have := small_obj_of_small_sigma.{w} X n
    infer_instance

/-- Maps with small fibres are stable under composition with a monomorphism on the left. -/
lemma HasSmallFibers.comp_of_mono (i : X ⟶ Y) [Mono i] (p : Y ⟶ Z) [HasSmallFibers.{w} p] :
    HasSmallFibers.{w} (i ≫ p) where
  small n z := by
    have := HasSmallFibers.small.{w} p n z
    exact small_of_injective (β := {y : Y.obj n // p.app n y = z})
      (f := fun x ↦ ⟨i.app n x.val, x.property⟩) fun a b h ↦
        Subtype.ext ((mono_iff_injective (i.app n)).1 inferInstance (congrArg Subtype.val h))

/-- Maps with small fibres are stable under base change. -/
lemma HasSmallFibers.of_isPullback {X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {f : X' ⟶ X}
    {g : Y' ⟶ Y} (h : IsPullback f p' p g) [HasSmallFibers.{w} p] : HasSmallFibers.{w} p' where
  small n y := by
    have := HasSmallFibers.small.{w} p n (g.app n y)
    have h' := (Limits.Types.isPullback_iff _ _ _ _).1
      (h.map ((CategoryTheory.evaluation _ _).obj n))
    refine small_of_injective (β := {x : X.obj n // p.app n x = g.app n y})
      (f := fun x ↦ ⟨f.app n x.val, ?_⟩) fun a b hab ↦ Subtype.ext (h'.2.1 _ _ ⟨?_, ?_⟩)
    · exact congr($(h.w).app n x.val).trans congr(g.app n $(x.property))
    · exact congrArg Subtype.val hab
    · exact a.property.trans b.property.symm

end

end SSet
