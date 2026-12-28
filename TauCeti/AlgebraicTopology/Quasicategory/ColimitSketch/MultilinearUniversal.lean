/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearOver
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.RestrictionEquivalence

/-!
# Multilinear functors over a family of universal functors

Let `X` be a simplicial set with distinguished cocones, and let `m : X ⟶ A` be a map to a
quasicategory such that restriction along `m ^ I` is an equivalence from the functors `A ^ I ⟶ D`
that preserve colimits in each variable to the functors `X ^ I ⟶ D` that are continuous in each
variable. Let `p : T ⟶ X ^ I` be a map such that restriction of functors to `D` along `p` is fully
faithful. We show that the functors `T ⟶ D` which are multilinear over the family
`T ⟶ X ^ I ⟶ A ^ I` are the composites of `p` with functors that are continuous in each variable,
and that they are equivalent to the multilinear functors `A ^ I ⟶ D`.

## Main results

* `SSet.ColimitSketch.IsRestrictionEquivalence.isMultilinearOver`
* `SSet.ColimitSketch.IsRestrictionEquivalence.isWeakHomotopyEquivalence_toMultilinearOver`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch.IsRestrictionEquivalence

open HomotopyCategory

section

variable {ι : Type w'} {K : ι → SSet.{u}} {X Y : ColimitSketch K} {D : SSet.{u}} [D.Quasicategory]
  {k : X.carrier ⟶ Y.carrier}

/-- Continuous functors extend along a restriction equivalence. -/
lemma exists_equivalentFunctors (h : IsRestrictionEquivalence X Y k D) {F : X.carrier ⟶ D}
    (hF : X.IsContinuous F) : ∃ G : Y.carrier ⟶ D, Y.IsContinuous G ∧
      EquivalentFunctors (k ≫ G) F := by
  obtain ⟨hk, hk'⟩ := h
  obtain ⟨-, hs⟩ := (QCat.isCategoricalEquivalence_iff _).1 hk'
  let F' : (X.functors D : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ _).symm F, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2
      ((congrArg _ (Equiv.apply_symm_apply _ _)).mpr hF)⟩
  obtain ⟨G, e, he⟩ := hs F'
  refine ⟨ihomObj₀Equiv _ _ G.val, isContinuous_functors G, ?_⟩
  have h₂ : (X.functors D).ι.app _ ((restrictFunctors k hk).app _ G) = (ihomObj₀Equiv _ _).symm
      (k ≫ ihomObj₀Equiv _ _ G.val) :=
    (congrArg (fun f ↦ f.app _ G) (restrictFunctors_ι k hk)).trans
      ((Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_pre_app k G.val))
  have h₁ : Nonempty (HomotopyCategory.mk ((X.functors D).ι.app _
      ((restrictFunctors k hk).app _ G)) ≅
      HomotopyCategory.mk ((X.functors D).ι.app _ F')) := nonempty_iso_mk_iff.2 ⟨_, he.map _⟩
  rw [h₂] at h₁
  exact h₁

/-- Restriction along a restriction equivalence is fully faithful on continuous functors. -/
lemma isWeakHomotopyEquivalence_map_pre (h : IsRestrictionEquivalence X Y k D)
    {x y : ((ihom Y.carrier).obj D) _⦋0⦌} (hx : Y.IsContinuous (ihomObj₀Equiv _ _ x))
    (hy : Y.IsContinuous (ihomObj₀Equiv _ _ y)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((pre k).app D)) := by
  obtain ⟨hk, hk'⟩ := h
  let x' : (Y.functors D : SSet) _⦋0⦌ := ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hx⟩
  let y' : (Y.functors D : SSet) _⦋0⦌ := ⟨y, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hy⟩
  have h₃ : IsWeakHomotopyEquivalence (rightMappingSpace.map x' y' (restrictFunctors k hk)) :=
    hk'.isWeakHomotopyEquivalence_rightMappingSpace_map x' y'
  have h₄ : restrictFunctors k hk ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre k).app D :=
    restrictFunctors_ι _ _
  have h₅ := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι (fun F ↦
    X.IsContinuous (ihomObj₀Equiv _ D F))
      ((restrictFunctors k hk).app _ x') ((restrictFunctors k hk).app _ y')
  have h₆ := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι (fun F ↦
    Y.IsContinuous (ihomObj₀Equiv _ D F)) x' y'
  have h₇ : IsWeakHomotopyEquivalence (rightMappingSpace.map x' y'
      (restrictFunctors k hk ≫ Subcomplex.ι _)) := by
    rw [rightMappingSpace.map_comp]
    exact .comp _ _
  rw [h₄, rightMappingSpace.map_comp] at h₇
  have h₈ : IsWeakHomotopyEquivalence (rightMappingSpace.map x' y' (Subcomplex.ι _) ≫
      rightMappingSpace.map x y ((pre k).app D)) := h₇
  exact .of_precomp (rightMappingSpace.map x' y' (Subcomplex.ι _)) _

end

variable {I : Type} {ι : Type w'} {K : ι → SSet.{u}} {X : ColimitSketch K} {A D T : SSet.{u}}
  [D.Quasicategory] {m : X.carrier ⟶ A}
  (h : IsRestrictionEquivalence (.pi fun _ : I ↦ X) (.pi fun _ ↦ .ofSSet K A)
    (piObj.map fun _ : I ↦ m) D)
include h

/-- Continuous functors on `X ^ I` give functors that are multilinear over the family given by
`X ⟶ A`. -/
theorem isMultilinearOver (p : T ⟶ piObj fun _ : I ↦ X.carrier)
    {F : (piObj fun _ : I ↦ X.carrier) ⟶ D} (hF : (ColimitSketch.pi fun _ : I ↦ X).IsContinuous F) :
    IsMultilinearOver K (fun i ↦ (p ≫ piObj.proj _ i) ≫ m) (p ≫ F) := by
  obtain ⟨G, hG, hG'⟩ := h.exists_equivalentFunctors hF
  exact ⟨G, hG, (hG'.comp_left p).symm⟩

/-- **Multilinear functors over a family of universal functors.** -/
theorem isWeakHomotopyEquivalence_toMultilinearOver (p : T ⟶ piObj fun _ : I ↦ X.carrier)
    (hp : ∀ x y, IsWeakHomotopyEquivalence (rightMappingSpace.map x y ((pre p).app D))) :
    IsWeakHomotopyEquivalence
      (toMultilinearOver K D fun i ↦ (p ≫ piObj.proj _ i) ≫ m) := by
  refine SSet.isWeakHomotopyEquivalence_toMultilinearOver
    fun (x y : ((ihom (piObj fun _ : I ↦ A)).obj D) _⦋0⦌) hx hy ↦ ?_
  have h₀ : piObj.lift (fun i ↦ (p ≫ piObj.proj _ i) ≫ m) = p ≫ piObj.map fun _ : I ↦ m :=
    piObj.hom_ext fun i ↦ rfl
  have h₁ : (pre (piObj.lift fun i ↦ (p ≫ piObj.proj _ i) ≫ m)).app D =
      (pre (piObj.map fun _ : I ↦ m)).app D ≫ (pre p).app D := by
    rw [h₀, pre_map]
    rfl
  have h₂ : IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y ((pre (piObj.map fun _ : I ↦ m)).app D)) :=
    h.isWeakHomotopyEquivalence_map_pre hx hy
  have h₃ := hp (((pre (piObj.map fun _ : I ↦ m)).app D).app _ x)
    (((pre (piObj.map fun _ : I ↦ m)).app D).app _ y)
  have key : IsWeakHomotopyEquivalence (rightMappingSpace.map x y
      ((pre (piObj.lift fun i ↦ (p ≫ piObj.proj _ i) ≫ m)).app D)) := by
    rw [h₁, rightMappingSpace.map_comp]
    exact .comp _ _
  exact key

end SSet.ColimitSketch.IsRestrictionEquivalence

end
