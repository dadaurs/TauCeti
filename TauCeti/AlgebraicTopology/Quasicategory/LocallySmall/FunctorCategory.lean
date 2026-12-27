/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Exchange
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Object
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosure
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Functors from a small quasicategory form a locally small quasicategory

Let `A` be a small quasicategory and `D` a locally small quasicategory. Two functors `A ⟶ D` take
values in the full subcategory of `D` on a small set of objects, which is essentially small. Hence
the maps between them form a small space, and `Fun(A, D)` is locally small.

## Main results

* `SSet.isIso_rightMappingSpace_map_ihom_map_ι`: postcomposition with the inclusion of a
  full subcategory induces isomorphisms of mapping spaces.
* `SSet.isLocallySmall_ihom`: `Fun(A, D)` is locally small.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

/-- Postcomposition with the inclusion of a full subcategory `D₀` of `D` induces
isomorphisms of mapping spaces: it is the inclusion of the full subcategory of `Fun(A, D)` on the
functors with values in `D₀`. -/
theorem isIso_rightMappingSpace_map_ihom_map_ι (A : SSet.{u}) {D : SSet.{u}}
    (P : D _⦋0⦌ → Prop) (x y : ((ihom A).obj (D.fullEnhancedSubcategory P : SSet)) _⦋0⦌) :
    IsIso (rightMappingSpace.map x y ((ihom A).map (D.fullEnhancedSubcategory P).ι)) := by
  let ι := (ihom A).map (D.fullEnhancedSubcategory P).ι
  let S := ((ihom A).obj D).fullEnhancedSubcategory fun F ↦ ∀ a, P ((ihomObj₀Equiv A D F).app _ a)
  have : Mono ι := by
    have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction A)
    infer_instance
  let φ : (ihom A).obj (D.fullEnhancedSubcategory P : SSet) ⟶ S := Subcomplex.lift ι
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k a ↦ by
      simp only [ι, ihomObj₀Equiv_ihom_map_app]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (Subtype.property _))
  have hφ : φ ≫ S.ι = ι := Subcomplex.lift_ι _ _
  obtain ⟨G, hG⟩ := exists_comp_ihom_map_fullEnhancedSubcategory_ι_eq S.ι fun k ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 k.property
  have hG' : G ≫ φ = 𝟙 _ := by rw [← cancel_mono S.ι, Category.assoc, hφ, hG, Category.id_comp]
  have : IsIso φ := ⟨G, by
    rw [← cancel_mono ι, Category.assoc, hG, hφ, Category.id_comp], hG'⟩
  have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι
    (fun F ↦ ∀ a, P ((ihomObj₀Equiv A D F).app _ a)) (φ.app _ x) (φ.app _ y)
  change IsIso (rightMappingSpace.map x y ι)
  rw [← hφ, rightMappingSpace.map_comp]
  infer_instance

/-- Functors from a small quasicategory to a locally small quasicategory form a locally small
quasicategory. -/
theorem isLocallySmall_ihom (A D : SSet.{max w u}) [Quasicategory A] [Quasicategory D]
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] [IsLocallySmall.{w} D] :
    IsLocallySmall.{w} ((ihom A).obj D) where
  hasSmallSpaceModel x y := by
    have := small_obj_of_small_sigma.{w} A 0
    let S : Set (D _⦋0⦌) := Set.range ((ihomObj₀Equiv A D x).app _) ∪
      Set.range ((ihomObj₀Equiv A D y).app _)
    have := isLocallySmall_fullEnhancedSubcategory.{w} D (· ∈ S)
    have := essentiallySmall_homotopyCategory_fullEnhancedSubcategory.{w, u} S
    obtain ⟨_, _⟩ := isLocallySmall_and_essentiallySmall_of_small.{w, u} A
    have := isLocallySmall_ihom_of_essentiallySmall.{w, u} A (D.fullEnhancedSubcategory (· ∈ S))
    have hS (z : ((ihom A).obj D) _⦋0⦌) (hz : ∀ a, (ihomObj₀Equiv A D z).app _ a ∈ S) :
        ∃ z', ((ihom A).map (D.fullEnhancedSubcategory (· ∈ S)).ι).app _ z' = z := by
      obtain ⟨G, hG⟩ := exists_comp_ihom_map_fullEnhancedSubcategory_ι_eq
        (P := (· ∈ S)) (const z : Δ[0] ⟶ _) fun k a ↦ by simpa [SSet.const] using hz a
      refine ⟨G.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      rw [← NatTrans.comp_app_apply, hG]
      simp [SSet.const]
    obtain ⟨x', hx⟩ := hS x fun a ↦ .inl ⟨a, rfl⟩
    obtain ⟨y', hy⟩ := hS y fun a ↦ .inr ⟨a, rfl⟩
    have := isIso_rightMappingSpace_map_ihom_map_ι A (· ∈ S) x' y'
    rw [← hx, ← hy]
    exact (TauCeti.hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.map x' y'
      ((ihom A).map (D.fullEnhancedSubcategory (· ∈ S)).ι))).1
        (IsLocallySmall.hasSmallSpaceModel _ _)

end SSet

end
