/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ContravariantMapImage
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn

/-!
# Unions of connected components in mapping spaces

Components of two-sided mapping spaces are morphisms of the homotopy
category. Hence a full subspace specified by a condition on these
morphisms is a union of components. Its inclusion lifts against every
map surjective on components, in particular every horn inclusion.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra

namespace SSet

open HomotopyCategory modelCategoryQuillen

variable {A B X Y : SSet.{u}}

/-- An inclusion of a union of connected components lifts against every
map surjective on components. -/
lemma hasLiftingProperty_of_full_range (p : X ⟶ Y) [Mono p] (P : Y _⦋0⦌ → Prop)
    (hr : Subcomplex.range p = Y.fullEnhancedSubcategory P)
    (hP : ∀ x y, π₀.mk x = π₀.mk y → P x → P y)
    (i : A ⟶ B) (hi : Function.Surjective (mapπ₀ i)) :
    HasLiftingProperty i p where
  sq_hasLift {a b} sq := by
    have hb : Subcomplex.range b ≤ Subcomplex.range p := by
      rw [hr, range_le_fullEnhancedSubcategory_iff]
      intro y
      obtain ⟨c, hc⟩ := hi (π₀.mk y)
      obtain ⟨x, rfl⟩ := π₀.mk_surjective c
      have h : π₀.mk (p.app _ (a.app _ x)) = π₀.mk (b.app _ y) := by
        rw [← NatTrans.comp_app_apply, sq.w, NatTrans.comp_app_apply, ← mapπ₀_mk,
          ← mapπ₀_mk, hc, mapπ₀_mk]
      exact hP _ _ h ((range_le_fullEnhancedSubcategory_iff P p).mp hr.le (a.app _ x))
    obtain ⟨l, hl⟩ := (Subcomplex.exists_comp_eq_iff_range_le b p).mpr hb
    exact ⟨⟨{ l := l
              fac_left := by rw [← cancel_mono p, Category.assoc, hl, sq.w]
              fac_right := hl }⟩⟩

/-- An inclusion of a union of connected components is a Kan fibration. -/
lemma fibration_of_full_range (p : X ⟶ Y) [Mono p] (P : Y _⦋0⦌ → Prop)
    (hr : Subcomplex.range p = Y.fullEnhancedSubcategory P)
    (hP : ∀ x y, π₀.mk x = π₀.mk y → P x → P y) :
    Fibration p := by
  rw [modelCategoryQuillen.fibration_iff, rlp_J_iff]
  intro n j
  exact hasLiftingProperty_of_full_range p P hr hP _ fun _ ↦
    ⟨π₀.mk (horn.vertex n j), Subsingleton.elim _ _⟩

namespace mappingSpace

variable [Quasicategory X] (x y : X _⦋0⦌)

/-- Components of the two-sided mapping space compute homotopy classes of arrows. -/
noncomputable def π₀Equiv :
    π₀ (X.mappingSpace x y : SSet) ≃ (mk x ⟶ mk y) :=
  (Equiv.ofBijective (mapπ₀ (rightMappingSpace.toMappingSpace x y))
    (rightMappingSpace.bijective_mapπ₀_toMappingSpace x y)).symm.trans
      (rightMappingSpace.π₀Equiv x y)

@[simp]
lemma π₀Equiv_mk (s : (X.mappingSpace x y : SSet) _⦋0⦌) :
    π₀Equiv x y (π₀.mk s) = homMk (obj₀Equiv s) := by
  obtain ⟨t, rfl⟩ := rightMappingSpace.bijective_toMappingSpace_app_zero.2 s
  rw [π₀Equiv, Equiv.trans_apply, ← mapπ₀_mk, rightMappingSpace.obj₀Equiv_toMappingSpace_app]
  rw [← rightMappingSpace.π₀Equiv_mk]
  exact congrArg (rightMappingSpace.π₀Equiv x y) ((Equiv.ofBijective _
    (rightMappingSpace.bijective_mapπ₀_toMappingSpace x y)).symm_apply_apply (π₀.mk t))

@[simp]
lemma π₀Equiv_mapπ₀_map [Quasicategory Y] (f : X ⟶ Y) (c : π₀ (X.mappingSpace x y : SSet)) :
    π₀Equiv (f.app _ x) (f.app _ y) (mapπ₀ (map x y f) c) =
      (mapHomotopyCategory f).map (π₀Equiv x y c) := by
  induction c with | mk s => simp

/-- Any monomorphism presenting the full mapping subspace on a homotopy-closed
class of arrows is a Kan fibration. -/
lemma fibration_of_range_eq_onEdges (W : Set (X _⦋1⦌))
    (h : ∀ f g : X.Edge x y, homMk f = homMk g → f.edge ∈ W → g.edge ∈ W)
    (p : A ⟶ X.mappingSpace x y) [Mono p] (hr : Subcomplex.range p = onEdges x y W) :
    Fibration p := by
  refine fibration_of_full_range _ _ hr ?_
  intro a b e
  have eq := congrArg (π₀Equiv x y) e
  rw [π₀Equiv_mk, π₀Equiv_mk] at eq
  exact h _ _ eq

/-- The full mapping subspace on a class of arrows closed under homotopy
is a union of components. -/
lemma fibration_onEdges_ι (W : Set (X _⦋1⦌))
    (h : ∀ f g : X.Edge x y, homMk f = homMk g → f.edge ∈ W → g.edge ∈ W) :
    Fibration (onEdges x y W).ι :=
  fibration_of_range_eq_onEdges x y W h _ (Subfunctor.range_ι _)

end mappingSpace

end SSet
