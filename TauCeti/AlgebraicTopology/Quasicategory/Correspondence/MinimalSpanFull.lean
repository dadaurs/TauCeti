/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.FullContraction
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete

/-!
# Restricting a weak equivalence to a full space of diagrams

For a vertex-surjective weak equivalence of Kan complexes we can prescribe
the values of a homotopy inverse on vertices by choosing a section there.
This allows restriction to full simplicial subsets even if the predicate
on the target is not known to be invariant under equivalence.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
  [IsWeakHomotopyEquivalence f]

/-- A chosen section on vertices extends to a homotopy inverse of a weak
equivalence of Kan complexes. -/
theorem exists_homotopy_inverse_of_section (s : Y _⦋0⦌ → X _⦋0⦌)
    (hs : ∀ y, f.app _ (s y) = y) :
    ∃ g : Y ⟶ X, (∀ y : Y _⦋0⦌, g.app _ y = s y) ∧
      Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) := by
  let j := (constHomEquiv (Y _⦋0⦌) (X := Y)).symm id
  let t := (constHomEquiv (Y _⦋0⦌) (X := X)).symm s
  have hj (y : Y _⦋0⦌) : j.app (op ⦋0⦌) y = y := constHomEquiv_symm_app_zero _ (X := Y) id y
  have ht₀ (y : Y _⦋0⦌) : t.app (op ⦋0⦌) y = s y := constHomEquiv_symm_app_zero _ (X := X) s y
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    have h := congrArg (fun z ↦ Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op z) e
    dsimp only at h
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
    change j.app (op ⦋0⦌) x = j.app (op ⦋0⦌) y at h
    exact (hj x).symm.trans (h.trans (hj y))
  have ht : t ≫ f = j := by
    apply (constHomEquiv _).injective
    funext y
    rw [constHomEquiv_apply, constHomEquiv_apply]
    change f.app _ (t.app (op ⦋0⦌) y) = j.app (op ⦋0⦌) y
    rw [ht₀, hs, hj]
  obtain ⟨g, ⟨H⟩, ⟨T⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1
    inferInstance
  have h := H.precomp t
  rw [← Category.assoc, ht, Category.comp_id] at h
  let e := (ihomEdgeEquiv _ _).symm h
  obtain ⟨g', e', _, hg'⟩ := exists_comp_eq_of_isEquivalence j g e e.isEquivalence_of_kanComplex
  obtain ⟨h'⟩ := (ihomEdgeEquiv _ _ e').nonempty_symm
  refine ⟨g', ?_, (h'.precomp f).nonempty_trans H, (h'.postcomp f).nonempty_trans T⟩
  intro y
  have hy := congrArg (fun u ↦ u.app (op ⦋0⦌) y) hg'
  change g'.app _ (j.app (op ⦋0⦌) y) = t.app (op ⦋0⦌) y at hy
  rw [hj, ht₀] at hy
  exact hy

/-- A weak equivalence surjective on vertices restricts to a weak equivalence
on the full preimage of any full simplicial subset. -/
theorem fullEnhancedSubcategory.isWeakHomotopyEquivalence_map
    (hf : Function.Surjective fun x : X _⦋0⦌ ↦ f.app _ x)
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop} (h : ∀ x, P x ↔ Q (f.app _ x)) :
    IsWeakHomotopyEquivalence
      (fullEnhancedSubcategory.map (P := P) (Q := Q) f fun x ↦ (h x).mp) := by
  choose s hs using hf
  change ∀ y, f.app _ (s y) = y at hs
  obtain ⟨g, hg, ⟨H⟩, ⟨T⟩⟩ := exists_homotopy_inverse_of_section f s hs
  have h' : ∀ y, Q y → P (g.app _ y) := by
    intro y
    rw [h, hg, hs]
    exact id
  apply IsWeakHomotopyEquivalence.of_homotopy _ (g := fullEnhancedSubcategory.map g h')
  · refine (fullEnhancedSubcategory.existsUnique_homotopy ?_).exists.choose
    rw [Category.assoc, fullEnhancedSubcategory.map_ι, ← Category.assoc,
      fullEnhancedSubcategory.map_ι, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using H.precomp (X.fullEnhancedSubcategory P).ι
  · refine (fullEnhancedSubcategory.existsUnique_homotopy ?_).exists.choose
    rw [Category.assoc, fullEnhancedSubcategory.map_ι, ← Category.assoc,
      fullEnhancedSubcategory.map_ι, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using T.precomp (Y.fullEnhancedSubcategory Q).ι

end SSet
