/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.RetractClosure
import TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion

/-!
# Categories with small colimits as compact objects

Let `A` be an essentially small idempotent complete quasicategory with `κ`-small colimits. We show
that `A` is the quasicategory of `κ`-compact objects of a `κ`-presentable quasicategory, as soon as
there is a fully faithful functor `j` from `A` to some `κ`-presentable quasicategory `C` whose
values are `κ`-compact and generate `C` under small colimits
(`SSet.exists_isCategoricalEquivalence_compactPart`). The functor `j` need not preserve colimits.
The basic example for `C` is the quasicategory of presheaves of spaces on `A`.

The `κ`-presentable quasicategory is the accessible localization of `C` which is constructed in
`TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion`.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.1.1 and Proposition 5.5.7.10.
-/

public section

open CategoryTheory Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

variable {κ : Cardinal.{w}}

/-- **Realization by compact objects.** Let `A` be an essentially small idempotent complete
quasicategory with `κ`-small colimits, and let `j : A ⟶ C` be a fully faithful functor to a
`κ`-presentable quasicategory whose values are `κ`-compact and generate `C` under small colimits.
Then `A` is equivalent to the quasicategory of `κ`-compact objects of a `κ`-presentable
quasicategory. -/
theorem exists_isCategoricalEquivalence_compactPart {A C : QCat.{max w u}}
    (hA : IsRexObject κ A) (hC : cardinalPresentableObjects.{w, u} κ C) (j : A ⟶ C)
    (hj : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j.hom))
    (hc : ∀ a, IsCardinalCompact (j.hom.app _ a) κ)
    (hgen : ∀ x : C.obj _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      ∃ p : K ⟶ C.obj, (∀ k, ∃ a, j.hom.app _ a = p.app _ k) ∧ ∃ c, coslice.IsColimit p c ∧
        Nonempty (mk x ≅ mk ((coslice.π p).app _ c))) :
    ∃ D : QCat.{max w u}, cardinalPresentableObjects.{w, u} κ D ∧
      ∃ f : A ⟶ compactPart D κ, IsCategoricalEquivalence f := by
  obtain ⟨_, _⟩ := hC
  let P (x : C.obj _⦋0⦌) : Prop := ∃ a, j.hom.app _ a = x
  have hP (x) (hx : P x) : IsCardinalCompact x κ := by
    obtain ⟨a, rfl⟩ := hx
    exact hc a
  -- The full subcategory on the image of `j` is equivalent to `A`.
  let S : QCat.{max w u} := ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩
  let g : A ⟶ S := ObjectProperty.homMk (Subcomplex.lift j.hom
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩))
  have hgS : g.hom ≫ (C.obj.fullEnhancedSubcategory P).ι = j.hom := Subcomplex.lift_ι _ _
  have hg : IsCategoricalEquivalence g := by
    refine (isCategoricalEquivalence_iff g).2 ⟨fun a b ↦ ?_, fun y ↦ ?_⟩
    · sorry
    · obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property
      sorry
  sorry

end SSet
