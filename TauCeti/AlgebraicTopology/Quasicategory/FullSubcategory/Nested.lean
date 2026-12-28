/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Categorical equivalences between smaller full subcategories

Let `P' ⟹ P` be predicates on the vertices of a quasicategory `X`. The full subcategory of `X` on
`P'` is a full subcategory of the full subcategory of `X` on `P`. It follows that a categorical
equivalence between full subcategories restricts to a categorical equivalence between smaller full
subcategories, if the smaller predicates match and are invariant under equivalences.

## Main definitions

* `SSet.fullEnhancedSubcategory.nestedIso`: the identification of the iterated full subcategory.

## Main results

* `SSet.QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_of_le`: the target is a full
  subcategory.
* `SSet.QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_of_le_of_le`: source and target are
  full subcategories.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.11.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {X Y U : SSet.{u}}

namespace fullEnhancedSubcategory

variable {P P' : X _⦋0⦌ → Prop} (h : ∀ x, P' x → P x)

/-- A full subcategory of a full subcategory is a full subcategory. -/
noncomputable def nestedIso :
    ((X.fullEnhancedSubcategory P : SSet).fullEnhancedSubcategory fun x ↦ P' x.val : SSet) ≅
      X.fullEnhancedSubcategory P' where
  hom := map (Subcomplex.ι _) fun _ hx ↦ hx
  inv := Subcomplex.lift (Subcomplex.lift (Subcomplex.ι _)
      ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
        h _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)))
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact map_ι _ _
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.id_comp]
    refine (congrArg (_ ≫ ·) (map_ι _ _)).trans ?_
    rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

@[reassoc (attr := simp)]
lemma nestedIso_hom_ι : (nestedIso h).hom ≫ (X.fullEnhancedSubcategory P').ι =
    Subcomplex.ι _ ≫ (X.fullEnhancedSubcategory P).ι :=
  map_ι _ _

end fullEnhancedSubcategory

namespace QCat.IsCategoricalEquivalence

open fullEnhancedSubcategory

variable [Quasicategory X] [Quasicategory Y] [Quasicategory U] {P P' : X _⦋0⦌ → Prop}
  {Q Q' : Y _⦋0⦌ → Prop}

/-- Let `f` be a categorical equivalence from `U` to the full subcategory `S` of `Y` on `Q`, and let
`Q' ⟹ Q` be a smaller predicate which is invariant under equivalences. Then `f` restricts to a
categorical equivalence from the full subcategory of `U` on the preimage of `Q'` to the full
subcategory of `Y` on `Q'`. -/
theorem fullEnhancedSubcategory_of_le {S : Y.Subcomplex} [Quasicategory (S : SSet)]
    (hS : S = Y.fullEnhancedSubcategory Q) (hQ : ∀ y, Q' y → Q y)
    (hQ' : ∀ ⦃y₀ y₁ : Y _⦋0⦌⦄ (e : Edge y₀ y₁), e.IsEquivalence → Q' y₀ → Q' y₁)
    {f : U ⟶ S} (hf : IsCategoricalEquivalence (X := ⟨U, inferInstance⟩)
      (Y := ⟨S, inferInstance⟩) (ObjectProperty.homMk f))
    {R : U _⦋0⦌ → Prop} (hR : ∀ x, R x ↔ Q' (f.app _ x).val)
    {g : (U.fullEnhancedSubcategory R : SSet) ⟶ Y.fullEnhancedSubcategory Q'}
    (hg : g ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ f ≫ Subcomplex.ι _) :
    IsCategoricalEquivalence (X := ⟨U.fullEnhancedSubcategory R, inferInstance⟩)
      (Y := ⟨Y.fullEnhancedSubcategory Q', inferInstance⟩) (ObjectProperty.homMk g) := by
  subst hS
  obtain rfl : R = fun x ↦ Q' (f.app _ x).val := funext fun x ↦ propext (hR x)
  have h₁ := hf.fullEnhancedSubcategory_map (fun y ↦ Q' y.val)
    fun _ _ e he ↦ hQ' (e.map (Subcomplex.ι _)) (he.map _)
  refine (iff_of_comm_iso (X' := ⟨_, inferInstance⟩) (Y' := ⟨_, inferInstance⟩) (Iso.refl _)
    (nestedIso hQ) ?_).1 h₁
  change fullEnhancedSubcategory.map f _ ≫ (nestedIso hQ).hom = 𝟙 _ ≫ g
  rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, hg, Category.assoc, nestedIso_hom_ι,
    map_ι_assoc]

/-- Let `f` be a categorical equivalence from the full subcategory of `X` on `P` to the full
subcategory of `Y` on `Q`. Let `P' ⟹ P` and `Q' ⟹ Q` be smaller predicates which match under `f`,
and suppose that `Q'` is invariant under equivalences. Then the restriction of `f` to the full
subcategories on `P'` and `Q'` is a categorical equivalence. -/
theorem fullEnhancedSubcategory_of_le_of_le (hP : ∀ x, P' x → P x) (hQ : ∀ y, Q' y → Q y)
    (hQ' : ∀ ⦃y₀ y₁ : Y _⦋0⦌⦄ (e : Edge y₀ y₁), e.IsEquivalence → Q' y₀ → Q' y₁)
    {k : X ⟶ Y} {f : (X.fullEnhancedSubcategory P : SSet) ⟶ Y.fullEnhancedSubcategory Q}
    (hfk : f ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ k)
    (hf : IsCategoricalEquivalence (X := ⟨X.fullEnhancedSubcategory P, inferInstance⟩)
      (Y := ⟨Y.fullEnhancedSubcategory Q, inferInstance⟩) (ObjectProperty.homMk f))
    (hPQ : ∀ x, P x → (P' x ↔ Q' (k.app _ x)))
    {g : (X.fullEnhancedSubcategory P' : SSet) ⟶ Y.fullEnhancedSubcategory Q'}
    (hg : g ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ k) :
    IsCategoricalEquivalence (X := ⟨X.fullEnhancedSubcategory P', inferInstance⟩)
      (Y := ⟨Y.fullEnhancedSubcategory Q', inferInstance⟩) (ObjectProperty.homMk g) := by
  have h (x : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌) : P' x.val ↔ Q' (f.app _ x).val := by
    have h : (f.app _ x).val = k.app _ x.val := congr($(hfk).app _ x)
    rw [h]
    exact hPQ _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
  have h' := fullEnhancedSubcategory_of_le rfl hQ hQ' hf h (g := (nestedIso hP).hom ≫ g)
    (by rw [Category.assoc, hg, hfk, nestedIso_hom_ι_assoc])
  let A : QCat.{u} := ⟨X.fullEnhancedSubcategory P', inferInstance⟩
  let A' : QCat.{u} := ⟨(X.fullEnhancedSubcategory P : SSet).fullEnhancedSubcategory
    fun x ↦ P' x.val, inferInstance⟩
  let B : QCat.{u} := ⟨Y.fullEnhancedSubcategory Q', inferInstance⟩
  exact (iff_of_comm_iso (X := A') (X' := A) (Y' := B) (f' := ObjectProperty.homMk g)
    (nestedIso hP) (Iso.refl _) (Category.comp_id _)).1 h'

end QCat.IsCategoricalEquivalence

end SSet
