/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Product
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Exchange

/-!
# Functors of two variables that preserve `κ`-small colimits in each variable

Let `B` be a quasicategory with `κ`-small colimits. The isomorphism
`Fun(A ⊗ T, B) ≅ Fun(T, Fun(A, B))` restricts to an isomorphism between the functors
`A ⊗ T ⟶ B` that preserve `κ`-small colimits in each variable and
`rexFunctors κ T (rexFunctors κ A B)`.

## Main definitions

* `SSet.rexFunctors.curryIso`: the isomorphism.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.rexFunctors

open ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}} {κ : Cardinal.{w}} (hK : IsCardinalShapeFamily κ K)
  {A T B : SSet.{u}}

private lemma comp_eq_id {X Y E F : SSet.{u}} {i : X ⟶ E} [Mono i] {j : Y ⟶ F} {e : E ⟶ F}
    {e' : F ⟶ E} (he : e ≫ e' = 𝟙 E) {f : X ⟶ Y} {g : Y ⟶ X} (hf : f ≫ j = i ≫ e)
    (hg : g ≫ i = j ≫ e') : f ≫ g = 𝟙 X := by
  rw [← cancel_mono i, Category.assoc, hg, reassoc_of% hf, he, Category.comp_id, Category.id_comp]

variable [A.Quasicategory] [A.HasCardinalSmallColimits κ] [T.Quasicategory]
  [T.HasCardinalSmallColimits κ] [B.Quasicategory]

include hK in
/-- A map of two variables preserves `κ`-small colimits in each variable if and only if the curried
map does so and takes values in the functors that preserve `κ`-small colimits. -/
lemma isContinuous_prod_iff_curry (g : A ⊗ T ⟶ B) :
    ((ofSSet K A).prod (ofSSet K T)).IsContinuous g ↔
      (∀ t, PreservesCardinalSmallColimits (ihomObj₀Equiv A B ((curry g).app _ t)) κ) ∧
        ∀ a, PreservesCardinalSmallColimits (curry g ≫ evalAt a B) κ := by
  have h₁ (t : T _⦋0⦌) : lift (𝟙 A) (const t) ≫ g = ihomObj₀Equiv A B ((curry g).app _ t) := by
    rw [ihomObj₀Equiv_app, uncurry_curry]
  have h₂ (a : A _⦋0⦌) : lift (const a) (𝟙 T) ≫ g = curry g ≫ evalAt a B := (curry_evalAt _ _).symm
  exact (isContinuous_prod_iff _).trans (and_congr
    (forall_congr' fun t ↦ (hK.preservesColimitsOfShapes_iff (X := A) _).trans
      (iff_of_eq (congrArg (PreservesCardinalSmallColimits · κ) (h₁ t))))
    (forall_congr' fun a ↦ (hK.preservesColimitsOfShapes_iff (X := T) _).trans
      (iff_of_eq (congrArg (PreservesCardinalSmallColimits · κ) (h₂ a)))))

variable [B.HasCardinalSmallColimits κ]

variable (A T B) in
include hK in
private lemma exists_curry : ∃ G : (((ofSSet K A).prod (ofSSet K T)).functors B : SSet) ⟶
    rexFunctors κ T (rexFunctors κ A B),
      G ≫ toIhom κ T A B = Subcomplex.ι _ ≫ (ihomCurryIso A T B).hom := by
  have h (v) := (isContinuous_prod_iff_curry hK _).1 (isContinuous_functors
    (X := (ofSSet K A).prod (ofSSet K T)) (D := B) v)
  refine exists_comp_toIhom_eq _ (fun v t ↦ ?_) fun v a ↦ ?_
  · refine (congrArg (fun q : T ⟶ (ihom A).obj B ↦ PreservesCardinalSmallColimits
      (ihomObj₀Equiv A B (q.app _ t)) κ) ?_).mpr ((h v).1 t)
    exact ihomObj₀Equiv_ihomCurry_app A v.val
  · refine (congrArg (fun q : T ⟶ (ihom A).obj B ↦
      PreservesCardinalSmallColimits (q ≫ evalAt a B) κ) ?_).mpr ((h v).2 a)
    exact ihomObj₀Equiv_ihomCurry_app A v.val

variable (A T B) in
include hK in
private lemma exists_uncurry : ∃ G : (rexFunctors κ T (rexFunctors κ A B) : SSet) ⟶
    ((ofSSet K A).prod (ofSSet K T)).functors B,
      G ≫ Subcomplex.ι _ = toIhom κ T A B ≫ (ihomCurryIso A T B).inv := by
  refine ⟨Subcomplex.lift _ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  have := preserves v
  have h : curry (ihomObj₀Equiv (A ⊗ T) B ((toIhom κ T A B ≫ (ihomCurryIso A T B).inv).app _ v)) =
      ihomObj₀Equiv T _ v.val ≫ (rexFunctors κ A B).ι := by
    rw [← ihomObj₀Equiv_toIhom_app, ← ihomObj₀Equiv_ihomCurry_app, ← ihomCurryIso_hom,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  refine (isContinuous_prod_iff_curry hK _).2 ⟨fun t ↦ ?_, fun a ↦ ?_⟩
  · exact (congrArg (fun q : T ⟶ (ihom A).obj B ↦ PreservesCardinalSmallColimits
      (ihomObj₀Equiv A B (q.app _ t)) κ) h).mpr (preservesCardinalSmallColimits_app _ t)
  · refine (congrArg (fun q : T ⟶ (ihom A).obj B ↦ PreservesCardinalSmallColimits
      (q ≫ evalAt a B) κ) h).mpr ?_
    rw [Category.assoc]
    exact preservesCardinalSmallColimits_comp_evalAt _ a

variable (A T B) in
/-- **Currying.** The functors `A ⊗ T ⟶ B` that preserve `κ`-small colimits in each variable are the
functors `T ⟶ rexFunctors κ A B` that preserve `κ`-small colimits. -/
noncomputable def curryIso : (((ofSSet K A).prod (ofSSet K T)).functors B : SSet) ≅
    rexFunctors κ T (rexFunctors κ A B) where
  hom := (exists_curry hK A T B).choose
  inv := (exists_uncurry hK A T B).choose
  hom_inv_id := comp_eq_id (i := (((ofSSet K A).prod (ofSSet K T)).functors B).ι)
    (ihomCurryIso A T B).hom_inv_id
    (exists_curry hK A T B).choose_spec (exists_uncurry hK A T B).choose_spec
  inv_hom_id := comp_eq_id (ihomCurryIso A T B).inv_hom_id (exists_uncurry hK A T B).choose_spec
    (exists_curry hK A T B).choose_spec

@[reassoc]
lemma curryIso_hom_toIhom : (curryIso hK A T B).hom ≫ toIhom κ T A B =
    Subcomplex.ι _ ≫ ihomCurry A T B :=
  (exists_curry hK A T B).choose_spec

end SSet.rexFunctors

end
