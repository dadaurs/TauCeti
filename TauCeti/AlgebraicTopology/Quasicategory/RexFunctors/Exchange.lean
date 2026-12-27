/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Exchange

/-!
# The exchange law for functors that preserve `κ`-small colimits

Let `C` be a quasicategory with `κ`-small colimits. A functor `A ⟶ rexFunctors κ B C` that preserves
`κ`-small colimits is a functor of two variables `A ⊗ B ⟶ C` that preserves `κ`-small colimits in
each variable. This description is symmetric in `A` and `B`, so that the isomorphism
`Fun(A, Fun(B, C)) ≅ Fun(B, Fun(A, C))` restricts to an isomorphism
`rexFunctors κ A (rexFunctors κ B C) ≅ rexFunctors κ B (rexFunctors κ A C)`.

## Main results

* `SSet.rexFunctors.preservesCardinalSmallColimits_app` and
  `SSet.rexFunctors.preservesCardinalSmallColimits_comp_evalAt`: the two variables of a functor
  `A ⟶ rexFunctors κ B C`.
* `SSet.rexFunctors.exchange`: the isomorphism, with `SSet.rexFunctors.exchange_hom_toIhom`
  identifying it as a restriction of the isomorphism `MonoidalClosed.ihomCompIhomIso`.
* `SSet.rexFunctors.exchange_hom_evalAt`: it exchanges the two evaluations.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

/-- A family of maps `A ⟶ Y` with values in a full subcategory of `Y` factors through it. -/
private lemma exists_comp_ihom_map_fullEnhancedSubcategory_ι_eq {A K Y : SSet.{u}}
    {P : Y _⦋0⦌ → Prop} (F : K ⟶ (ihom A).obj Y)
    (h : ∀ k a, P ((ihomObj₀Equiv A Y (F.app _ k)).app _ a)) :
    ∃ G : K ⟶ (ihom A).obj (Y.fullEnhancedSubcategory P : SSet),
      G ≫ (ihom A).map (Y.fullEnhancedSubcategory P).ι = F := by
  refine ⟨curry (Subcomplex.lift (uncurry F)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun ⟨a, k⟩ ↦ ?_)), ?_⟩
  · rw [← ihomObj₀Equiv_app_vertex]
    exact h k a
  · rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

namespace rexFunctors

variable {κ : Cardinal.{w}} {A B C : SSet.{u}}

variable (κ A B C) in
/-- The inclusion of `rexFunctors κ A (rexFunctors κ B C)` in `Fun(A, Fun(B, C))`. -/
noncomputable def toIhom : (rexFunctors κ A (rexFunctors κ B C) : SSet) ⟶
    (ihom A).obj ((ihom B).obj C) :=
  (rexFunctors κ A _).ι ≫ (ihom A).map (rexFunctors κ B C).ι

lemma toIhom_eq : toIhom κ A B C = (rexFunctors κ A _).ι ≫ (ihom A).map (rexFunctors κ B C).ι :=
  (rfl)

instance : Mono (toIhom κ A B C) := by
  have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction A)
  rw [toIhom_eq]
  infer_instance

/-- Evaluation at `a` and then at `b`. -/
@[reassoc (attr := simp)]
lemma toIhom_evalAt (a : A _⦋0⦌) : toIhom κ A B C ≫ evalAt a _ =
    (rexFunctors κ A _).ι ≫ evalAt a _ ≫ (rexFunctors κ B C).ι := by
  rw [toIhom_eq, Category.assoc, ihom_map_evalAt]

lemma ihomObj₀Equiv_toIhom_app (x : (rexFunctors κ A (rexFunctors κ B C) : SSet) _⦋0⦌) :
    ihomObj₀Equiv A _ ((toIhom κ A B C).app _ x) =
      ihomObj₀Equiv A _ x.val ≫ (rexFunctors κ B C).ι :=
  ihomObj₀Equiv_ihom_map_app _ _ _

/-- The values of a functor to `rexFunctors κ B C` preserve `κ`-small colimits. -/
lemma preservesCardinalSmallColimits_app (f : A ⟶ (rexFunctors κ B C : SSet)) (a : A _⦋0⦌) :
    PreservesCardinalSmallColimits
      (ihomObj₀Equiv B C ((f ≫ (rexFunctors κ B C).ι).app _ a)) κ :=
  preserves (f.app _ a)

variable [C.Quasicategory] [C.HasCardinalSmallColimits κ]

/-- A functor `f : A ⟶ rexFunctors κ B C` that preserves `κ`-small colimits does so in the variable
`a`, for a fixed vertex `b`. -/
lemma preservesCardinalSmallColimits_comp_evalAt (f : A ⟶ (rexFunctors κ B C : SSet))
    [h : PreservesCardinalSmallColimits f κ] (b : B _⦋0⦌) :
    PreservesCardinalSmallColimits (f ≫ (rexFunctors κ B C).ι ≫ evalAt b C) κ :=
  (preservesCardinalSmallColimits_iff f).1 h b

/-- A family of functors of two variables that preserve `κ`-small colimits in each variable is a
family of functors that preserve `κ`-small colimits to `rexFunctors κ B C`. -/
lemma exists_comp_toIhom_eq {K : SSet.{u}} (F : K ⟶ (ihom A).obj ((ihom B).obj C))
    (h₁ : ∀ k a, PreservesCardinalSmallColimits
      (ihomObj₀Equiv B C ((ihomObj₀Equiv A _ (F.app _ k)).app _ a)) κ)
    (h₂ : ∀ k b, PreservesCardinalSmallColimits
      (ihomObj₀Equiv A _ (F.app _ k) ≫ evalAt b C) κ) :
    ∃ G : K ⟶ (rexFunctors κ A (rexFunctors κ B C) : SSet), G ≫ toIhom κ A B C = F := by
  obtain ⟨G, rfl⟩ := exists_comp_ihom_map_fullEnhancedSubcategory_ι_eq
    (P := fun x ↦ PreservesCardinalSmallColimits (ihomObj₀Equiv B C x) κ) F h₁
  refine ⟨Subcomplex.lift G ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦
    (preservesCardinalSmallColimits_iff _).2 fun b ↦ ?_), ?_⟩
  · have h := h₂ k b
    have h' := ihomObj₀Equiv_ihom_map_app A (rexFunctors κ B C).ι (G.app _ k)
    rw [← Category.assoc, ← h']
    exact h
  · rw [toIhom_eq, Subcomplex.lift_ι_assoc]

variable (κ A B C) in
private lemma exists_exchange : ∃ G : (rexFunctors κ A (rexFunctors κ B C) : SSet) ⟶
    rexFunctors κ B (rexFunctors κ A C),
      G ≫ toIhom κ B A C = toIhom κ A B C ≫ (ihomCompIhomIso B A).hom.app C := by
  have key (x : (rexFunctors κ A (rexFunctors κ B C) : SSet) _⦋0⦌) :
      ihomObj₀Equiv B _ ((toIhom κ A B C ≫ (ihomCompIhomIso B A).hom.app C).app _ x) =
        ihomSwapEquiv B A C (ihomObj₀Equiv A _ x.val ≫ (rexFunctors κ B C).ι) := by
    rw [← ihomObj₀Equiv_toIhom_app, ← Equiv.eq_symm_apply,
      ← ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
    rfl
  refine exists_comp_toIhom_eq _ (fun x b ↦ ?_) fun x a ↦ ?_
  · have := preserves x
    rw [key, ihomObj₀Equiv_ihomSwapEquiv_app, Category.assoc]
    exact preservesCardinalSmallColimits_comp_evalAt _ b
  · rw [key, ihomSwapEquiv_evalAt]
    exact preservesCardinalSmallColimits_app _ a

variable (κ A B C) in
private lemma exists_exchange_comp_eq_id :
    (exists_exchange κ A B C).choose ≫ (exists_exchange κ B A C).choose = 𝟙 _ := by
  rw [← cancel_mono (toIhom κ A B C), Category.assoc, (exists_exchange κ B A C).choose_spec,
    reassoc_of% (exists_exchange κ A B C).choose_spec, Category.id_comp,
    ← ihomCompIhomIso_symm B A]
  exact (congrArg (_ ≫ ·) ((ihomCompIhomIso B A).hom_inv_id_app C)).trans (Category.comp_id _)

variable (κ A B C) in
/-- **The exchange law.** For a quasicategory `C` with `κ`-small colimits, both sides are the full
subcategory of `Fun(A ⊗ B, C)` on the functors that preserve `κ`-small colimits in each
variable. -/
noncomputable def exchange : (rexFunctors κ A (rexFunctors κ B C) : SSet) ≅
    rexFunctors κ B (rexFunctors κ A C) where
  hom := (exists_exchange κ A B C).choose
  inv := (exists_exchange κ B A C).choose
  hom_inv_id := exists_exchange_comp_eq_id κ A B C
  inv_hom_id := exists_exchange_comp_eq_id κ B A C

@[reassoc]
lemma exchange_hom_toIhom : (exchange κ A B C).hom ≫ toIhom κ B A C =
    toIhom κ A B C ≫ (ihomCompIhomIso B A).hom.app C :=
  (exists_exchange κ A B C).choose_spec

/-- The exchange law exchanges the evaluations. -/
@[reassoc]
lemma exchange_hom_evalAt (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (exchange κ A B C).hom ≫ (rexFunctors κ B _).ι ≫ evalAt b _ ≫ (rexFunctors κ A C).ι ≫
      evalAt a C = (rexFunctors κ A _).ι ≫ evalAt a _ ≫ (rexFunctors κ B C).ι ≫ evalAt b C := by
  rw [← toIhom_evalAt_assoc, exchange_hom_toIhom_assoc, ← toIhom_evalAt_assoc]
  exact congrArg (_ ≫ ·) (ihomCompIhomIso_hom_app_evalAt_evalAt b a)

end rexFunctors

end SSet
