/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Functoriality

/-!
# Functors to a family of functors

A functor `Y ⟶ Fun(K, X)` relative to a base is a functor `K × Y ⟶ X`. We record when it takes
values in functors that preserve marked edges, preserves coCartesian edges, and preserves geometric
realizations.

## Main definitions and results

* `SSet.markedFamily.lift`: the lift to families of functors that preserve marked edges.
* `SSet.markedFamily.liftFunctor`: the lift as a functor that preserves coCartesian edges.
* `SSet.markedFamily.preservesFiberwiseRealizations_liftFunctor`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti

namespace SSet.markedFamily

variable {X B K Y Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)} (p : Y ⟶ Z)
  (g : K ⊗ Y ⟶ X) (h : g ≫ q = K ◁ p ≫ f)

/-- The effect of a lift on an edge in the direction of `K`. -/
lemma tensor_id_map_lift_edge (y : Y _⦋0⦌) {k k' : K _⦋0⦌} (e : Edge k k') :
    ((e.tensor (Edge.id ((ihomFamily.lift p g h).app _ y))).map (ihomFamily.ev q f)).edge =
      ((e.tensor (Edge.id y)).map g).edge := by
  have h₁ : ((e.tensor (Edge.id y)).map (K ◁ ihomFamily.lift p g h)).edge =
      (e.tensor (Edge.id ((ihomFamily.lift p g h).app _ y))).edge :=
    (Edge.map_edge _ _).trans (Prod.ext rfl ((Edge.map_edge _ _).symm.trans
      (congrArg Edge.edge (Edge.map_id y (ihomFamily.lift p g h)))))
  refine (Edge.map_edge _ _).trans ((congrArg ((ihomFamily.ev q f).app _) h₁).symm.trans ?_)
  exact congrArg (fun F ↦ F.app (op ⦋1⦌) (e.tensor (Edge.id y)).edge)
    (ihomFamily.whiskerLeft_lift_ev p g h)

/-- The functor to a family of functors given by a map `K ⊗ Y ⟶ X`, if it sends the marked edges
in the direction of `K` to coCartesian edges. -/
noncomputable def lift (hM : ∀ (y : Y _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
    ((e.tensor (Edge.id y)).map g).IsCoCartesian q) : Y ⟶ markedFamily q f M :=
  Subcomplex.lift (ihomFamily.lift p g h) ((range_le_fullEnhancedSubcategory_iff _ _).2 fun y ↦
    ihomFamily.preservesMarked_iff.2 fun k k' e he ↦ (hM y e he).of_edge_eq
      (tensor_id_map_lift_edge p g h y e).symm)

variable {p g h} (hM : ∀ (y : Y _⦋0⦌) ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
  ((e.tensor (Edge.id y)).map g).IsCoCartesian q)

@[reassoc (attr := simp)]
lemma lift_ι : lift p g h hM ≫ ι q f M = ihomFamily.lift p g h := Subcomplex.lift_ι _ _

@[reassoc]
lemma lift_evalAt (k : K _⦋0⦌) : lift p g h hM ≫ ι q f M ≫ ihomFamily.evalAt q f k =
    CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫ g := by
  have h₁ := congrArg (CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫ ·)
    (ihomFamily.whiskerLeft_lift_ev p g h)
  rw [lift_whiskerLeft_assoc, Category.id_comp] at h₁
  rw [lift_ι_assoc, ihomFamily.comp_evalAt, h₁]

variable (p g h)

/-- The functor to a family of functors given by a map `K ⊗ Y ⟶ X` that preserves coCartesian
edges in each variable. -/
noncomputable def liftFunctor [InnerFibration q]
    (hg : ∀ (k : K _⦋0⦌) ⦃y y' : Y _⦋0⦌⦄ (e : Edge y y'),
    e.IsCoCartesian p → (e.map (CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫
      g)).IsCoCartesian q) : CoCartesianFunctor p (ι q f M ≫ ihomFamily.π q f) where
  hom := lift p g h hM
  hom_comp := by rw [lift_ι_assoc, ihomFamily.lift_π]
  isCoCartesian_map e he := isCoCartesian_of_forall_evalAt _ fun k ↦ (hg k e he).of_edge_eq
    (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) (lift_evalAt hM k)).symm

variable {p g h}

@[simp]
lemma liftFunctor_hom [InnerFibration q] (hg : ∀ (k : K _⦋0⦌) ⦃y y' : Y _⦋0⦌⦄ (e : Edge y y'),
    e.IsCoCartesian p → (e.map (CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫
      g)).IsCoCartesian q) : (liftFunctor p g h hM hg).hom = lift p g h hM := (rfl)

/-- The functor preserves realizations if it does so pointwise. -/
theorem preservesFiberwiseRealizations_liftFunctor [CoCartesianFibration q] [B.Quasicategory]
    [Z.Quasicategory] {hg : ∀ (k : K _⦋0⦌) ⦃y y' : Y _⦋0⦌⦄ (e : Edge y y'),
      e.IsCoCartesian p → (e.map (CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫
        g)).IsCoCartesian q}
    (h' : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌) (φ : join simplicialShape.{u} Δ[0] ⟶ Y), φ ≫ p = const z →
      IsColimitCocone φ → IsColimitCocone (φ ≫ CartesianMonoidalCategory.lift (const k) (𝟙 Y) ≫
        g)) : (liftFunctor p g h hM hg).PreservesFiberwiseRealizations :=
  CoCartesianFunctor.preservesFiberwiseRealizations_iff.2 fun z φ hz hφ ↦
    isColimitCocone_of_forall_evalAt (z := z)
      (by rw [Category.assoc, CoCartesianFunctor.hom_comp, hz]) fun k ↦ by
        rw [liftFunctor_hom, Category.assoc, lift_evalAt]
        exact h' k z φ hz hφ

end SSet.markedFamily

end
