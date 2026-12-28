/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Kan.Adjunction

/-!
# Adjunctions from two representations of the same 2-cells

Let `i : a ⟶ c` and `j : b ⟶ c` be 1-morphisms in a bicategory, and let `L : a ⟶ b` and `R : b ⟶ a`
be 1-morphisms with 2-morphisms `H : i ⟶ L ≫ j` and `K : R ≫ i ⟶ j`. For `u : x ⟶ a` and
`v : x ⟶ b`, these induce maps from the 2-morphisms `u ≫ L ⟶ v` and from the 2-morphisms
`u ⟶ v ≫ R` to the 2-morphisms `u ≫ i ⟶ v ≫ j`. If all these maps are bijections, then `L` is left
adjoint to `R`.

This is the formal part of the construction of adjunctions from functors to the interval category
`{0 < 1}`: there `a` and `b` are the fibres over `0` and `1` and `c` is the total category.

## Main results

* `TauCeti.nonempty_adjunction_of_bijective`
-/

public section

universe w v u

open CategoryTheory Bicategory

namespace TauCeti

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- If the 2-morphisms `u ≫ L ⟶ v` and `u ⟶ v ≫ R` are both represented by the 2-morphisms
`u ≫ i ⟶ v ≫ j`, by means of `H : i ⟶ L ≫ j` and `K : R ≫ i ⟶ j`, then `L` is left adjoint
to `R`. -/
theorem nonempty_adjunction_of_bijective {i : a ⟶ c} {j : b ⟶ c} {L : a ⟶ b} {R : b ⟶ a}
    (H : i ⟶ L ≫ j) (K : R ≫ i ⟶ j)
    (hH : ∀ {x : B} (u : x ⟶ a) (v : x ⟶ b), Function.Bijective fun τ : u ≫ L ⟶ v ↦
      u ◁ H ≫ (α_ u L j).inv ≫ τ ▷ j)
    (hK : ∀ {x : B} (u : x ⟶ a) (v : x ⟶ b), Function.Bijective fun σ : u ⟶ v ≫ R ↦
      σ ▷ i ≫ (α_ v R i).hom ≫ v ◁ K) :
    Nonempty (L ⊣ R) := by
  obtain ⟨η, hη⟩ := (hK (𝟙 a) L).2 ((λ_ i).hom ≫ H)
  have key {x : B} (u : x ⟶ a) (v : x ⟶ b) (τ : u ≫ L ⟶ v) :
      (((ρ_ u).inv ≫ u ◁ η ≫ (α_ u L R).inv ≫ τ ▷ R) ▷ i ≫ (α_ v R i).hom ≫ v ◁ K) =
        u ◁ H ≫ (α_ u L j).inv ≫ τ ▷ j := by
    calc _ = 𝟙 _ ⊗≫ u ◁ η ▷ i ⊗≫ (τ ▷ (R ≫ i) ≫ v ◁ K) := by bicategory
      _ = 𝟙 _ ⊗≫ u ◁ (η ▷ i ≫ (α_ L R i).hom ≫ L ◁ K) ⊗≫ τ ▷ j := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by
        dsimp only at hη
        rw [hη]; bicategory
  let t : LeftLift R (𝟙 a) := .mk L η
  refine ⟨LeftLift.IsAbsKan.adjunction t fun {x} u ↦ .mk (fun s ↦ LeftLift.homMk
    ((hH u s.lift).2 (((ρ_ u).inv ≫ s.unit) ▷ i ≫ (α_ _ R i).hom ≫ s.lift ◁ K)).choose ?_) ?_⟩
  · have h := ((hH u s.lift).2 (((ρ_ u).inv ≫ s.unit) ▷ i ≫ (α_ _ R i).hom ≫
      s.lift ◁ K)).choose_spec
    dsimp only at h
    rw [← key] at h
    have h' := (hK u s.lift).1 h
    have h'' := (cancel_epi (ρ_ u).inv).1 h'
    exact (Category.assoc _ _ _).trans h''
  · intro s τ
    ext
    apply (hH u s.lift).1
    refine .trans ?_ ((hH u s.lift).2 _).choose_spec.symm
    dsimp only
    rw [← key]
    have := LeftLift.w τ
    refine congrArg (fun σ ↦ ((ρ_ u).inv ≫ σ) ▷ i ≫ (α_ s.lift R i).hom ≫ s.lift ◁ K) ?_
    exact (Category.assoc _ _ _).symm.trans this

end TauCeti
