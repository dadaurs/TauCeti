/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.SimplicialSet.HornULift

/-!
# CoCartesian fibrations and universe lifts

The universe lift preserves and reflects coCartesian edges
(`SSet.Edge.isCoCartesian_uliftFunctor_map_iff`) and coCartesian fibrations
(`SSet.coCartesianFibration_uliftFunctor_map_iff`).
-/

public section

open CategoryTheory Simplicial

universe v u

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The universe lift preserves and reflects coCartesian edges. -/
theorem Edge.isCoCartesian_uliftFunctor_map_iff {x y : X _⦋0⦌}
    {x' y' : (uliftFunctor.{v}.obj X) _⦋0⦌} (f : Edge x y) (f' : Edge x' y')
    (h : f'.edge.down = f.edge) :
    f'.IsCoCartesian (uliftFunctor.{v}.map p) ↔ f.IsCoCartesian p := by
  constructor
  · intro hf
    refine isCoCartesian_of_hornFilling_zero f p fun n σ₀ τ hσ hτ ↦ ?_
    obtain ⟨σ, hσ, hσp⟩ := hf.exists_lift_horn_zero
      ((hornUliftIso.{v} (n + 2) 0).inv ≫ uliftFunctor.{v}.map σ₀)
      (by
        rw [NatTrans.comp_app_apply, hornUliftIso_inv_app_edge]
        exact congrArg ULift.up (hσ.trans h.symm))
      (stdSimplexUliftIso.inv.app ⦋n + 2⦌ ≫ uliftFunctor.{v}.map τ)
      (by rw [Category.assoc, ← Functor.map_comp, hτ, Functor.map_comp, hornUliftIso_inv_ι_assoc])
    refine ⟨uliftFunctor.{v}.preimage (stdSimplexUliftIso.hom.app ⦋n + 2⦌ ≫ σ),
      uliftFunctor.{v}.map_injective ?_, uliftFunctor.{v}.map_injective ?_⟩
    · rw [Functor.map_comp, Functor.map_preimage, ← hornUliftIso_hom_ι_assoc, hσ,
        Iso.hom_inv_id_assoc]
    · rw [Functor.map_comp, Functor.map_preimage, Category.assoc, hσp, Iso.hom_inv_id_app_assoc]
  · intro hf
    refine isCoCartesian_of_hornFilling_zero f' _ fun n σ₀ τ hσ hτ ↦ ?_
    let ρ : (Λ[n + 2, 0] : SSet) ⟶ X :=
      uliftFunctor.{v}.preimage ((hornUliftIso.{v} (n + 2) 0).hom ≫ σ₀)
    have hρ : uliftFunctor.{v}.map ρ = (hornUliftIso.{v} (n + 2) 0).hom ≫ σ₀ :=
      uliftFunctor.{v}.map_preimage _
    let t : Δ[n + 2] ⟶ S := uliftFunctor.{v}.preimage (stdSimplexUliftIso.hom.app ⦋n + 2⦌ ≫ τ)
    have ht : uliftFunctor.{v}.map t = stdSimplexUliftIso.hom.app ⦋n + 2⦌ ≫ τ :=
      uliftFunctor.{v}.map_preimage _
    obtain ⟨σ, hσ', hσp⟩ := hf.exists_lift_horn_zero ρ
      (by
        have h₁ : σ₀ = (hornUliftIso.{v} (n + 2) 0).inv ≫ uliftFunctor.{v}.map ρ := by
          rw [hρ, Iso.inv_hom_id_assoc]
        rw [h₁, NatTrans.comp_app_apply, hornUliftIso_inv_app_edge] at hσ
        exact (congrArg ULift.down hσ).trans h) t
      (uliftFunctor.{v}.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hρ, ht, Category.assoc, hτ,
          hornUliftIso_hom_ι_assoc]))
    refine ⟨stdSimplexUliftIso.inv.app ⦋n + 2⦌ ≫ uliftFunctor.{v}.map σ, ?_, ?_⟩
    · rw [← hornUliftIso_inv_ι_assoc, ← Functor.map_comp, hσ', hρ, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← Functor.map_comp, hσp, ht, Iso.inv_hom_id_app_assoc]

/-- An edge of the universe lift of `X` is an edge of `X`. -/
private lemma exists_edge_down {x' y' : (uliftFunctor.{v}.obj X) _⦋0⦌} (f' : Edge x' y') :
    ∃ f : Edge x'.down y'.down, f'.edge.down = f.edge :=
  ⟨Edge.mk f'.edge.down (congrArg ULift.down f'.src_eq) (congrArg ULift.down f'.tgt_eq), rfl⟩

private lemma exists_edge_up {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ f' : Edge (X := uliftFunctor.{v}.obj X) (ULift.up x) (ULift.up y), f'.edge.down = f.edge :=
  ⟨Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq), rfl⟩

/-- **The universe lift preserves and reflects coCartesian fibrations.** -/
theorem coCartesianFibration_uliftFunctor_map_iff :
    CoCartesianFibration (uliftFunctor.{v}.map p) ↔ CoCartesianFibration p := by
  constructor
  · intro h
    have : InnerFibration p := (innerFibration_uliftFunctor_map_iff p).1 h.toInnerFibration
    refine { exists_isCoCartesian_lift := fun {x t} e ↦ ?_ }
    obtain ⟨e', he'⟩ := exists_edge_up.{v} e
    obtain ⟨y', f', hf', h'⟩ :=
      h.exists_isCoCartesian_lift (x := (ULift.up x : (uliftFunctor.{v}.obj X) _⦋0⦌)) e'
    obtain ⟨f, hf⟩ := exists_edge_down f'
    exact ⟨_, f, (Edge.isCoCartesian_uliftFunctor_map_iff f f' hf).1 hf',
      (congrArg (p.app _) hf.symm).trans ((congrArg ULift.down h').trans he')⟩
  · intro h
    have : InnerFibration (uliftFunctor.{v}.map p) :=
      (innerFibration_uliftFunctor_map_iff p).2 h.toInnerFibration
    refine { exists_isCoCartesian_lift := fun {x t} e' ↦ ?_ }
    obtain ⟨e, he⟩ := exists_edge_down e'
    obtain ⟨y, f, hf, h'⟩ := h.exists_isCoCartesian_lift (x := x.down) e
    obtain ⟨f', hf'⟩ := exists_edge_up.{v} f
    exact ⟨_, f', (Edge.isCoCartesian_uliftFunctor_map_iff f f' hf').2 hf,
      congrArg ULift.up ((congrArg (p.app _) hf').trans (h'.trans he.symm))⟩

end SSet
