/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.CartierCriterion
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Base change of the coordinate criterion

Extending the source along maps of Witt rings commutes with taking the
image ideal in the sense of ideal extension. Thus a Cartier–Witt map
pulls back to a Cartier–Witt map. Flatness of the Witt ring map is
unnecessary.
-/

public noncomputable section

open TensorProduct Ideal

universe u

namespace TauCeti.Prismatic.WCart

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
  {I : Type*} [AddCommGroup I] [Module (WittVector p R) I]
  (α : I →ₗ[WittVector p R] WittVector p R)

/-- A criterion using the extension of the image ideal. -/
theorem isCartierWitt_iff_map_range (h : IsNilpotent (p : R)) :
    IsCartierWitt α ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      (g : R →+* K), Ideal.map (WittVector.map g) (LinearMap.range α) =
        span {(p : WittVector p K)} := by
  refine ⟨fun ha _ _ _ _ f ↦ ha.map_range f, fun ha ↦ ?_⟩
  refine (isCartierWitt_iff_perfect_points h α).mpr fun K _ _ _ g ↦ ?_
  rw [← ha K g]
  change _ = span (WittVector.map g '' Set.range α)
  rw [← Set.range_comp]
  rfl

variable {S : Type*} [CommRing S] (f : R →+* S)

local notation "A" => WittVector p R
local notation "B" => WittVector p S
local notation "σ" => WittVector.map (p := p) f

/-- Pull back the map along Witt vectors of a ring map. -/
def pullback : letI := (σ).toAlgebra
    B ⊗[A] I →ₗ[B] B :=
  letI := (σ).toAlgebra
  ((Algebra.linearMap A B).comp α).liftBaseChange B

theorem pullback_tmul (b : B) (x : I) :
    letI := (σ).toAlgebra
    pullback α f (b ⊗ₜ[A] x) = b * σ (α x) := by rfl

theorem range_pullback :
    letI := (σ).toAlgebra
    LinearMap.range (pullback α f) = Ideal.map σ (LinearMap.range α) := by
  let _ := (σ).toAlgebra
  unfold pullback
  rw [LinearMap.range_liftBaseChange]
  change span (Set.range (fun x ↦ σ (α x))) = span (σ '' Set.range α)
  rw [← Set.range_comp]
  rfl

/-- Arbitrary Witt base change preserves the Cartier–Witt conditions. -/
theorem IsCartierWitt.pullback {α : I →ₗ[WittVector p R] WittVector p R}
    (h : IsCartierWitt α) :
    letI := (σ).toAlgebra
    IsCartierWitt (WCart.pullback α f) := by
  let _ := (σ).toAlgebra
  have hS : IsNilpotent (p : S) := by
    rw [← map_natCast f]
    exact h.nilpotent_p.map f
  refine (isCartierWitt_iff_map_range _ hS).mpr fun K _ _ _ g ↦ ?_
  have he : (WittVector.map (p := p) g).comp σ = WittVector.map (g.comp f) := by
    ext x n
    rfl
  rw [range_pullback, Ideal.map_map, he]
  exact h.map_range (g.comp f)

end TauCeti.Prismatic.WCart
