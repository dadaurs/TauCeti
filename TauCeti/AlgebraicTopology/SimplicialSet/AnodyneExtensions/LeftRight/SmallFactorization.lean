/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFactorization

/-!
# Small factorizations by left anodyne extensions and left fibrations

A map between simplicial sets with small sets of simplices, in a possibly larger universe, factors
as a left anodyne extension followed by a left fibration through a simplicial set which again has a
small set of simplices (`SSet.exists_small_leftAnodyne_leftFibration_factorization`).
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

/-- A map between small simplicial sets factors through a small simplicial set as a left anodyne
extension followed by a left fibration. -/
theorem exists_small_leftAnodyne_leftFibration_factorization {A B : SSet.{max w u}}
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] [Small.{w} (Σ n : ℕ, B _⦋n⦌)] (f : A ⟶ B) :
    ∃ (E : SSet.{max w u}) (i : A ⟶ E) (p : E ⟶ B), Small.{w} (Σ n : ℕ, E _⦋n⦌) ∧
      leftAnodyneExtensions i ∧ LeftFibration p ∧ i ≫ p = f := by
  obtain ⟨A₀, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} A
  obtain ⟨B₀, ⟨b⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} B
  let f₀ : A₀ ⟶ B₀ := uliftFunctor.{u}.preimage (a.hom ≫ f ≫ b.inv)
  have hf₀ : uliftFunctor.{u}.map f₀ = a.hom ≫ f ≫ b.inv := uliftFunctor.{u}.map_preimage _
  -- The left horns form a small family.
  let ι : Type w := ULift.{w} (Σ n : ℕ, {k : Fin (n + 2) // k < Fin.last (n + 1)})
  let X : ι → SSet.{max w u} := fun h ↦ Λ[h.down.1 + 1, h.down.2.val]
  let Y : ι → SSet.{max w u} := fun h ↦ Δ[h.down.1 + 1]
  have (h : ι) : Small.{w} (Σ n : ℕ, (Y h) _⦋n⦌) := small_sigma_stdSimplex _
  have (h : ι) : Small.{w} (Σ n : ℕ, (X h) _⦋n⦌) :=
    have := small_sigma_stdSimplex.{w, max w u}
    small_sigma_subcomplex _
  obtain ⟨E, k, p, hkp, hp, hk⟩ := exists_small_factorization.{w, u} (X := X) (Y := Y)
    (fun h ↦ Λ[h.down.1 + 1, h.down.2.val].ι) (fun _ _ ↦ True) f₀
  refine ⟨uliftFunctor.{u}.obj E, a.inv ≫ uliftFunctor.{u}.map k, uliftFunctor.{u}.map p ≫ b.hom,
    small_sigma_uliftFunctor E, ?_, ?_, ?_⟩
  · refine (leftAnodyneExtensions.cancel_left_of_respectsIso _ _).2 ?_
    rw [leftAnodyneExtensions_eq_llp]
    intro M N π hπ
    have : LeftFibration π := ⟨hπ⟩
    exact ⟨fun {s t} sq ↦ hk (stdSimplex.isTerminalObj₀.from _) π (stdSimplex.isTerminalObj₀.from _)
      (fun h b _ s t sq _ ↦ have : HasLiftingProperty Λ[h.down.1 + 1, h.down.2.val].ι π :=
        (leftAnodyneExtensions.horn_ι h.down.2.property).hasLiftingProperty π
        inferInstance) s t sq (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · have : LeftFibration (uliftFunctor.{u}.map p) := by
      rw [leftFibration_iff, leftFibrations_eq_rlp]
      rintro _ _ _ ⟨k, hk⟩
      exact ⟨fun {s t} sq ↦ hp ⟨⟨_, k, hk⟩⟩ t trivial s sq⟩
    exact ⟨(leftFibrations.cancel_right_of_respectsIso _ _).2 (mem_leftFibrations _)⟩
  · have := congr(a.inv ≫ uliftFunctor.{u}.map $hkp ≫ b.hom)
    simpa [hf₀] using this

end SSet
