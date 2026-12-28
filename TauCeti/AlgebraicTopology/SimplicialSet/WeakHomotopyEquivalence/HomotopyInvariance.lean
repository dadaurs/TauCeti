/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Homotopy invariance of weak equivalences

The two ends of the cylinder `X ⊗ Δ[1]` are anodyne extensions, hence weak equivalences of the
Kan–Quillen model structure, and so homotopic maps are weak equivalences simultaneously
(`SSet.modelCategoryQuillen.weakEquivalence_iff_of_homotopy`). They are also weak homotopy
equivalences, tested against Kan complexes, so the same holds for these
(`SSet.isWeakHomotopyEquivalence_iff_of_homotopy`).
-/

public section

universe u

open CategoryTheory HomotopicalAlgebra Simplicial MonoidalCategory

namespace SSet

variable {X Y : SSet.{u}}

/-- Of two homotopic maps, one is a weak homotopy equivalence exactly when the other one is. -/
theorem isWeakHomotopyEquivalence_iff_of_homotopy {f g : X ⟶ Y} (H : Homotopy f g) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  have h (j : Fin 2) :
      IsWeakHomotopyEquivalence (X ◁ (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    ((anodyneExtensions_δ j).whiskerLeft X).isWeakHomotopyEquivalence
  have h₀ := h 0
  have h₁ := h 1
  have hι₀ : IsWeakHomotopyEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one]
    infer_instance
  have hι₁ : IsWeakHomotopyEquivalence (ι₁ : X ⟶ X ⊗ Δ[1]) := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero]
    infer_instance
  have key {i : X ⟶ X ⊗ Δ[1]} {k : X ⟶ Y} [IsWeakHomotopyEquivalence i] (hk : i ≫ H.h = k) :
      IsWeakHomotopyEquivalence H.h ↔ IsWeakHomotopyEquivalence k := by
    subst hk
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ .of_precomp i H.h⟩
  exact (key H.h₀).symm.trans (key H.h₁)

namespace modelCategoryQuillen

/-- The ends of the cylinder `X ⊗ Δ[1]` are weak equivalences. -/
private lemma weakEquivalence_ends (X : SSet.{u}) :
    WeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) ∧ WeakEquivalence (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  have h (j : Fin 2) : WeakEquivalence (X ◁ (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    weakEquivalence_of_anodyneExtensions ((anodyneExtensions_δ j).whiskerLeft X)
  have h₀ := h 0
  have h₁ := h 1
  rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one,
    ← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero]
  exact ⟨inferInstance, inferInstance⟩

/-- Of two homotopic maps, one is a weak equivalence exactly when the other one is. -/
theorem weakEquivalence_iff_of_homotopy {f g : X ⟶ Y} (H : Homotopy f g) :
    WeakEquivalence f ↔ WeakEquivalence g := by
  obtain ⟨_, _⟩ := weakEquivalence_ends X
  have h₀ := weakEquivalence_precomp_iff (ι₀ : X ⟶ X ⊗ Δ[1]) H.h
  have h₁ := weakEquivalence_precomp_iff (ι₁ : X ⟶ X ⊗ Δ[1]) H.h
  rw [H.h₀] at h₀
  rw [H.h₁] at h₁
  exact h₀.trans h₁.symm

end modelCategoryQuillen

end SSet
