/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DirectSum

/-!
# Maps of completed direct sums

The coordinate projections on a completed direct sum are natural for families of
linear maps. Consequently injectivity is preserved for complete summands without
a uniform bound on the cokernels.
-/

public section

namespace DirectSum

variable {J : Type*} {R : Type*} [CommRing R] (I : Ideal R)
  {M N P : J → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
  [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
  [∀ j, AddCommGroup (P j)] [∀ j, Module R (P j)]

/-- Apply a family of linear maps to a completed sum. -/
noncomputable def adicLmap (f : ∀ j, M j →ₗ[R] N j) :
    AdicCompletion I (⨁ j, M j) →ₗ[R] AdicCompletion I (⨁ j, N j) :=
  (AdicCompletion.map I (lmap f)).restrictScalars R

@[simp]
theorem adicLmap_of (f : ∀ j, M j →ₗ[R] N j) (x : ⨁ j, M j) :
    adicLmap I f (AdicCompletion.of I _ x) = AdicCompletion.of I _ (lmap f x) :=
  AdicCompletion.map_of I _ _

@[simp]
theorem adicLmap_id :
    adicLmap I (fun j ↦ LinearMap.id (R := R) (M := M j)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [adicLmap]

theorem adicLmap_comp (f : ∀ j, M j →ₗ[R] N j) (g : ∀ j, N j →ₗ[R] P j) :
    adicLmap I (fun j ↦ (g j).comp (f j)) = (adicLmap I g).comp (adicLmap I f) := by
  apply LinearMap.ext
  intro x
  simp only [adicLmap, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    AdicCompletion.map_comp_apply, lmap_comp]

variable [∀ j, IsAdicComplete I (M j)] [∀ j, IsAdicComplete I (N j)]

/-- Completed maps act on the coordinates by the given linear maps. -/
@[simp]
theorem adicCoord_adicLmap (f : ∀ j, M j →ₗ[R] N j)
    (x : AdicCompletion I (⨁ j, M j)) (j : J) :
    adicCoord I N j (adicLmap I f x) = f j (adicCoord I M j x) := by
  have hc : (component R J N j).comp (lmap f) = (f j).comp (component R J M j) := rfl
  apply AdicCompletion.of_injective I
  rw [of_adicCoord, ← AdicCompletion.map_of, of_adicCoord, AdicCompletion.map_comp_apply]
  exact (AdicCompletion.map_comp_apply I (lmap f) (component R J N j) x).trans
    (by rw [hc])

/-- Completed direct sums of injections between complete modules are injective. -/
theorem adicLmap_injective (f : ∀ j, M j →ₗ[R] N j) (hf : ∀ j, Function.Injective (f j)) :
    Function.Injective (adicLmap I f) := by
  intro x y h
  refine adicCoord_ext I M fun j ↦ hf j ?_
  rw [← adicCoord_adicLmap, ← adicCoord_adicLmap, h]

omit [∀ j, IsAdicComplete I (M j)] [∀ j, IsAdicComplete I (N j)] in
/-- Evaluation as the completion of the ordinary direct sum map. -/
theorem adicLmap_apply (f : ∀ j, M j →ₗ[R] N j) (x : AdicCompletion I (⨁ j, M j)) :
    adicLmap I f x = AdicCompletion.map I (lmap f) x := (rfl)

end DirectSum
