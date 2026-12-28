/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Injective
public import Mathlib.Order.Monotone.Basic

/-!
# Honest filtered modules and gauge diagrams

We use the class of exhaustive decreasing filtrations compatible with
the p-adic filtration on the base. Its Rees diagram has injective t.
Conversely the images inside the t-end form such a filtration, and if t
is injective the resulting diagram agrees termwise with the given one.
-/

public noncomputable section

namespace TauCeti.Prismatic.Gauge

variable {W : Type*} [CommRing W] {p : ℕ} {T : Type*} [AddCommGroup T] [Module W T]

/-- Filtration by submodules, as opposed to a general filtered object. -/
structure Filtration (W : Type*) [CommRing W] (p : ℕ) (T : Type*)
    [AddCommGroup T] [Module W T] where
  /-- The submodule of filtration level i. -/
  step : ℤ → Submodule W T
  lower (i : ℤ) : step (i + 1) ≤ step i
  raise (i : ℤ) (x : T) : x ∈ step i → p • x ∈ step (i + 1)
  exhaustive (x : T) : ∃ i, x ∈ step i

namespace Filtration

variable (F : Filtration W p T)

theorem antitone : Antitone F.step := antitone_int_of_succ_le F.lower

/-- The extended Rees diagram. Multiplication by p raises the index. -/
abbrev diagram : Diagram W p where
  M i := F.step i
  t i := Submodule.inclusion (F.lower i)
  u i := ((p • (F.step i).subtype : F.step i →ₗ[W] T)).codRestrict (F.step (i + 1))
    fun x ↦ F.raise i x x.property
  tu _ _ := Subtype.ext rfl
  ut _ _ := Subtype.ext rfl

theorem t_injective (i : ℤ) : Function.Injective (F.diagram.t i) :=
  Submodule.inclusion_injective (F.lower i)

end Filtration

namespace Diagram

variable (D : Diagram W p)

/-- The ordinary t-end is covered by the images of the individual terms. -/
theorem exhaustive_tFiber (x : D.Fiber D.down) :
    ∃ i, x ∈ LinearMap.range (D.tFiber.ι i) := by
  have h : Antitone fun i ↦ LinearMap.range (D.tFiber.ι i) := by
    apply antitone_int_of_succ_le
    rintro i _ ⟨a, rfl⟩
    exact ⟨D.t i a, D.tFiber.step i a⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ∃ i, D.project D.down z ∈ LinearMap.range (D.tFiber.ι i)
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | of i a => exact ⟨i, a, D.tFiber_ι i a⟩
  | add x y hx hy =>
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨min j k, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (h (min_le_left j k) hj) (h (min_le_right j k) hk)

/-- Passage to the filtration by images, also defined for noninjective t. -/
def imageFiltration : Filtration W p (D.Fiber D.down) where
  step i := LinearMap.range (D.tFiber.ι i)
  lower i := by
    rintro _ ⟨a, rfl⟩
    exact ⟨D.t i a, D.tFiber.step i a⟩
  raise i := by
    rintro _ ⟨a, rfl⟩
    exact ⟨D.u i a, D.tFiber.ι_u i a⟩
  exhaustive := D.exhaustive_tFiber

theorem imageFiltration_step (i : ℤ) :
    D.imageFiltration.step i = LinearMap.range (D.tFiber.ι i) := by rfl

variable (ht : ∀ i, Function.Injective (D.t i))

/-- Reconstruction on every term. -/
def recover (i : ℤ) : D.M i ≃ₗ[W] D.imageFiltration.diagram.M i :=
  LinearEquiv.ofInjective _ (D.tFiber_injective ht i)

theorem recover_t (i : ℤ) (x : D.M (i + 1)) :
    D.recover ht i (D.t i x) = D.imageFiltration.diagram.t i (D.recover ht (i + 1) x) :=
  Subtype.ext (D.tFiber.step i x)

theorem recover_u (i : ℤ) (x : D.M i) :
    D.recover ht (i + 1) (D.u i x) = D.imageFiltration.diagram.u i (D.recover ht i x) :=
  Subtype.ext (D.tFiber.ι_u i x)

end Diagram

end TauCeti.Prismatic.Gauge
