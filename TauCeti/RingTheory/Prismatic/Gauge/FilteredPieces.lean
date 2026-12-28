/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Gauge.Filtration
public import TauCeti.RingTheory.Prismatic.Gauge.Associated

/-!
# The t-regular locus and associated grading of an honest filtration

The kernel of t vanishes exactly on diagrams with injective transitions.
On this locus the ordinary fibre agrees with the sum of successive quotients.
-/

public noncomputable section

open DirectSum

namespace TauCeti.Prismatic.Gauge

variable {W : Type*} [CommRing W] {p : ℕ} {T : Type*} [AddCommGroup T] [Module W T]

namespace Diagram

variable (D : Diagram W p)

theorem down_injective_iff : Function.Injective D.down ↔ ∀ i, Function.Injective (D.t i) := by
  constructor
  · intro h i x y he
    have hh := h (show D.down (D.incl (i + 1) x) = D.down (D.incl (i + 1) y) by
      rw [down_incl, down_incl, he])
    simpa only [incl, component.lof_self] using congrArg (component W ℤ D.M (i + 1)) hh
  · intro h x y he
    apply DFinsupp.ext
    intro i
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by simp⟩
    apply h j
    rw [← component_down, ← component_down, he]

theorem down_ker_eq_bot_iff :
    LinearMap.ker D.down = ⊥ ↔ ∀ i, Function.Injective (D.tFiber.ι i) := by
  rw [LinearMap.ker_eq_bot, down_injective_iff, tFiber_injective_iff]

end Diagram

namespace Filtration

variable (F : Filtration W p T)

theorem down_ker_eq_bot : LinearMap.ker F.diagram.down = ⊥ :=
  LinearMap.ker_eq_bot.mpr (F.diagram.down_injective_iff.mpr F.t_injective)

/-- Ordinary quotient of two successive steps. -/
abbrev Gr (i : ℤ) := F.step i ⧸ (F.step (i + 1)).comap (F.step i).subtype

theorem range_t (i : ℤ) :
    LinearMap.range (F.diagram.t i) = (F.step (i + 1)).comap (F.step i).subtype := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, rfl⟩

/-- The symbol quotient is the usual associated graded piece of the filtration. -/
def pieceEquiv (i : ℤ) : F.diagram.Piece i ≃ₗ[W] F.Gr i :=
  Submodule.quotEquivOfEq _ _ (F.range_t i)

/-- Specialization of the extended Rees module at zero. -/
def associatedGradedEquiv : F.diagram.TZero ≃ₗ[W] ⨁ i, F.Gr i :=
  F.diagram.tZeroEquiv.trans (DirectSum.congrLinearEquiv F.pieceEquiv)

end Filtration

end TauCeti.Prismatic.Gauge
