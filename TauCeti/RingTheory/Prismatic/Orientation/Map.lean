/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation
public import Mathlib.Algebra.Regular.SMul

/-!
# Transport of orientations along morphisms of prisms

By rigidity, an orientation on the source induces an orientation on the
target. In particular the original generator acts regularly on the target,
which is derived complete for the corresponding principal ideal.
-/

public section

namespace TauCeti.Prism.Orientation

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {T : Prism p C} (d : Orientation P)

/-- The generator of a prism ideal maps to a generator of the target ideal. -/
@[expose, simps] def map (f : Hom P Q) : Orientation Q where
  gen := f d.gen
  ideal_eq := by
    rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl

@[simp] theorem map_id : d.map (Hom.id P) = d := by ext; simp

theorem map_comp (f : Hom P Q) (g : Hom Q T) :
    d.map (g.comp f) = (d.map f).map g := by ext; simp

variable [Algebra A B] (Q₁ : Prism p B)
  (hδ : DeltaRing.IsDeltaMap p (algebraMap A B)) (h : P.ideal.map (algebraMap A B) ≤ Q₁.ideal)

include hδ h

/-- The base orientation acts regularly on any prism algebra. -/
theorem isSMulRegular_gen : IsSMulRegular B d.gen := by
  let f : Hom P Q₁ := ⟨algebraMap A B, hδ, h⟩
  intro x y hxy
  change d.gen • x = d.gen • y at hxy
  rw [Algebra.smul_def, Algebra.smul_def] at hxy
  exact (d.map f).isRegular.left hxy

/-- A prism algebra is derived complete for the generator of the base ideal. -/
theorem isDerivedComplete_gen : IsDerivedComplete (Ideal.span {d.gen}) B := by
  rw [← d.ideal_eq, ← isDerivedComplete_map_iff (S := B), P.map_ideal_eq Q₁ hδ h]
  exact Q₁.isDerivedComplete.of_le le_sup_right

end TauCeti.Prism.Orientation
