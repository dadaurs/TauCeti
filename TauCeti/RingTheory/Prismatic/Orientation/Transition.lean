/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Transition units of oriented prisms

For a map of oriented prisms the image of the source generator is a
unit times the target generator. The target generator is regular, so
this unit is unique. The composition formula gives the transition
rule for iterated changes of trivialization.
-/

public noncomputable section

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {P : Prism p A} {Q : Prism p B} {T : Prism p C}

namespace Hom

variable (f : Hom P Q) (d : P.Orientation) (e : Q.Orientation)

/-- Existence follows from rigidity of prism maps and principality. -/
theorem exists_transitionUnit : ∃ u : Bˣ, (u : B) * e.gen = f d.gen := by
  let a : Q.Orientation := ⟨f d.gen, by
    rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl⟩
  exact e.exists_unit_mul_eq a

/-- The image of the source generator divided by the target generator. -/
@[expose] def transitionUnit : Bˣ := (f.exists_transitionUnit d e).choose

@[simp] theorem transitionUnit_mul_gen :
    (f.transitionUnit d e : B) * e.gen = f d.gen :=
  (f.exists_transitionUnit d e).choose_spec

theorem eq_transitionUnit_iff {u : Bˣ} :
    u = f.transitionUnit d e ↔ (u : B) * e.gen = f d.gen := by
  rw [← f.transitionUnit_mul_gen d e]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Units.ext (e.isRegular.right h)⟩

@[simp] theorem transitionUnit_id (d : P.Orientation) :
    (Hom.id P).transitionUnit d d = 1 := by
  symm
  rw [eq_transitionUnit_iff, Units.val_one, one_mul, id_apply]

theorem transitionUnit_comp (g : Hom Q T) (a : T.Orientation) :
    (g.comp f).transitionUnit d a =
      Units.map g.toRingHom.toMonoidHom (f.transitionUnit d e) * g.transitionUnit e a := by
  symm
  rw [eq_transitionUnit_iff, Units.val_mul, mul_assoc, transitionUnit_mul_gen, comp_apply]
  change g (f.transitionUnit d e : B) * g e.gen = _
  rw [← map_mul, transitionUnit_mul_gen]

end Hom

namespace Orientation

variable (d e a : P.Orientation)

/-- Unit relating two trivializations of the prism ideal. -/
@[expose] def ratio : Aˣ := (Hom.id P).transitionUnit d e

@[simp] theorem ratio_mul_gen : (d.ratio e : A) * e.gen = d.gen :=
  ((Hom.id P).transitionUnit_mul_gen d e).trans (Hom.id_apply P d.gen)

theorem eq_ratio_iff {u : Aˣ} :
    u = d.ratio e ↔ (u : A) * e.gen = d.gen :=
  by rw [ratio, Hom.eq_transitionUnit_iff, Hom.id_apply]

@[simp] theorem ratio_self : d.ratio d = 1 := Hom.transitionUnit_id d

theorem ratio_trans : d.ratio e * e.ratio a = d.ratio a := by
  rw [eq_ratio_iff, Units.val_mul, mul_assoc, ratio_mul_gen, ratio_mul_gen]

theorem ratio_inv : (d.ratio e)⁻¹ = e.ratio d :=
  inv_eq_of_mul_eq_one_right ((d.ratio_trans e d).trans d.ratio_self)

theorem map_ratio (f : Hom P Q) (b : Q.Orientation) :
    Units.map f.toRingHom.toMonoidHom (d.ratio e) =
      f.transitionUnit d b * (f.transitionUnit e b)⁻¹ := by
  rw [← mul_inv_eq_iff_eq_mul, inv_inv]
  simpa only [Hom.comp_id, ratio] using ((Hom.id P).transitionUnit_comp d e f b).symm

end Orientation

end TauCeti.Prism
