/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Transport of orientations along maps of prisms

By rigidity the image of a generator of the source ideal generates the target ideal.
These induced orientations are compatible with composition.
-/

public section

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {T : Prism p C}

/-- The image of a chosen generator of a prism ideal orients the target prism. -/
@[expose] def Orientation.mapHom (d : P.Orientation) (f : P.Hom Q) : Q.Orientation where
  gen := f d.gen
  ideal_eq := by
    rw [← f.map_ideal_eq, d.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl

/-- Orientability ascends along maps of prisms. -/
theorem IsOrientable.mapHom (h : P.IsOrientable) (f : P.Hom Q) : Q.IsOrientable :=
  (h.nonempty_orientation.some.mapHom f).isOrientable

namespace Orientation

@[simp]
theorem mapHom_gen (d : P.Orientation) (f : P.Hom Q) : (d.mapHom f).gen = f d.gen := rfl

@[simp]
theorem mapHom_id (d : P.Orientation) : d.mapHom (Hom.id P) = d :=
  Orientation.ext (Hom.id_apply _ _)

@[simp]
theorem mapHom_comp (d : P.Orientation) (f : P.Hom Q) (g : Q.Hom T) :
    d.mapHom (g.comp f) = (d.mapHom f).mapHom g :=
  Orientation.ext (Hom.comp_apply _ _ _)

end Orientation

end TauCeti.Prism
