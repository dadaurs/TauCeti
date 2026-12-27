/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Precomposition and projection formulas for continuous cup products

Precomposition in both arguments produces mixed coefficient pairings. These
allow a left or right module identity on coefficients to pass to continuous
cohomology without a multiplicativity hypothesis on the projection.
-/

public noncomputable section

namespace TauCeti.TopPairing

open CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R] {G : Type v} [Group G]
  {X Y Z X' Y' : TopRep.{max v w} R G}

/-- Pull back both arguments of a continuous equivariant pairing. -/
def precomp (P : TopPairing X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y) : TopPairing X' Y' Z where
  bil := P.bil.compl₁₂ f.hom.toContinuousLinearMap.toLinearMap
    g.hom.toContinuousLinearMap.toLinearMap
  cont := P.cont.comp ((f.hom.continuous.comp continuous_fst).prodMk
    (g.hom.continuous.comp continuous_snd))
  equivariant z x y := by
    change P.bil (f.hom (X'.ρ z x)) (g.hom (Y'.ρ z y)) = _
    rw [f.hom.isIntertwining, g.hom.isIntertwining]
    exact P.equivariant z _ _

theorem precomp_bil (P : TopPairing X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y) (x : X'.V) (y : Y'.V) :
    (P.precomp f g).bil x y = P.bil (f.hom x) (g.hom y) := (rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G]

local notation "H[" n "]" => continuousCohomologyFunctor R G n

/-- Compute the cup product of classes mapped in both arguments. -/
theorem cup_precomp (P : TopPairing X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y)
    (m n : ℕ) (x : continuousCohomology m X') (y : continuousCohomology n Y') :
    (P.precomp f g).cup m n x y = P.cup m n ((H[m]).map f x) ((H[n]).map g y) := by
  simpa only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using
    (P.precomp f g).cup_coeffMap P f g (𝟙 Z) (fun _ _ ↦ rfl) m n x y

variable (P : TopPairing X X X) (Q : TopPairing Y Y Y) (i : X ⟶ Y) (r : Y ⟶ X)

/-- Projection formula with the included factor on the left. -/
theorem cup_projection_left (h : ∀ x y, r.hom (Q.bil (i.hom x) y) = P.bil x (r.hom y))
    (m n : ℕ) (x : continuousCohomology m X) (y : continuousCohomology n Y) :
    (H[m + n]).map r (Q.cup m n ((H[m]).map i x) y) = P.cup m n x ((H[n]).map r y) := by
  have e := (Q.precomp i (𝟙 Y)).cup_coeffMap P (𝟙 X) r r h m n x y
  rw [Q.cup_precomp i (𝟙 Y) m n x y] at e
  simpa only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using e

/-- Projection formula with the included factor on the right. -/
theorem cup_projection_right (h : ∀ x y, r.hom (Q.bil x (i.hom y)) = P.bil (r.hom x) y)
    (m n : ℕ) (x : continuousCohomology m Y) (y : continuousCohomology n X) :
    (H[m + n]).map r (Q.cup m n x ((H[n]).map i y)) = P.cup m n ((H[m]).map r x) y := by
  have e := (Q.precomp (𝟙 Y) i).cup_coeffMap P r (𝟙 X) r h m n x y
  rw [Q.cup_precomp (𝟙 Y) i m n x y] at e
  simpa only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using e

end TauCeti.TopPairing
