/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
import TauCeti.RingTheory.Ideal.Cotangent.Basic

/-!
# Semilinear conormal maps

A homomorphism carrying one ideal into another induces a map of the
conormal modules, semilinear over the associated quotient map. Its image
spans whenever the target ideal is the extended ideal. No flatness is needed.
-/

public noncomputable section

namespace Ideal

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  {I : Ideal A} {J : Ideal B} {K : Ideal C} (f : A →+* B) (h : I ≤ J.comap f)

/-- The conormal map over the induced ring map on quotients. -/
@[expose] def conormalMap : I.Cotangent →ₛₗ[Ideal.quotientMap J f h] J.Cotangent where
  toFun := mapCotangent I J f.toIntAlgHom h
  map_add' := map_add _
  map_smul' r v := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := I.toCotangent_surjective v
    rw [quotientMap_mk]
    change mapCotangent I J f.toIntAlgHom h (x • I.toCotangent y) =
      f x • mapCotangent I J f.toIntAlgHom h (I.toCotangent y)
    erw [← map_smul, mapCotangent_toCotangent, mapCotangent_toCotangent, ← map_smul]
    exact congrArg J.toCotangent (Subtype.ext (map_mul f x y))

@[simp] theorem conormalMap_toCotangent (x : I) :
    conormalMap f h (I.toCotangent x) = J.toCotangent ⟨f x, h x.property⟩ :=
  mapCotangent_toCotangent I J f.toIntAlgHom h x

@[simp] theorem conormalMap_id (v : I.Cotangent) :
    conormalMap (RingHom.id A) (show I ≤ I.comap (RingHom.id A) from le_refl I) v =
      v := by
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective v
  exact conormalMap_toCotangent _ _ x

theorem conormalMap_comp (g : B →+* C) (k : J ≤ K.comap g) (v : I.Cotangent) :
    conormalMap (g.comp f) (show I ≤ K.comap (g.comp f) from fun _ hx ↦ k (h hx)) v =
      conormalMap g k (conormalMap f h v) := by
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective v
  rw [conormalMap_toCotangent, conormalMap_toCotangent, conormalMap_toCotangent]
  rfl

/-- Generation of the extended ideal implies generation of its conormal module. -/
theorem span_range_conormalMap (he : I.map f = J) :
    Submodule.span (B ⧸ J) (Set.range (conormalMap f h)) = ⊤ := by
  let u : I → J := fun x ↦ ⟨f x, h x.property⟩
  have hu : Ideal.span (Set.range fun x ↦ (u x : B)) = J := by
    have hh : (Set.range fun x ↦ (u x : B)) = f '' (I : Set A) := by
      ext y
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, hx⟩, fun ⟨x, hx, e⟩ ↦ ⟨⟨x, hx⟩, e⟩⟩
    rw [hh]
    exact he
  apply top_unique
  rw [← span_range_toCotangent_eq_top (f := u) hu]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun x ↦
    ⟨I.toCotangent x, conormalMap_toCotangent _ _ _⟩)

end Ideal
