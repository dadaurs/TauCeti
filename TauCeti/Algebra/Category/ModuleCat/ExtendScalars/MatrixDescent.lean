/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Descent of maps between scalar extensions of free modules

For a free target with a finite basis, a linear map descends precisely when
all its matrix entries do. The coefficient homomorphism can have a kernel.
-/

public section

open CategoryTheory Module
open scoped ChangeOfRings

universe u v w

namespace ModuleCat.ExtendScalars

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)
  {M N : ModuleCat.{w} R} {ι κ : Type*} [Finite κ] (b : Basis ι R M) (d : Basis κ R N)

/-- Coordinates of a base changed morphism between free modules. -/
theorem repr_map_basis (g : M ⟶ N) (i : ι) (j : κ) :
    (basis f d).repr (((extendScalars f).map g).hom (basis f b i)) j = f (d.repr (g.hom (b i)) j) := by
  let := Fintype.ofFinite κ
  rw [map_basis f b d g (fun i j ↦ d.repr (g.hom (b i)) j) (fun i ↦ (d.sum_repr _).symm)]
  exact congrFun ((basis f d).repr_sum_self fun j ↦ f (d.repr (g.hom (b i)) j)) j

/-- Descent to an arbitrary coefficient ring can be tested entry by entry. -/
theorem exists_map_eq_iff_repr_mem_range
    (u : (extendScalars f).obj M ⟶ (extendScalars f).obj N) :
    (∃ g : M ⟶ N, (extendScalars f).map g = u) ↔
      ∀ i j, (basis f d).repr (u.hom (basis f b i)) j ∈ Set.range f := by
  constructor
  · rintro ⟨g, rfl⟩ i j
    exact ⟨_, (repr_map_basis f b d g i j).symm⟩
  intro h
  let := Fintype.ofFinite κ
  choose a ha using h
  let g := ModuleCat.ofHom (b.constr R (fun i ↦ ∑ j, a i j • d j))
  refine ⟨g, ModuleCat.hom_ext ((basis f b).ext fun i ↦ ?_)⟩
  rw [map_basis f b d g a (fun k ↦ b.constr_basis R _ k)]
  simp only [ha, Basis.sum_repr]

end ModuleCat.ExtendScalars
