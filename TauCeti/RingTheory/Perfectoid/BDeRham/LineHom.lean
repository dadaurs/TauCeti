/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.LatticePair.LineHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.LatticePair

/-!
# Maps of rank-one de Rham modifications

All nonzero integral scalars become units of the de Rham plus ring. Thus a nonzero
integral map between the lines of filtration degrees `m` and `n` exists exactly when
`n ≤ m`. In this direction every integral scalar defines a morphism.
-/

public section

open CategoryTheory
open Ideal (span)
open scoped BDeRham TauCeti.Perfectoid.ACris

namespace TauCeti.BDeRhamLatticePair

variable {p : ℕ} [Fact p.Prime] {C : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ξ : BDeRhamPlus R p} {u : (BDeRham R p)ˣ}
  (hξ : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {ξ})
  (hu : (u : BDeRham R p) = algebraMap (BDeRhamPlus R p) (BDeRham R p) ξ)

include hξ hu

/-- A map of the integral lines gives a morphism of pairs exactly when it is zero
or the target filtration degree does not exceed the source degree. -/
theorem exists_line_hom_iff (m n : ℤ) (f : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :
    (∃ g : LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ m) ⟶
      LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n), g.hom = f) ↔ f = 0 ∨ n ≤ m := by
  by_cases hf : f = 0
  · subst f
    rw [LatticePair.exists_line_zpow_hom_iff _ _ hu.symm]
    simp
  · rw [or_iff_right hf]
    exact LatticePair.exists_line_zpow_hom_iff_of_isUnit _ _ hu.symm
      (irreducible_iff_ker_fontaineThetaBDeRhamPlus_eq_span.mpr hξ).not_isUnit m n f
      (PadicInt.isUnit_map_of_ne_zero _ (isUnit_natCast_bDeRhamPlus R p)
        (fun h ↦ hf (LinearMap.ext_ring h)))

/-- The Hom set from a line of degree `m` to one of degree `n` is trivial precisely
when the target has strictly larger degree. -/
theorem subsingleton_line_hom_iff (m n : ℤ) :
    Subsingleton (LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ m) ⟶
      LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n)) ↔ m < n := by
  constructor
  · intro h
    by_contra! hnm
    obtain ⟨f, hf⟩ := (exists_line_hom_iff hξ hu m n LinearMap.id).mpr (.inr hnm)
    obtain ⟨g, hg⟩ := (exists_line_hom_iff hξ hu m n 0).mpr (.inl rfl)
    have eq := hf.symm.trans ((congrArg LatticePair.Hom.hom (h.elim f g)).trans hg)
    exact one_ne_zero (LinearMap.congr_fun eq (1 : ℤ_[p]))
  · intro h
    have zero : ∀ f : LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ m) ⟶
        LatticePair.line ℤ_[p] (BDeRhamPlus R p) (u ^ n), f.hom = 0 :=
      fun f ↦ ((exists_line_hom_iff hξ hu m n f.hom).mp ⟨f, rfl⟩).resolve_right h.not_ge
    exact ⟨fun f g ↦ LatticePair.hom_ext ((zero f).trans (zero g).symm)⟩

end TauCeti.BDeRhamLatticePair
