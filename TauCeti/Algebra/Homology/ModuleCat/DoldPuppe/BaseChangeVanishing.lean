/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DoldPuppe.Powers
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Vanishing of derived powers of small projective modules

On discrete projectives the Dold–Puppe comparison reduces vanishing questions
to ordinary powers. In particular the exterior square of a free line vanishes
over every ring, including rings of characteristic two.
-/

public noncomputable section

universe u w

open CategoryTheory Limits DerivedCategory DerivedCategory.Connective DividedPowerAlgebra
open scoped ZeroObject

namespace TauCeti.DerivedDeRham

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] {n : ℕ}

omit [HasDerivedCategory (ModuleCat.{u} R)] in
/-- A positive divided power of a zero module is zero. -/
lemma isZero_dividedPower_of_subsingleton (M : ModuleCat.{u} R) [Subsingleton M] (hn : n ≠ 0) :
    IsZero (M.dividedPower n) := by
  have h : (homogeneousSubmodule (R := R) (M := M) n).subtype = 0 := by
    apply homogeneousSubmodule_ext_prod_dp
    intro d m k hk
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hn (hk.symm.trans (Finset.sum_eq_zero fun i _ ↦ h i))
    change ∏ j, dp R (k j) (m j) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Subsingleton.elim (m i) 0, dp_null_of_ne_zero hi]
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun x y ↦ Subtype.ext ((LinearMap.congr_fun h x).trans
    (LinearMap.congr_fun h y).symm)⟩

/-- A discrete free line has zero derived exterior powers in weights greater than one. -/
lemma isZero_derivedExteriorPower_line (hn : 1 < n) :
    IsZero ((derivedExteriorPower R n).obj (shifted (ModuleCat.of R R) 0)) := by
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.exteriorPower.functor.{u} R n)
    (ModuleCat.of R R))
  apply Functor.map_isZero
  rw [ModuleCat.isZero_iff_subsingleton]
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Module.Basis.singleton Unit R)
    (Module.Basis.singleton Unit R).span_eq n (by simpa using hn)

/-- Positive derived exterior powers vanish on the discrete zero module. -/
lemma isZero_derivedExteriorPower_zero (hn : n ≠ 0) :
    IsZero ((derivedExteriorPower R n).obj (shifted (0 : ModuleCat.{u} R) 0)) := by
  have : Subsingleton (0 : ModuleCat.{u} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.exteriorPower.functor.{u} R n) 0)
  apply Functor.map_isZero
  rw [ModuleCat.isZero_iff_subsingleton]
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt
    (fun _ : Empty ↦ (0 : (0 : ModuleCat.{u} R)))
    (by rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _) n
    (by simpa using Nat.pos_of_ne_zero hn)

/-- Positive derived divided powers vanish on the discrete zero module. -/
lemma isZero_derivedDividedPower_zero (hn : n ≠ 0) :
    IsZero ((derivedDividedPower R n).obj (shifted (0 : ModuleCat.{u} R) 0)) := by
  have : Subsingleton (0 : ModuleCat.{u} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.dividedPower.functor.{u} R n) 0)
  exact (singleFunctor _ 0).map_isZero (isZero_dividedPower_of_subsingleton R 0 hn)

end TauCeti.DerivedDeRham
