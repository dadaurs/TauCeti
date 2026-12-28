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

omit [HasDerivedCategory (ModuleCat.{u} R)] in
/-- Products of a positive number of generators vanish in the symmetric algebra of zero. -/
lemma isZero_symmetricPower_of_subsingleton (M : ModuleCat.{u} R) [Subsingleton M] (hn : n ≠ 0) :
    IsZero (M.symmetricPower n) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.symmetricPower.hom_ext
  rintro (_ | ⟨m, l⟩) h hl
  · exact (hn h.symm).elim
  · apply Subtype.ext
    change ((m :: l).map (_root_.SymmetricAlgebra.ι R M)).prod = 0
    simp [Subsingleton.elim m 0]

/-- The derived exterior power of a discrete projective module vanishes above the
cardinality of any finite generating family. -/
lemma isZero_derivedExteriorPower_of_span (M : ModuleCat.{u} R) [Projective M]
    {ι : Type*} [Finite ι] (g : ι → M) (hg : Submodule.span R (Set.range g) = ⊤)
    (hn : Nat.card ι < n) :
    IsZero ((derivedExteriorPower R n).obj (shifted M 0)) := by
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.exteriorPower.functor.{u} R n) M)
  apply Functor.map_isZero
  rw [ModuleCat.isZero_iff_subsingleton]
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg n hn

/-- A discrete free line has zero derived exterior powers in weights greater than one. -/
lemma isZero_derivedExteriorPower_line (hn : 1 < n) :
    IsZero ((derivedExteriorPower R n).obj (shifted (ModuleCat.of R R) 0)) := by
  exact isZero_derivedExteriorPower_of_span R (ModuleCat.of R R)
    (Module.Basis.singleton Unit R) (Module.Basis.singleton Unit R).span_eq (by simpa using hn)

/-- Positive derived exterior powers vanish on the discrete zero module. -/
lemma isZero_derivedExteriorPower_zero (hn : n ≠ 0) :
    IsZero ((derivedExteriorPower R n).obj (shifted (0 : ModuleCat.{u} R) 0)) := by
  have : Subsingleton (0 : ModuleCat.{u} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  exact isZero_derivedExteriorPower_of_span R 0
    (fun _ : Empty ↦ (0 : (0 : ModuleCat.{u} R)))
    (by rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    (by simpa using Nat.pos_of_ne_zero hn)

/-- Positive derived divided powers vanish on the discrete zero module. -/
lemma isZero_derivedDividedPower_zero (hn : n ≠ 0) :
    IsZero ((derivedDividedPower R n).obj (shifted (0 : ModuleCat.{u} R) 0)) := by
  have : Subsingleton (0 : ModuleCat.{u} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.dividedPower.functor.{u} R n) 0)
  exact (singleFunctor _ 0).map_isZero (isZero_dividedPower_of_subsingleton R 0 hn)

/-- Positive derived symmetric powers vanish on the discrete zero module. -/
lemma isZero_derivedSymmetricPower_zero (hn : n ≠ 0) :
    IsZero ((derivedSymmetricPower R n).obj (shifted (0 : ModuleCat.{u} R) 0)) := by
  have : Subsingleton (0 : ModuleCat.{u} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  apply IsZero.of_iso _ (projectiveIso (ModuleCat.symmetricPower.functor.{u} R n) 0)
  exact (singleFunctor _ 0).map_isZero (isZero_symmetricPower_of_subsingleton R 0 hn)

variable {R} {X : Connective (ModuleCat.{u} R)}

private lemma isZero_power_of_isZero
    (F : Connective (ModuleCat.{u} R) ⥤ DerivedCategory.{w} (ModuleCat.{u} R))
    (h : IsZero (F.obj (shifted (0 : ModuleCat.{u} R) 0))) (hX : IsZero X.obj) :
    IsZero (F.obj X) :=
  h.of_iso (F.mapIso (ObjectProperty.isoMk _ (hX.iso
    ((singleFunctor _ 0).map_isZero (isZero_zero _)))))

/-- Every acyclic connective input has zero derived exterior powers in positive weights. -/
lemma isZero_derivedExteriorPower_of_isZero (hX : IsZero X.obj) (hn : n ≠ 0) :
    IsZero ((derivedExteriorPower R n).obj X) :=
  isZero_power_of_isZero _ (isZero_derivedExteriorPower_zero R hn) hX

/-- Every acyclic connective input has zero derived divided powers in positive weights. -/
lemma isZero_derivedDividedPower_of_isZero (hX : IsZero X.obj) (hn : n ≠ 0) :
    IsZero ((derivedDividedPower R n).obj X) :=
  isZero_power_of_isZero _ (isZero_derivedDividedPower_zero R hn) hX

/-- Every acyclic connective input has zero derived symmetric powers in positive weights. -/
lemma isZero_derivedSymmetricPower_of_isZero (hX : IsZero X.obj) (hn : n ≠ 0) :
    IsZero ((derivedSymmetricPower R n).obj X) :=
  isZero_power_of_isZero _ (isZero_derivedSymmetricPower_zero R hn) hX

end TauCeti.DerivedDeRham
