/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCompleteReduction
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Detecting quasi-isomorphisms by ordinary extension of scalars

Reduction is implemented by the extension of scalars functor along
`R → R ⧸ (r)`. If multiplication by r is injective in each degree of both
complexes, the unit gives the required regular reduction square.
-/

public section

open CategoryTheory HomologicalComplex ModuleCat TauCeti

namespace CochainComplex

universe u v

variable {R : Type u} [CommRing R] (r : R)
  {K L : CochainComplex (ModuleCat.{max v u} R) ℕ}

local notation "q" => Ideal.Quotient.mk (Ideal.span (singleton r : Set R))
local notation "c" => ComplexShape.up ℕ

/-- The canonical projection onto the scalar extension is a regular reduction. -/
theorem isRegularReduction_extendScalars (hr : ∀ i, IsSMulRegular (K.X i) r) :
    IsRegularReduction r (((extendRestrictScalarsAdj (q)).unit.mapHomologicalComplex c).app K) where
  regular := hr
  surjective i := Ideal.extendRestrictScalarsAdj_mk_unit_app_surjective _ (K.X i)
  ker i x := by
    change ((extendRestrictScalarsAdj (q)).unit.app (K.X i)).hom x = 0 ↔ _
    rw [Ideal.extendRestrictScalarsAdj_mk_unit_app_eq_zero_iff,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [eq_comm]

/-- A map between termwise derived complete complexes with r acting regularly
is a quasi-isomorphism if it becomes one after termwise tensor with R/(r). -/
theorem quasiIso_of_extendScalars_quotient (f : K ⟶ L)
    (hK : ∀ i, IsDerivedComplete (Ideal.span {r}) (K.X i))
    (hL : ∀ i, IsDerivedComplete (Ideal.span {r}) (L.X i))
    (hrK : ∀ i, IsSMulRegular (K.X i) r) (hrL : ∀ i, IsSMulRegular (L.X i) r)
    (hf : QuasiIso (((extendScalars (q)).mapHomologicalComplex c).map f)) :
    QuasiIso f := by
  let E := (extendScalars (q)).mapHomologicalComplex c
  let U := (restrictScalars (q)).mapHomologicalComplex c
  have he : QuasiIso (E.map f) := hf
  have hg : QuasiIso (U.map (E.map f)) := by
    unfold U
    infer_instance
  refine quasiIso_of_regularReduction (isRegularReduction_extendScalars r hrK)
    (isRegularReduction_extendScalars r hrL) ?_ hg hK hL
  exact ((extendRestrictScalarsAdj (q)).unit.mapHomologicalComplex c).naturality f

section

variable {K L K' L' : CochainComplex (ModuleCat.{v} R) ℕ}
  {a : K ⟶ K'} {b : L ⟶ L'} {r : R}

namespace IsRegularReduction

/-- A regular reduction is the cokernel of multiplication by the scalar. -/
def sequence (ha : IsRegularReduction r a) : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  ShortComplex.mk (r • 𝟙 K) a (by
    ext n x
    exact (ha.ker n _).mpr ⟨x, rfl⟩)

theorem shortExact (ha : IsRegularReduction r a) : ha.sequence.ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact {
    mono_f := (ModuleCat.mono_iff_injective _).mpr (ha.regular n)
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (ha.surjective n)
    exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ by
      obtain ⟨y, hy⟩ := (ha.ker n x).mp hx
      exact ⟨y, hy.symm⟩ }

/-- Quasi-isomorphisms descend to regular reductions even without completeness. -/
theorem quasiIso (ha : IsRegularReduction r a) (hb : IsRegularReduction r b)
    {f : K ⟶ L} {g : K' ⟶ L'} (h : f ≫ b = a ≫ g) (hf : QuasiIso f) : QuasiIso g := by
  let e : ha.sequence ⟶ hb.sequence :=
    { τ₁ := f
      τ₂ := f
      τ₃ := g
      comm₁₂ := by
        change f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f
        simp
      comm₂₃ := h }
  exact HomologySequence.quasiIso_τ₃ e ha.shortExact hb.shortExact hf hf

end IsRegularReduction

end

/-- Ordinary coefficient reduction detects and preserves quasi-isomorphisms
on termwise derived complete complexes with regular scalar action. -/
theorem quasiIso_iff_extendScalars_quotient (f : K ⟶ L)
    (hK : ∀ i, IsDerivedComplete (Ideal.span {r}) (K.X i))
    (hL : ∀ i, IsDerivedComplete (Ideal.span {r}) (L.X i))
    (hrK : ∀ i, IsSMulRegular (K.X i) r) (hrL : ∀ i, IsSMulRegular (L.X i) r) :
    QuasiIso f ↔ QuasiIso (((extendScalars (q)).mapHomologicalComplex c).map f) := by
  refine ⟨fun hf ↦ ?_, quasiIso_of_extendScalars_quotient r f hK hL hrK hrL⟩
  apply (quasiIso_map_iff_of_preservesHomology _ (restrictScalars (q))).mp
  exact (isRegularReduction_extendScalars r hrK).quasiIso
    (isRegularReduction_extendScalars r hrL)
    (((extendRestrictScalarsAdj (q)).unit.mapHomologicalComplex c).naturality f) hf

end CochainComplex
