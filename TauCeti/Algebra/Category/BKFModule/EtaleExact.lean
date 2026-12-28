/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleRealization
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Exactness of the integral étale realization

The natural comparison and faithful flatness of the Witt vectors over the
p-adic integers detect exactness after specialization. Consequently étale
realization preserves right exact sequences and short exact sequences with
flat quotient, in particular those of finite free BKF modules.

Exactness on the source means exactness of the underlying module maps.
No flatness of the specialization is required.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.BKFModule

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A L k : Type u} [CommRing A] [CommRing L] [Algebra A L]
  [Field k] [CharP k p] [IsAlgClosed k] {φ : A →+* A} {ϖ : A}
  (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ =
    (_root_.WittVector.frobeniusEquiv p k).toRingHom.comp (g.comp (algebraMap A L)))
  {M N P : BKFModule φ L ϖ} (f : M ⟶ N) (h : N ⟶ P)

/-- Exactness of the realized maps is equivalent to exactness after Witt specialization. -/
theorem etaleRealization_exact_iff :
    Function.Exact ((etaleRealization g hg).map f) ((etaleRealization g hg).map h) ↔
      Function.Exact ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom)
        ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map h.hom.hom) := by
  let := (padicConstants p k).toAlgebra
  have : Module.FaithfullyFlat ℤ_[p] (WittVector p k) := faithfullyFlat_padicConstants
  refine (Module.FaithfullyFlat.lTensor_exact_iff_exact ℤ_[p] (WittVector p k)
    ((etaleRealization g hg).map f).hom ((etaleRealization g hg).map h).hom).symm.trans ?_
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := (etaleRealizationComparison g hg M).toLinearEquiv)
    (e₂ := (etaleRealizationComparison g hg N).toLinearEquiv)
    (e₃ := (etaleRealizationComparison g hg P).toLinearEquiv)
    (f₁₂ := ((ModuleCat.extendScalars (padicConstants p k)).map
      ((etaleRealization g hg).map f)).hom)
    (f₂₃ := ((ModuleCat.extendScalars (padicConstants p k)).map
      ((etaleRealization g hg).map h)).hom)
    (g₁₂ := ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map f.hom.hom).hom)
    (g₂₃ := ((ModuleCat.extendScalars (g.comp (algebraMap A L))).map h.hom.hom).hom)
    (congrArg ModuleCat.Hom.hom (etaleRealizationComparison_naturality g hg f).symm)
    (congrArg ModuleCat.Hom.hom (etaleRealizationComparison_naturality g hg h).symm)).symm

/-- Étale realization preserves right exact pairs, including those with torsion. -/
theorem etaleRealization_exact_of_surjective (hex : Function.Exact f.hom.hom h.hom.hom)
    (hh : Function.Surjective h.hom.hom) :
    Function.Exact ((etaleRealization g hg).map f) ((etaleRealization g hg).map h) := by
  let := (g.comp (algebraMap A L)).toAlgebra
  exact (etaleRealization_exact_iff g hg f h).mpr
    (lTensor_exact (WittVector p k) (f := f.hom.hom.hom) (g := h.hom.hom.hom) hex hh)

/-- For a short exact sequence with flat quotient, specialization preserves
injectivity of the first map, hence so does taking fixed vectors. -/
theorem etaleRealization_injective_of_exact_of_flat [Module.Flat A P.carrier]
    (hf : Function.Injective f.hom.hom) (hex : Function.Exact f.hom.hom h.hom.hom)
    (hh : Function.Surjective h.hom.hom) :
    Function.Injective ((etaleRealization g hg).map f) := by
  apply FrobeniusModuleCat.fixedVectors_map_injective (f := (etaleModule g hg).map f)
    (padicConstants p k) frobenius_padicConstants
  rw [etaleModule_map_hom_f]
  let := (g.comp (algebraMap A L)).toAlgebra
  exact LinearMap.lTensor_injective_of_exact_of_flat h.hom.hom.hom hh f.hom.hom.hom hf hex
    (WittVector p k)

/-- Étale realization sends a short exact sequence with flat quotient to a
short exact complex of modules over the p-adic integers. -/
theorem etaleRealization_shortExact [Module.Flat A P.carrier]
    (hf : Function.Injective f.hom.hom) (hex : Function.Exact f.hom.hom h.hom.hom)
    (hh : Function.Surjective h.hom.hom) :
    (ShortComplex.mk ((etaleRealization g hg).map f) ((etaleRealization g hg).map h)
      (ModuleCat.hom_ext (etaleRealization_exact_of_surjective g hg f h hex hh).linearMap_comp_eq_zero)
      ).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (etaleRealization_exact_of_surjective g hg f h hex hh)
    (etaleRealization_injective_of_exact_of_flat g hg f h hf hex hh)
    (etaleRealization_map_surjective g hg hh)

end TauCeti.BKFModule
