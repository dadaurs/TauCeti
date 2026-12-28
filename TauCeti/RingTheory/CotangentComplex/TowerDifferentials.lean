/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# The transitivity sequence of differentials

We package the ordinary transitivity sequence of Kähler differentials as a short complex.
The sequence is split short exact when the upper map is formally smooth.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.tensorDifferentials

variable (A S T : Type u) [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T]

/-- The ordinary transitivity sequence over the top ring, before extension of scalars. -/
@[expose] def kaehlerTower : ShortComplex (ModuleCat.{u} T) :=
  ShortComplex.moduleCatMk (KaehlerDifferential.mapBaseChange A S T)
    (KaehlerDifferential.map A S T T)
    (KaehlerDifferential.exact_mapBaseChange_map A S T).linearMap_comp_eq_zero

lemma kaehlerTower_exact : (kaehlerTower A S T).Exact :=
  ModuleCat.shortComplex_exact _ (KaehlerDifferential.exact_mapBaseChange_map A S T)

instance kaehlerTower_epi : Epi (kaehlerTower A S T).g :=
  (ModuleCat.epi_iff_surjective _).mpr (KaehlerDifferential.map_surjective A S T)

/-- Jacobi–Zariski gives injectivity on the left as soon as `H₁(L_(T/S))` vanishes. -/
lemma kaehlerTower_shortExact [Subsingleton (Algebra.H1Cotangent S T)] :
    (kaehlerTower A S T).ShortExact :=
  ShortComplex.ShortExact.mk' (kaehlerTower_exact A S T)
    ((ModuleCat.mono_iff_injective _).mpr (injective_mapBaseChange_of_subsingleton_h1Cotangent
      A S T)) inferInstance

/-- A splitting of the ordinary transitivity sequence for a formally smooth upper map. -/
def kaehlerTowerSplitting [Algebra.FormallySmooth S T] :
    (kaehlerTower A S T).Splitting :=
  let h := KaehlerDifferential.exists_retraction_mapBaseChange A S T
  ShortComplex.Splitting.ofExactOfRetraction _ (kaehlerTower_exact A S T)
    (ModuleCat.ofHom h.choose) (ModuleCat.hom_ext h.choose_spec) inferInstance

variable (C : Type u) [CommRing C] [Algebra S C] [Algebra T C] [IsScalarTower S T C]

/-- The first transitivity map with coefficients in `C`. -/
def firstWithCoefficients : C ⊗[S] Ω[S⁄A] →ₗ[C] C ⊗[T] Ω[T⁄A] :=
  (KaehlerDifferential.mapBaseChange A S T).baseChange C ∘ₗ
    (AlgebraTensorModule.cancelBaseChange S T C C Ω[S⁄A]).symm.toLinearMap

@[simp]
lemma firstWithCoefficients_tmul_D (c : C) (s : S) :
    firstWithCoefficients A S T C (c ⊗ₜ[S] KaehlerDifferential.D A S s) =
      c ⊗ₜ[T] KaehlerDifferential.D A T (algebraMap S T s) := by
  simp [firstWithCoefficients]

lemma exact_firstWithCoefficients :
    Function.Exact (firstWithCoefficients A S T C)
      ((KaehlerDifferential.map A S T T).baseChange C) := by
  rw [firstWithCoefficients, LinearEquiv.precomp_exact_iff_exact,
    LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact C (KaehlerDifferential.exact_mapBaseChange_map A S T)
    (KaehlerDifferential.map_surjective A S T)

/-- The differential sequence `C ⊗[S] Ω[S⁄A] → C ⊗[T] Ω[T⁄A] → C ⊗[T] Ω[T⁄S]`. -/
@[expose] def withCoefficients : ShortComplex (ModuleCat.{u} C) :=
  ShortComplex.moduleCatMk (firstWithCoefficients A S T C)
    ((KaehlerDifferential.map A S T T).baseChange C)
    (exact_firstWithCoefficients A S T C).linearMap_comp_eq_zero

lemma withCoefficients_exact : (withCoefficients A S T C).Exact :=
  ModuleCat.shortComplex_exact _ (exact_firstWithCoefficients A S T C)

instance withCoefficients_epi : Epi (withCoefficients A S T C).g :=
  (ModuleCat.epi_iff_surjective _).mpr
    (LinearMap.baseChange_surjective C (KaehlerDifferential.map_surjective A S T))

/-- Splitting after extension of scalars to an arbitrary coefficient algebra. Flatness
of `C` over `T` is unnecessary because we can extend a retraction over `T`. -/
def withCoefficientsSplitting [Algebra.FormallySmooth S T] :
    (withCoefficients A S T C).Splitting := by
  let h := KaehlerDifferential.exists_retraction_mapBaseChange A S T
  let e := AlgebraTensorModule.cancelBaseChange S T C C Ω[S⁄A]
  refine ShortComplex.Splitting.ofExactOfRetraction _ (withCoefficients_exact A S T C)
    (ModuleCat.ofHom (e.toLinearMap ∘ₗ h.choose.baseChange C)) ?_ inferInstance
  apply ModuleCat.hom_ext
  change (e.toLinearMap ∘ₗ h.choose.baseChange C) ∘ₗ
    firstWithCoefficients A S T C = LinearMap.id
  rw [firstWithCoefficients, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _
    (h.choose.baseChange C), ← LinearMap.baseChange_comp, h.choose_spec,
    LinearMap.baseChange_id, LinearMap.id_comp]
  exact LinearMap.ext e.apply_symm_apply

end TauCeti.tensorDifferentials
