/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.PadicAlternation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.PadicBoundary

/-!
# Detection of divided degree-two classes

Alternating coordinates on ordered pairs jointly detect the second cohomology
of décalage for a trivial action with complete adic coefficients.
-/

public section

namespace TopRep

open CategoryTheory Multiplicative HomologicalComplex CochainComplex TauCeti.TopPairing

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [LinearOrder ι]
  {R : Type*} [CommRing R] [TopologicalSpace R]
  {X : TopRep R (Multiplicative (ι → ℤ_[p]))}
  (hX : Continuous fun q : Multiplicative (ι → ℤ_[p]) × X.V ↦ X.ρ q.1 q.2)
  (ht : ∀ g x, X.ρ g x = x) {a : R} (ha : IsSMulRegular X.V a)
  [T2Space X.V] {I : Ideal R} [IsAdicComplete I X.V]
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : R) ∈ I)

local notation "A" => continuousDecalage hX ha
local notation "K" => continuousInhomogeneousCochains X hX
local notation "e[" i "]" => ofAdd (Pi.single i (1 : ℤ_[p]))

include hM hI hp in
theorem eq_zero_of_padicDecalageAlt (x : (A).homology 2)
    (h : ∀ i j, i < j → padicDecalageAlt hX ht ha i j x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (A).moduleCat_homologyπ_surjective 2 x
  let w := (decalageCycleIso hX ha 2).hom x
  have he (i j : ι) (hij : i < j) :
      (K).iCycles 2 w ![e[i], e[j]] = (K).iCycles 2 w ![e[j], e[i]] := by
    have hh := h i j hij
    rw [padicDecalageAlt_π, sub_eq_zero] at hh
    unfold w
    erw [decalageCycleIso_val hX ha 2]
    exact hh
  have he' (i j : ι) :
      (K).iCycles 2 w ![e[i], e[j]] = (K).iCycles 2 w ![e[j], e[i]] := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact he i j hij
    · rfl
    · exact (he j i hji).symm
  have hw : (K).homologyπ 2 w = 0 := by
    apply ((K).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
      (show (ComplexShape.up ℕ).prev 2 = 1 by simp) w).mpr
    exact exists_padic_boundary_of_symmetric hX ht hM hI hp _
      ((K).moduleCat_d_iCycles_apply 2 3 w) he'
  erw [← toDecalage_cycle hX ha 2 x, hw, map_zero, map_zero]

end TopRep
